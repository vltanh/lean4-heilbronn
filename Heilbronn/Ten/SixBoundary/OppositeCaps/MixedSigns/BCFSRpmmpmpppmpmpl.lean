module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpppmpmp

/-! The scalar contradiction of the BC/FS route Rpmmpmpppmpmpl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpmpl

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

open MixedSigns.BC_FS (base)

def splitBox : Box := [((124873/1000000),(493477/1000000)), ((61979/500000),(468049/1000000)), ((110001/200000),(434349/500000)), ((424631/1000000),(1293329/2000000)), ((255687/500000),(434349/500000)), ((630379/1000000),(875127/1000000)), ((67891/250000),(638481/1000000)), ((124873/1000000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((207603/250000),1), ((80293/500000),(272277/500000)), ((61979/500000),(240723/500000)), ((403209/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-49316644547/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9173431511/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((86293139679/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-45706656643/2000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-51154066133/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2709394019/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-16480952803/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-130613691217/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3567314973/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((19509068587/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((6855565277/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨125, false, (818667757423/1000000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29057408869/50000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨235, false, (37237/50000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨18, false, (375127/500000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨35, false, (434349/500000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨25, false, (665760066573/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (311560773851/2000000000000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56455765487/125000000000)⟩, ⟨345, true, (65651/500000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (46022113833/125000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (388864619757/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((388864619757/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (10496459969/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((10496459969/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (341000299019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((341000299019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (1451008940463/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((1451008940463/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (11991543723/16000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((11991543723/16000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (438021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (417074916033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((417074916033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (818667757423/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((818667757423/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (33872289817/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((33872289817/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (29057408869/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29057408869/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (32587104099/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((32587104099/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (37237/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((37237/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (435350043973/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((435350043973/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (375127/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((375127/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (428432150169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((428432150169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (162936037323/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((162936037323/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (434349/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((434349/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (5012405399/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5012405399/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (517383538773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((517383538773/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (665760066573/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((665760066573/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (9042820099/16000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((9042820099/16000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (311560773851/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-311560773851/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (9668111299/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-9668111299/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (516197968863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-516197968863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (56455765487/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-56455765487/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (65651/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-65651/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (46022113833/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-46022113833/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (2987594601/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2987594601/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,4,5,8,9⟩
def clause : Clause := [[(-1,[145, 189]), (-1,[148, 159]), (1,[149, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (1,[124, 457]), (-1,[247, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(1,[124, 478]), (-1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 9 4 5 1 7
def clause : Clause := [[(-1,[145, 679]), (1,[157, 469]), (-1,[147, 569]), (-1,[457, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C91

namespace C92
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (1,[467, 128]), (-1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.2
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    signed_clause hs C91.terms (by
      have h := p.upper_area.1
      norm_num [C91.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 79, 73], ⟨356, false, (248349/500000)⟩⟩, ⟨.polynomial 1, [62, 57, 39], ⟨245, true, (17089/50000)⟩⟩, ⟨.polynomial 2, [11, 62, 37], ⟨127, false, (59351/125000)⟩⟩, ⟨.polynomial 3, [87, 62, 85, 65, 26], ⟨128, true, (357897/1000000)⟩⟩, ⟨.polynomial 4, [88, 54, 86, 58, 10], ⟨29, true, (339/3125)⟩⟩, ⟨.polynomial 5, [72, 64, 69, 67, 11], ⟨234, true, (339/3125)⟩⟩, ⟨.polynomial 6, [68, 62, 67, 63, 16], ⟨126, true, (71581/500000)⟩⟩, ⟨.polynomial 7, [88, 54, 84, 56, 27], ⟨358, true, (161479/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (161479/1000000)⟩, ⟨126, true, (71581/500000)⟩, ⟨234, true, (339/3125)⟩, ⟨29, true, (339/3125)⟩, ⟨128, true, (357897/1000000)⟩, ⟨127, false, (59351/125000)⟩, ⟨245, true, (17089/50000)⟩, ⟨356, false, (248349/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 55, 85, 56, 28], ⟨138, true, (7579/31250)⟩⟩, ⟨.polynomial 9, [90, 54, 88, 55, 27], ⟨356, true, (10793/62500)⟩⟩, ⟨.polynomial 10, [4, 45, 70, 58, 19], ⟨347, true, (80359/500000)⟩⟩, ⟨.polynomial 11, [5, 45, 73, 58, 15], ⟨248, true, (126499/1000000)⟩⟩, ⟨.polynomial 12, [72, 45, 70, 47, 21], ⟨479, true, (106859/1000000)⟩⟩, ⟨.polynomial 13, [94, 50, 89, 5, 29], ⟨345, true, (145701/1000000)⟩⟩, ⟨.polynomial 14, [94, 40, 85, 5, 29], ⟨139, true, (16727/125000)⟩⟩, ⟨.polynomial 15, [77, 43, 11, 50, 16], ⟨127, true, (93199/500000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (93199/500000)⟩, ⟨139, true, (16727/125000)⟩, ⟨345, true, (145701/1000000)⟩, ⟨479, true, (106859/1000000)⟩, ⟨248, true, (126499/1000000)⟩, ⟨347, true, (80359/500000)⟩, ⟨356, true, (10793/62500)⟩, ⟨138, true, (7579/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [62, 51, 60, 55, 20], ⟨157, true, (18809/200000)⟩⟩, ⟨.polynomial 17, [56, 43, 51, 48, 17], ⟨149, true, (12007/100000)⟩⟩, ⟨.polynomial 18, [97, 50, 91, 63, 17], ⟨16, true, (104477/1000000)⟩⟩, ⟨.polynomial 19, [79, 47, 70, 54, 16], ⟨478, true, (54647/500000)⟩⟩, ⟨.polynomial 20, [15, 46, 91, 70, 34], ⟨129, true, (54443/500000)⟩⟩, ⟨.polynomial 21, [84, 45, 71, 62, 23], ⟨279, true, (132681/1000000)⟩⟩, ⟨.polynomial 22, [20, 99, 59, 108, 10, 103, 42], ⟨258, true, (306113/1000000)⟩⟩, ⟨.polynomial 23, [85, 100, 57, 109, 11, 103, 43], ⟨128, true, (50847/125000)⟩⟩]
def state2 : List Endpoint := [⟨128, true, (50847/125000)⟩, ⟨258, true, (306113/1000000)⟩, ⟨279, true, (132681/1000000)⟩, ⟨129, true, (54443/500000)⟩, ⟨478, true, (54647/500000)⟩, ⟨16, true, (104477/1000000)⟩, ⟨149, true, (12007/100000)⟩, ⟨157, true, (18809/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 95, 11, 104, 65, 99, 27], ⟨17, true, (97459/1000000)⟩⟩, ⟨.polynomial 25, [87, 94, 59, 108, 13, 6, 31], ⟨46, true, (31081/250000)⟩⟩, ⟨.polynomial 26, [60, 104, 17, 100, 73, 1, 30], ⟨78, true, (146049/1000000)⟩⟩, ⟨.polynomial 27, [54, 21, 68, 89, 12, 87, 35], ⟨137, true, (1997/15625)⟩⟩, ⟨.polynomial 28, [52, 22, 68, 88, 69, 16, 36], ⟨378, true, (569/5000)⟩⟩, ⟨.polynomial 29, [109, 85, 74, 114, 108, 86, 42], ⟨16, true, (115657/1000000)⟩⟩, ⟨.polynomial 30, [28, 75, 86, 78, 91, 76, 42], ⟨456, true, (46719/250000)⟩⟩, ⟨.polynomial 31, [92, 3, 84, 79, 91, 76, 43], ⟨467, true, (1914/15625)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (1914/15625)⟩, ⟨456, true, (46719/250000)⟩, ⟨16, true, (115657/1000000)⟩, ⟨378, true, (569/5000)⟩, ⟨137, true, (1997/15625)⟩, ⟨78, true, (146049/1000000)⟩, ⟨46, true, (31081/250000)⟩, ⟨17, true, (97459/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [58, 98, 82, 77, 11, 74, 38], ⟨369, true, (6031/50000)⟩⟩, ⟨.polynomial 33, [9, 74, 59, 98, 12, 4, 38], ⟨137, true, (73091/500000)⟩⟩, ⟨.polynomial 34, [94, 74, 21, 98, 12, 81, 42], ⟨378, true, (28571/250000)⟩⟩, ⟨.polynomial 35, [116, 69, 27, 110, 112, 74, 39], ⟨58, true, (408439/1000000)⟩⟩, ⟨.polynomial 36, [104, 71, 91, 84, 101, 75, 45], ⟨357, true, (159877/1000000)⟩⟩, ⟨.polynomial 37, [102, 19, 78, 99, 100, 72, 41], ⟨279, true, (82717/500000)⟩⟩, ⟨.polynomial 38, [93, 72, 89, 77, 15, 73, 47], ⟨578, true, (71947/500000)⟩⟩, ⟨.polynomial 39, [122, 13, 100], ⟨24, true, (77581/250000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (77581/250000)⟩, ⟨578, true, (71947/500000)⟩, ⟨279, true, (82717/500000)⟩, ⟨357, true, (159877/1000000)⟩, ⟨58, true, (408439/1000000)⟩, ⟨378, true, (28571/250000)⟩, ⟨137, true, (73091/500000)⟩, ⟨369, true, (6031/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (77581/250000)⟩, ⟨578, true, (71947/500000)⟩, ⟨279, true, (82717/500000)⟩, ⟨357, true, (159877/1000000)⟩, ⟨58, true, (408439/1000000)⟩, ⟨378, true, (28571/250000)⟩, ⟨137, true, (73091/500000)⟩, ⟨369, true, (6031/50000)⟩, ⟨467, true, (1914/15625)⟩, ⟨456, true, (46719/250000)⟩, ⟨16, true, (115657/1000000)⟩, ⟨78, true, (146049/1000000)⟩, ⟨46, true, (31081/250000)⟩, ⟨17, true, (97459/1000000)⟩, ⟨129, true, (54443/500000)⟩, ⟨478, true, (54647/500000)⟩, ⟨157, true, (18809/200000)⟩, ⟨127, true, (93199/500000)⟩, ⟨345, true, (145701/1000000)⟩, ⟨479, true, (106859/1000000)⟩, ⟨248, true, (126499/1000000)⟩, ⟨356, true, (10793/62500)⟩, ⟨358, true, (161479/1000000)⟩, ⟨126, true, (71581/500000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨125, false, (818667757423/1000000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29057408869/50000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨235, false, (37237/50000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨35, false, (434349/500000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨25, false, (665760066573/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56455765487/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 19, 20, 23, 24, 26, 27, 28, 30, 32, 33, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 75, 76, 77, 79, 81, 83, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 98, 101, 102, 104, 105, 106, 109, 110, 111, 112, 113, 114, 116, 117, 119, 121, 122, 123, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [41, 78, 3], ⟨37, false, (615821/1000000)⟩⟩, ⟨.polynomial 41, [84, 11, 60], ⟨13, true, (301657/1000000)⟩⟩, ⟨.polynomial 42, [82, 15, 55], ⟨14, true, (283459/1000000)⟩⟩, ⟨.polynomial 43, [77, 71, 24], ⟨235, true, (11209/31250)⟩⟩, ⟨.polynomial 44, [78, 27, 63], ⟨123, true, (164581/500000)⟩⟩, ⟨.polynomial 45, [75, 73, 14], ⟨245, true, (93219/250000)⟩⟩, ⟨.polynomial 46, [38, 23, 59], ⟨247, false, (56741/100000)⟩⟩, ⟨.polynomial 47, [77, 73, 15], ⟨247, true, (19281/62500)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (19281/62500)⟩, ⟨247, false, (56741/100000)⟩, ⟨245, true, (93219/250000)⟩, ⟨123, true, (164581/500000)⟩, ⟨235, true, (11209/31250)⟩, ⟨14, true, (283459/1000000)⟩, ⟨13, true, (301657/1000000)⟩, ⟨37, false, (615821/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [75, 10, 58], ⟨259, true, (175717/500000)⟩⟩, ⟨.polynomial 49, [11, 37, 55], ⟨278, false, (77201/125000)⟩⟩, ⟨.polynomial 50, [13, 67, 60], ⟨359, true, (345877/1000000)⟩⟩, ⟨.polynomial 51, [16, 68, 57], ⟨389, true, (75071/250000)⟩⟩, ⟨.polynomial 52, [65, 27, 61], ⟨148, true, (147647/500000)⟩⟩, ⟨.polynomial 53, [21, 32, 60], ⟨469, true, (64471/200000)⟩⟩, ⟨.polynomial 54, [30, 15, 63], ⟨158, true, (330939/1000000)⟩⟩, ⟨.polynomial 55, [13, 14], ⟨17, true, (60033/500000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (60033/500000)⟩, ⟨158, true, (330939/1000000)⟩, ⟨469, true, (64471/200000)⟩, ⟨148, true, (147647/500000)⟩, ⟨389, true, (75071/250000)⟩, ⟨359, true, (345877/1000000)⟩, ⟨278, false, (77201/125000)⟩, ⟨259, true, (175717/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [89, 9], ⟨234, true, (124251/1000000)⟩⟩, ⟨.polynomial 57, [65, 42], ⟨149, true, (67933/500000)⟩⟩, ⟨.polynomial 58, [36], ⟨135, false, (854299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [64, 89, 31, 105, 63, 58], ⟨56, false, (571129/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 90, 32, 106, 102, 92, 81], ⟨368, true, (61803/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 86, 96, 107, 102, 15, 76], ⟨456, true, (96859/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 87, 97, 108, 19, 93, 9], ⟨146, true, (359381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 88, 98, 109, 103, 15, 38], ⟨467, true, (16833/125000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (16833/125000)⟩, ⟨146, true, (359381/1000000)⟩, ⟨456, true, (96859/500000)⟩, ⟨368, true, (61803/500000)⟩, ⟨56, false, (571129/1000000)⟩, ⟨135, false, (854299/1000000)⟩, ⟨149, true, (67933/500000)⟩, ⟨234, true, (124251/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [64, 83, 34, 107, 28, 46, 9], ⟨568, true, (220899/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [5, 76, 101, 103, 107, 47, 4], ⟨378, true, (38769/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [64, 27, 37, 104, 103, 78, 74], ⟨179, true, (113187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 86, 50, 101, 91, 1, 76], ⟨678, true, (16647/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 87, 51, 102, 30, 85, 1], ⟨679, true, (13277/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [64, 88, 52, 103, 92, 17, 77], ⟨689, true, (342893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [64, 88, 96, 104, 117, 28, 14], ⟨16, true, (65361/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 9, 99, 101, 100, 22], ⟨269, true, (70453/500000)⟩⟩]
def state8 : List Endpoint := [⟨269, true, (70453/500000)⟩, ⟨16, true, (65361/500000)⟩, ⟨689, true, (342893/1000000)⟩, ⟨679, true, (13277/125000)⟩, ⟨678, true, (16647/125000)⟩, ⟨179, true, (113187/1000000)⟩, ⟨378, true, (38769/250000)⟩, ⟨568, true, (220899/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [65, 10, 100, 102, 63, 86], ⟨469, false, (627357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 86, 50, 25, 16, 95], ⟨347, true, (89091/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [66, 87, 51, 26, 29, 61], ⟨137, false, (44747/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [67, 88, 52, 27, 104, 17], ⟨479, true, (62857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [29, 12, 102, 106, 107, 53], ⟨126, true, (144299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [68, 23, 5, 107, 57, 100], ⟨268, true, (94021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 2, 40, 30, 110, 99, 26], ⟨378, true, (82997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [29, 11, 1, 105, 53, 12, 87], ⟨169, true, (33789/250000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (33789/250000)⟩, ⟨378, true, (82997/500000)⟩, ⟨268, true, (94021/1000000)⟩, ⟨126, true, (144299/1000000)⟩, ⟨479, true, (62857/500000)⟩, ⟨137, false, (44747/125000)⟩, ⟨347, true, (89091/500000)⟩, ⟨469, false, (627357/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨169, true, (33789/250000)⟩, ⟨378, true, (82997/500000)⟩, ⟨268, true, (94021/1000000)⟩, ⟨126, true, (144299/1000000)⟩, ⟨479, true, (62857/500000)⟩, ⟨137, false, (44747/125000)⟩, ⟨347, true, (89091/500000)⟩, ⟨469, false, (627357/1000000)⟩, ⟨269, true, (70453/500000)⟩, ⟨16, true, (65361/500000)⟩, ⟨689, true, (342893/1000000)⟩, ⟨679, true, (13277/125000)⟩, ⟨678, true, (16647/125000)⟩, ⟨179, true, (113187/1000000)⟩, ⟨568, true, (220899/1000000)⟩, ⟨467, true, (16833/125000)⟩, ⟨146, true, (359381/1000000)⟩, ⟨368, true, (61803/500000)⟩, ⟨135, false, (854299/1000000)⟩, ⟨149, true, (67933/500000)⟩, ⟨148, true, (147647/500000)⟩, ⟨359, true, (345877/1000000)⟩, ⟨245, true, (93219/250000)⟩, ⟨123, true, (164581/500000)⟩, ⟨235, true, (11209/31250)⟩, ⟨14, true, (283459/1000000)⟩, ⟨13, true, (301657/1000000)⟩, ⟨24, true, (77581/250000)⟩, ⟨578, true, (71947/500000)⟩, ⟨279, true, (82717/500000)⟩, ⟨357, true, (159877/1000000)⟩, ⟨137, true, (73091/500000)⟩, ⟨369, true, (6031/50000)⟩, ⟨129, true, (54443/500000)⟩, ⟨345, true, (145701/1000000)⟩, ⟨248, true, (126499/1000000)⟩, ⟨356, true, (10793/62500)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨125, false, (818667757423/1000000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨235, false, (37237/50000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨25, false, (665760066573/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56455765487/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 27, 29, 34, 35, 36, 37, 38, 40, 41, 42, 43, 46, 47, 54, 58, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 106, 107, 108, 110, 111, 112, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [41, 10, 8, 2, 22, 63, 62], ⟨456, true, (101273/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [41, 62, 32, 7, 68, 65], ⟨157, true, (111197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [42, 63, 33, 8, 23, 64, 62], ⟨579, true, (62189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 7, 68, 9, 29, 28, 81], ⟨17, true, (153569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 8, 69, 10, 27, 78, 37], ⟨127, true, (111029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 9, 70, 11, 71, 21, 5], ⟨167, true, (137499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [24, 4, 37, 36, 74, 69, 26], ⟨478, true, (65429/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [45, 65, 0, 68, 34, 95, 93], ⟨27, true, (16447/100000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (16447/100000)⟩, ⟨478, true, (65429/500000)⟩, ⟨167, true, (137499/1000000)⟩, ⟨127, true, (111029/500000)⟩, ⟨17, true, (153569/1000000)⟩, ⟨579, true, (62189/500000)⟩, ⟨157, true, (111197/1000000)⟩, ⟨456, true, (101273/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [46, 66, 1, 69, 53, 43], ⟨247, false, (524279/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 67, 37, 7, 94, 35, 92], ⟨37, true, (332817/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 68, 38, 8, 90, 19, 87], ⟨67, true, (6111/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 69, 39, 9, 47, 77, 28], ⟨367, true, (13363/125000)⟩⟩, ⟨.polynomial 59, [0, 71], ⟨35, true, (353377/500000)⟩⟩, ⟨.polynomial 60, [83, 7], ⟨124, true, (737349/1000000)⟩⟩, ⟨.polynomial 61, [84, 25], ⟨249, true, (353033/500000)⟩⟩, ⟨.polynomial 62, [85, 26], ⟨289, true, (353033/500000)⟩⟩]
def state11 : List Endpoint := [⟨289, true, (353033/500000)⟩, ⟨249, true, (353033/500000)⟩, ⟨124, true, (737349/1000000)⟩, ⟨35, true, (353377/500000)⟩, ⟨367, true, (13363/125000)⟩, ⟨67, true, (6111/50000)⟩, ⟨37, true, (332817/1000000)⟩, ⟨247, false, (524279/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [8, 95, 87], ⟨25, true, (35047/100000)⟩⟩, ⟨.polynomial 64, [101, 26, 83], ⟨13, true, (158361/500000)⟩⟩, ⟨.polynomial 65, [102, 95, 35], ⟨38, true, (154803/500000)⟩⟩, ⟨.polynomial 66, [100, 15, 80], ⟨14, true, (339569/1000000)⟩⟩, ⟨.polynomial 67, [96, 23, 86], ⟨123, true, (330299/1000000)⟩⟩, ⟨.polynomial 68, [97, 91, 9], ⟨237, true, (36613/125000)⟩⟩, ⟨.polynomial 69, [98, 30, 54], ⟨239, true, (177263/500000)⟩⟩, ⟨.polynomial 1, [96, 95, 22], ⟨245, true, (194273/500000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (194273/500000)⟩, ⟨239, true, (177263/500000)⟩, ⟨237, true, (36613/125000)⟩, ⟨123, true, (330299/1000000)⟩, ⟨14, true, (339569/1000000)⟩, ⟨38, true, (154803/500000)⟩, ⟨13, true, (158361/500000)⟩, ⟨25, true, (35047/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [97, 94, 39], ⟨247, true, (40083/125000)⟩⟩, ⟨.polynomial 71, [96, 20, 23], ⟨125, true, (85251/200000)⟩⟩, ⟨.polynomial 72, [98, 28, 40], ⟨258, true, (5099/12500)⟩⟩, ⟨.polynomial 73, [97, 29, 39], ⟨278, true, (320197/1000000)⟩⟩, ⟨.polynomial 74, [29, 93, 85], ⟨389, true, (175997/500000)⟩⟩, ⟨.polynomial 75, [90, 22, 87], ⟨148, true, (158429/500000)⟩⟩, ⟨.polynomial 76, [89, 27, 41], ⟨569, true, (161797/500000)⟩⟩, ⟨.polynomial 77, [89, 44, 88], ⟨189, true, (299187/1000000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (299187/1000000)⟩, ⟨569, true, (161797/500000)⟩, ⟨148, true, (158429/500000)⟩, ⟨389, true, (175997/500000)⟩, ⟨278, true, (320197/1000000)⟩, ⟨258, true, (5099/12500)⟩, ⟨125, true, (85251/200000)⟩, ⟨247, true, (40083/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [59, 65, 120, 17, 77], ⟨29, true, (23489/200000)⟩⟩, ⟨.polynomial 5, [12, 68, 108, 19, 75], ⟨234, true, (132297/1000000)⟩⟩, ⟨.polynomial 79, [20, 104, 107, 29, 25], ⟨126, true, (34037/200000)⟩⟩, ⟨.polynomial 80, [108, 64, 20, 105, 26], ⟨269, true, (4831/31250)⟩⟩, ⟨.polynomial 81, [109, 20, 71, 0, 80], ⟨268, true, (48639/500000)⟩⟩, ⟨.polynomial 7, [24, 105, 18, 71, 90], ⟨358, true, (176901/1000000)⟩⟩, ⟨.polynomial 8, [20, 106, 19, 107, 91], ⟨138, true, (270189/1000000)⟩⟩, ⟨.polynomial 11, [5, 9, 25, 107, 79], ⟨248, true, (147427/1000000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (147427/1000000)⟩, ⟨138, true, (270189/1000000)⟩, ⟨358, true, (176901/1000000)⟩, ⟨268, true, (48639/500000)⟩, ⟨269, true, (4831/31250)⟩, ⟨126, true, (34037/200000)⟩, ⟨234, true, (132297/1000000)⟩, ⟨29, true, (23489/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨248, true, (147427/1000000)⟩, ⟨138, true, (270189/1000000)⟩, ⟨358, true, (176901/1000000)⟩, ⟨268, true, (48639/500000)⟩, ⟨126, true, (34037/200000)⟩, ⟨29, true, (23489/200000)⟩, ⟨189, true, (299187/1000000)⟩, ⟨569, true, (161797/500000)⟩, ⟨148, true, (158429/500000)⟩, ⟨389, true, (175997/500000)⟩, ⟨278, true, (320197/1000000)⟩, ⟨258, true, (5099/12500)⟩, ⟨125, true, (85251/200000)⟩, ⟨247, true, (40083/125000)⟩, ⟨245, true, (194273/500000)⟩, ⟨239, true, (177263/500000)⟩, ⟨237, true, (36613/125000)⟩, ⟨14, true, (339569/1000000)⟩, ⟨38, true, (154803/500000)⟩, ⟨13, true, (158361/500000)⟩, ⟨25, true, (35047/100000)⟩, ⟨289, true, (353033/500000)⟩, ⟨249, true, (353033/500000)⟩, ⟨124, true, (737349/1000000)⟩, ⟨35, true, (353377/500000)⟩, ⟨67, true, (6111/50000)⟩, ⟨37, true, (332817/1000000)⟩, ⟨247, false, (524279/1000000)⟩, ⟨127, true, (111029/500000)⟩, ⟨17, true, (153569/1000000)⟩, ⟨579, true, (62189/500000)⟩, ⟨456, true, (101273/500000)⟩, ⟨169, true, (33789/250000)⟩, ⟨378, true, (82997/500000)⟩, ⟨137, false, (44747/125000)⟩, ⟨469, false, (627357/1000000)⟩, ⟨16, true, (65361/500000)⟩, ⟨679, true, (13277/125000)⟩, ⟨678, true, (16647/125000)⟩, ⟨467, true, (16833/125000)⟩, ⟨368, true, (61803/500000)⟩, ⟨149, true, (67933/500000)⟩, ⟨235, true, (11209/31250)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨125, false, (818667757423/1000000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨235, false, (37237/50000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨25, false, (665760066573/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56455765487/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 35, 36, 37, 39, 40, 41, 45, 47, 49, 51, 52, 55, 57, 59, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 124, 127, 128, 129] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [14, 67, 13, 70, 51], ⟨457, true, (67099/500000)⟩⟩, ⟨.polynomial 83, [14, 9, 1, 68, 52], ⟨478, true, (8511/62500)⟩⟩, ⟨.polynomial 12, [15, 43, 24, 69, 53], ⟨479, true, (4031/31250)⟩⟩, ⟨.polynomial 13, [27, 72, 89, 5, 59], ⟨345, true, (76903/500000)⟩⟩, ⟨.polynomial 20, [9, 10, 87, 25, 59], ⟨129, true, (115771/1000000)⟩⟩, ⟨.polynomial 23, [28, 23, 13, 95, 5, 24, 64], ⟨128, true, (60739/125000)⟩⟩, ⟨.polynomial 23, [29, 24, 14, 96, 6, 25, 54], ⟨34, true, (364981/1000000)⟩⟩, ⟨.polynomial 25, [30, 89, 15, 95, 7, 43, 55], ⟨46, true, (70319/500000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (70319/500000)⟩, ⟨34, true, (364981/1000000)⟩, ⟨128, true, (60739/125000)⟩, ⟨129, true, (115771/1000000)⟩, ⟨345, true, (76903/500000)⟩, ⟨479, true, (4031/31250)⟩, ⟨478, true, (8511/62500)⟩, ⟨457, true, (67099/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [16, 34, 9, 93, 82, 37, 54], ⟨78, true, (193289/1000000)⟩⟩, ⟨.polynomial 29, [28, 87, 81, 29, 96, 21, 63], ⟨16, true, (27309/200000)⟩⟩, ⟨.polynomial 84, [33, 50, 18, 91, 10, 82, 58], ⟨346, true, (6441/40000)⟩⟩, ⟨.polynomial 32, [17, 92, 32, 83, 6, 51, 59], ⟨369, true, (129231/1000000)⟩⟩, ⟨.polynomial 33, [6, 83, 18, 28, 7, 45, 59], ⟨137, true, (173553/1000000)⟩⟩, ⟨.polynomial 35, [37, 21, 15, 30, 31, 83, 59], ⟨58, true, (95759/200000)⟩⟩, ⟨.polynomial 36, [56, 81, 91, 89, 30, 84, 65], ⟨357, true, (172597/1000000)⟩⟩, ⟨.polynomial 37, [31, 56, 86, 38, 30, 82, 61], ⟨279, true, (94293/500000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (94293/500000)⟩, ⟨357, true, (172597/1000000)⟩, ⟨58, true, (95759/200000)⟩, ⟨137, true, (173553/1000000)⟩, ⟨369, true, (129231/1000000)⟩, ⟨346, true, (6441/40000)⟩, ⟨16, true, (27309/200000)⟩, ⟨78, true, (193289/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [93, 24, 26, 86, 27, 83, 67], ⟨578, true, (170991/1000000)⟩⟩, ⟨.polynomial 85, [97, 14, 26, 30, 32, 15, 64], ⟨347, true, (39529/200000)⟩⟩, ⟨.polynomial 86, [11, 82, 92, 47, 36, 85, 52], ⟨48, true, (215149/1000000)⟩⟩, ⟨.polynomial 87, [89, 56, 86, 26, 18, 51, 54], ⟨157, true, (117803/1000000)⟩⟩, ⟨.polynomial 39, [108, 12, 99], ⟨24, true, (163319/500000)⟩⟩, ⟨.polynomial 88, [108, 13, 10], ⟨34, true, (394663/1000000)⟩⟩, ⟨.polynomial 41, [109, 12, 94], ⟨13, true, (64509/200000)⟩⟩, ⟨.polynomial 44, [104, 27, 95], ⟨123, true, (71237/200000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (71237/200000)⟩, ⟨13, true, (64509/200000)⟩, ⟨34, true, (394663/1000000)⟩, ⟨24, true, (163319/500000)⟩, ⟨157, true, (117803/1000000)⟩, ⟨48, true, (215149/1000000)⟩, ⟨347, true, (39529/200000)⟩, ⟨578, true, (170991/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [75, 37, 91], ⟨127, false, (54143/125000)⟩⟩, ⟨.polynomial 89, [101, 28, 63], ⟨278, true, (161727/500000)⟩⟩, ⟨.polynomial 49, [10, 73, 89], ⟨278, false, (74307/125000)⟩⟩, ⟨.polynomial 90, [9, 14, 94], ⟨134, true, (232099/500000)⟩⟩, ⟨.polynomial 50, [13, 99, 58], ⟨359, true, (15599/40000)⟩⟩, ⟨.polynomial 52, [96, 27, 93], ⟨148, true, (5034/15625)⟩⟩, ⟨.polynomial 53, [69, 27, 67], ⟨469, true, (23117/62500)⟩⟩, ⟨.polynomial 54, [11, 14, 95], ⟨158, true, (190897/500000)⟩⟩]
def state18 : List Endpoint := [⟨158, true, (190897/500000)⟩, ⟨469, true, (23117/62500)⟩, ⟨148, true, (5034/15625)⟩, ⟨359, true, (15599/40000)⟩, ⟨134, true, (232099/500000)⟩, ⟨278, false, (74307/125000)⟩, ⟨278, true, (161727/500000)⟩, ⟨127, false, (54143/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨158, true, (190897/500000)⟩, ⟨469, true, (23117/62500)⟩, ⟨148, true, (5034/15625)⟩, ⟨359, true, (15599/40000)⟩, ⟨134, true, (232099/500000)⟩, ⟨278, false, (74307/125000)⟩, ⟨278, true, (161727/500000)⟩, ⟨127, false, (54143/125000)⟩, ⟨123, true, (71237/200000)⟩, ⟨13, true, (64509/200000)⟩, ⟨34, true, (394663/1000000)⟩, ⟨24, true, (163319/500000)⟩, ⟨48, true, (215149/1000000)⟩, ⟨347, true, (39529/200000)⟩, ⟨578, true, (170991/1000000)⟩, ⟨279, true, (94293/500000)⟩, ⟨357, true, (172597/1000000)⟩, ⟨58, true, (95759/200000)⟩, ⟨137, true, (173553/1000000)⟩, ⟨369, true, (129231/1000000)⟩, ⟨346, true, (6441/40000)⟩, ⟨16, true, (27309/200000)⟩, ⟨78, true, (193289/1000000)⟩, ⟨46, true, (70319/500000)⟩, ⟨129, true, (115771/1000000)⟩, ⟨345, true, (76903/500000)⟩, ⟨478, true, (8511/62500)⟩, ⟨248, true, (147427/1000000)⟩, ⟨358, true, (176901/1000000)⟩, ⟨268, true, (48639/500000)⟩, ⟨126, true, (34037/200000)⟩, ⟨189, true, (299187/1000000)⟩, ⟨389, true, (175997/500000)⟩, ⟨247, true, (40083/125000)⟩, ⟨245, true, (194273/500000)⟩, ⟨14, true, (339569/1000000)⟩, ⟨38, true, (154803/500000)⟩, ⟨289, true, (353033/500000)⟩, ⟨249, true, (353033/500000)⟩, ⟨124, true, (737349/1000000)⟩, ⟨35, true, (353377/500000)⟩, ⟨67, true, (6111/50000)⟩, ⟨247, false, (524279/1000000)⟩, ⟨127, true, (111029/500000)⟩, ⟨17, true, (153569/1000000)⟩, ⟨456, true, (101273/500000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨125, false, (818667757423/1000000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨25, false, (665760066573/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 32, 34, 35, 36, 38, 41, 45, 46, 49, 50, 53, 54, 55, 56, 57, 59, 60, 61, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [31, 47], ⟨149, true, (145697/1000000)⟩⟩, ⟨.polynomial 91, [5], ⟨145, false, (267901/500000)⟩⟩, ⟨.polynomial 58, [27], ⟨135, false, (423097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [67, 83, 26, 92, 66, 62], ⟨56, false, (570429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 84, 27, 93, 40, 85, 80], ⟨368, true, (64321/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 34, 88, 94, 40, 44, 7], ⟨146, true, (400073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 35, 89, 95, 92, 39, 32], ⟨467, true, (141683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [67, 81, 28, 95, 19, 83, 9], ⟨468, true, (143131/1000000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (143131/1000000)⟩, ⟨467, true, (141683/1000000)⟩, ⟨146, true, (400073/1000000)⟩, ⟨368, true, (64321/500000)⟩, ⟨56, false, (570429/1000000)⟩, ⟨135, false, (423097/500000)⟩, ⟨145, false, (267901/500000)⟩, ⟨149, true, (145697/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 82, 29, 96, 25, 36, 8], ⟨568, true, (3894/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [5, 76, 50, 94, 45, 37, 4], ⟨378, true, (33697/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 24, 32, 95, 94, 78, 41], ⟨179, true, (57689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 85, 41, 93, 17, 1, 77], ⟨678, true, (29119/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 86, 42, 94, 27, 85, 1], ⟨679, true, (13729/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 87, 43, 95, 50, 45, 44], ⟨689, true, (74207/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [69, 59, 93, 94, 66, 12], ⟨156, false, (670201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [69, 84, 58, 48, 23, 64], ⟨137, false, (344239/1000000)⟩⟩]
def state20 : List Endpoint := [⟨137, false, (344239/1000000)⟩, ⟨156, false, (670201/1000000)⟩, ⟨689, true, (74207/200000)⟩, ⟨679, true, (13729/125000)⟩, ⟨678, true, (29119/200000)⟩, ⟨179, true, (57689/500000)⟩, ⟨378, true, (33697/200000)⟩, ⟨568, true, (3894/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 85, 59, 49, 54, 15], ⟨479, true, (66357/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [59, 10, 94, 97, 107, 52, 61], ⟨16, true, (73741/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [60, 11, 95, 98, 56, 33], ⟨269, true, (158699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [72, 20, 0, 99, 46, 56], ⟨268, true, (50831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [73, 21, 1, 100, 73], ⟨469, false, (624343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 4, 36, 54, 102, 97, 53], ⟨378, true, (187801/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [27, 10, 2, 99, 46, 11, 53], ⟨169, true, (14423/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [73, 9, 4, 3, 57, 94, 93], ⟨456, true, (109087/500000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (109087/500000)⟩, ⟨169, true, (14423/100000)⟩, ⟨378, true, (187801/1000000)⟩, ⟨469, false, (624343/1000000)⟩, ⟨268, true, (50831/500000)⟩, ⟨269, true, (158699/1000000)⟩, ⟨16, true, (73741/500000)⟩, ⟨479, true, (66357/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [73, 93, 42, 37, 99, 96], ⟨157, true, (15003/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [74, 94, 43, 38, 28, 95, 93], ⟨579, true, (2597/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [74, 9, 99, 39, 35, 61, 110], ⟨17, true, (41649/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [75, 10, 100, 40, 35, 66, 51], ⟨127, true, (239427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [76, 11, 101, 41, 102, 22, 5], ⟨167, true, (73159/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [26, 4, 47, 45, 105, 100, 31], ⟨478, true, (4367/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [77, 96, 0, 99, 50, 104, 25], ⟨367, true, (11137/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [16, 2, 98, 6, 56, 35, 51], ⟨347, true, (19817/100000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (19817/100000)⟩, ⟨367, true, (11137/100000)⟩, ⟨478, true, (4367/31250)⟩, ⟨167, true, (73159/500000)⟩, ⟨127, true, (239427/1000000)⟩, ⟨17, true, (41649/250000)⟩, ⟨579, true, (2597/20000)⟩, ⟨157, true, (15003/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (19817/100000)⟩, ⟨367, true, (11137/100000)⟩, ⟨478, true, (4367/31250)⟩, ⟨167, true, (73159/500000)⟩, ⟨127, true, (239427/1000000)⟩, ⟨17, true, (41649/250000)⟩, ⟨579, true, (2597/20000)⟩, ⟨157, true, (15003/125000)⟩, ⟨456, true, (109087/500000)⟩, ⟨169, true, (14423/100000)⟩, ⟨378, true, (187801/1000000)⟩, ⟨469, false, (624343/1000000)⟩, ⟨268, true, (50831/500000)⟩, ⟨269, true, (158699/1000000)⟩, ⟨16, true, (73741/500000)⟩, ⟨137, false, (344239/1000000)⟩, ⟨679, true, (13729/125000)⟩, ⟨678, true, (29119/200000)⟩, ⟨179, true, (57689/500000)⟩, ⟨568, true, (3894/15625)⟩, ⟨468, true, (143131/1000000)⟩, ⟨467, true, (141683/1000000)⟩, ⟨146, true, (400073/1000000)⟩, ⟨368, true, (64321/500000)⟩, ⟨149, true, (145697/1000000)⟩, ⟨127, false, (54143/125000)⟩, ⟨123, true, (71237/200000)⟩, ⟨13, true, (64509/200000)⟩, ⟨34, true, (394663/1000000)⟩, ⟨24, true, (163319/500000)⟩, ⟨578, true, (170991/1000000)⟩, ⟨279, true, (94293/500000)⟩, ⟨137, true, (173553/1000000)⟩, ⟨369, true, (129231/1000000)⟩, ⟨129, true, (115771/1000000)⟩, ⟨345, true, (76903/500000)⟩, ⟨248, true, (147427/1000000)⟩, ⟨38, true, (154803/500000)⟩, ⟨35, true, (353377/500000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 23, 24, 25, 26, 27, 31, 39, 40, 41, 42, 43, 46, 47, 50, 51, 56, 57, 59, 68, 72, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 56, 30, 7, 38, 27, 37], ⟨37, true, (359941/1000000)⟩⟩, ⟨.polynomial 59, [2, 58], ⟨35, true, (35561/50000)⟩⟩, ⟨.polynomial 60, [69, 5], ⟨124, true, (93271/125000)⟩⟩, ⟨.polynomial 61, [70, 19], ⟨249, true, (354841/500000)⟩⟩, ⟨.polynomial 62, [71, 20], ⟨289, true, (354841/500000)⟩⟩, ⟨.polynomial 64, [83, 19, 69], ⟨13, true, (166741/500000)⟩⟩, ⟨.polynomial 65, [84, 79, 29], ⟨38, true, (157321/500000)⟩⟩, ⟨.polynomial 66, [83, 12, 66], ⟨14, true, (88149/250000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (88149/250000)⟩, ⟨38, true, (157321/500000)⟩, ⟨13, true, (166741/500000)⟩, ⟨289, true, (354841/500000)⟩, ⟨249, true, (354841/500000)⟩, ⟨124, true, (93271/125000)⟩, ⟨35, true, (35561/50000)⟩, ⟨37, true, (359941/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [80, 75, 9], ⟨237, true, (29737/100000)⟩⟩, ⟨.polynomial 69, [81, 22, 42], ⟨239, true, (38093/100000)⟩⟩, ⟨.polynomial 1, [80, 79, 18], ⟨245, true, (202087/500000)⟩⟩, ⟨.polynomial 2, [57, 15, 70], ⟨247, false, (514381/1000000)⟩⟩, ⟨.polynomial 70, [82, 79, 33], ⟨247, true, (327683/1000000)⟩⟩, ⟨.polynomial 72, [82, 25, 32], ⟨258, true, (221939/500000)⟩⟩, ⟨.polynomial 73, [81, 26, 31], ⟨278, true, (340257/1000000)⟩⟩, ⟨.polynomial 92, [15, 47, 74], ⟨134, true, (464723/1000000)⟩⟩]
def state24 : List Endpoint := [⟨134, true, (464723/1000000)⟩, ⟨278, true, (340257/1000000)⟩, ⟨258, true, (221939/500000)⟩, ⟨247, true, (327683/1000000)⟩, ⟨247, false, (514381/1000000)⟩, ⟨245, true, (202087/500000)⟩, ⟨239, true, (38093/100000)⟩, ⟨237, true, (29737/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 74, [26, 79, 71], ⟨389, true, (373801/1000000)⟩⟩, ⟨.polynomial 75, [76, 19, 73], ⟨148, true, (20359/62500)⟩⟩, ⟨.polynomial 76, [75, 24, 34], ⟨569, true, (166341/500000)⟩⟩, ⟨.polynomial 77, [75, 37, 74], ⟨189, true, (150689/500000)⟩⟩, ⟨.polynomial 78, [49, 54, 100, 16, 66], ⟨29, true, (30649/250000)⟩⟩, ⟨.polynomial 5, [47, 57, 92, 18, 65], ⟨234, true, (73071/500000)⟩⟩, ⟨.polynomial 79, [19, 89, 92, 26, 10], ⟨126, true, (35639/200000)⟩⟩, ⟨.polynomial 80, [93, 54, 19, 90, 11], ⟨269, true, (81203/500000)⟩⟩]
def state25 : List Endpoint := [⟨269, true, (81203/500000)⟩, ⟨126, true, (35639/200000)⟩, ⟨234, true, (73071/500000)⟩, ⟨29, true, (30649/250000)⟩, ⟨189, true, (150689/500000)⟩, ⟨569, true, (166341/500000)⟩, ⟨148, true, (20359/62500)⟩, ⟨389, true, (373801/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 81, [94, 19, 60, 0, 69], ⟨268, true, (10267/100000)⟩⟩, ⟨.polynomial 7, [23, 91, 18, 60, 77], ⟨358, true, (91403/500000)⟩⟩, ⟨.polynomial 8, [20, 92, 19, 10, 78], ⟨138, true, (141437/500000)⟩⟩, ⟨.polynomial 93, [55, 9, 19, 93, 69], ⟨48, true, (43057/200000)⟩⟩, ⟨.polynomial 11, [6, 10, 25, 94, 70], ⟨248, true, (39027/250000)⟩⟩, ⟨.polynomial 82, [18, 88, 16, 91, 75], ⟨457, true, (68959/500000)⟩⟩, ⟨.polynomial 12, [17, 54, 26, 89, 76], ⟨479, true, (134319/1000000)⟩⟩, ⟨.polynomial 13, [29, 92, 108, 5, 81], ⟨345, true, (31373/200000)⟩⟩]
def state26 : List Endpoint := [⟨345, true, (31373/200000)⟩, ⟨479, true, (134319/1000000)⟩, ⟨457, true, (68959/500000)⟩, ⟨248, true, (39027/250000)⟩, ⟨48, true, (43057/200000)⟩, ⟨138, true, (141437/500000)⟩, ⟨358, true, (91403/500000)⟩, ⟨268, true, (10267/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [19, 88, 17, 91, 57], ⟨478, true, (35853/250000)⟩⟩, ⟨.polynomial 20, [12, 13, 107, 28, 82], ⟨129, true, (29559/250000)⟩⟩, ⟨.polynomial 25, [31, 107, 16, 113, 5, 48, 78], ⟨46, true, (36777/250000)⟩⟩, ⟨.polynomial 26, [17, 34, 8, 111, 101, 40, 77], ⟨78, true, (42443/200000)⟩⟩, ⟨.polynomial 94, [102, 116, 8, 62, 29, 33, 88], ⟨128, true, (255451/500000)⟩⟩, ⟨.polynomial 84, [34, 60, 19, 109, 8, 101, 81], ⟨346, true, (33759/200000)⟩⟩, ⟨.polynomial 32, [18, 110, 33, 102, 4, 61, 82], ⟨369, true, (65479/500000)⟩⟩, ⟨.polynomial 33, [2, 102, 19, 30, 5, 49, 82], ⟨137, true, (36377/200000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (36377/200000)⟩, ⟨369, true, (65479/500000)⟩, ⟨346, true, (33759/200000)⟩, ⟨128, true, (255451/500000)⟩, ⟨78, true, (42443/200000)⟩, ⟨46, true, (36777/250000)⟩, ⟨129, true, (29559/250000)⟩, ⟨478, true, (35853/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨137, true, (36377/200000)⟩, ⟨369, true, (65479/500000)⟩, ⟨346, true, (33759/200000)⟩, ⟨78, true, (42443/200000)⟩, ⟨46, true, (36777/250000)⟩, ⟨129, true, (29559/250000)⟩, ⟨478, true, (35853/250000)⟩, ⟨345, true, (31373/200000)⟩, ⟨479, true, (134319/1000000)⟩, ⟨457, true, (68959/500000)⟩, ⟨248, true, (39027/250000)⟩, ⟨48, true, (43057/200000)⟩, ⟨268, true, (10267/100000)⟩, ⟨126, true, (35639/200000)⟩, ⟨189, true, (150689/500000)⟩, ⟨569, true, (166341/500000)⟩, ⟨148, true, (20359/62500)⟩, ⟨389, true, (373801/1000000)⟩, ⟨278, true, (340257/1000000)⟩, ⟨258, true, (221939/500000)⟩, ⟨247, true, (327683/1000000)⟩, ⟨247, false, (514381/1000000)⟩, ⟨245, true, (202087/500000)⟩, ⟨239, true, (38093/100000)⟩, ⟨237, true, (29737/100000)⟩, ⟨14, true, (88149/250000)⟩, ⟨38, true, (157321/500000)⟩, ⟨13, true, (166741/500000)⟩, ⟨289, true, (354841/500000)⟩, ⟨249, true, (354841/500000)⟩, ⟨124, true, (93271/125000)⟩, ⟨35, true, (35561/50000)⟩, ⟨127, true, (239427/1000000)⟩, ⟨17, true, (41649/250000)⟩, ⟨169, true, (14423/100000)⟩, ⟨378, true, (187801/1000000)⟩, ⟨469, false, (624343/1000000)⟩, ⟨16, true, (73741/500000)⟩, ⟨137, false, (344239/1000000)⟩, ⟨679, true, (13729/125000)⟩, ⟨678, true, (29119/200000)⟩, ⟨468, true, (143131/1000000)⟩, ⟨146, true, (400073/1000000)⟩, ⟨368, true, (64321/500000)⟩, ⟨149, true, (145697/1000000)⟩, ⟨34, true, (394663/1000000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 44, 45, 49, 50, 51, 54, 55, 56, 57, 60, 62, 63, 64, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [24, 44, 70, 30, 23, 66, 49], ⟨279, true, (197667/1000000)⟩⟩, ⟨.polynomial 38, [76, 17, 19, 70, 20, 67, 54], ⟨578, true, (90821/500000)⟩⟩, ⟨.polynomial 85, [80, 10, 19, 22, 25, 8, 52], ⟨347, true, (216439/1000000)⟩⟩, ⟨.polynomial 95, [76, 40, 14, 74, 29, 45, 62], ⟨168, true, (50951/200000)⟩⟩, ⟨.polynomial 86, [49, 67, 77, 37, 30, 70, 42], ⟨48, true, (118317/500000)⟩⟩, ⟨.polynomial 96, [82, 68, 79, 21, 25, 1, 56], ⟨467, true, (73381/500000)⟩⟩, ⟨.polynomial 97, [13, 86, 90, 49, 37, 47, 65], ⟨568, true, (8201/31250)⟩⟩, ⟨.polynomial 87, [76, 46, 73, 22, 16, 41, 43], ⟨157, true, (24787/200000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (24787/200000)⟩, ⟨568, true, (8201/31250)⟩, ⟨467, true, (73381/500000)⟩, ⟨48, true, (118317/500000)⟩, ⟨168, true, (50951/200000)⟩, ⟨347, true, (216439/1000000)⟩, ⟨578, true, (90821/500000)⟩, ⟨279, true, (197667/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 39, [94, 12, 85], ⟨24, true, (83277/250000)⟩⟩, ⟨.polynomial 98, [95, 89, 21], ⟨28, true, (28867/100000)⟩⟩, ⟨.polynomial 88, [95, 14, 12], ⟨34, true, (408903/1000000)⟩⟩, ⟨.polynomial 44, [90, 24, 82], ⟨123, true, (72839/200000)⟩⟩, ⟨.polynomial 99, [65, 89, 25], ⟨146, false, (575613/1000000)⟩⟩, ⟨.polynomial 47, [90, 87, 7], ⟨247, true, (166381/500000)⟩⟩, ⟨.polynomial 89, [88, 26, 54], ⟨278, true, (68253/200000)⟩⟩, ⟨.polynomial 49, [14, 65, 77], ⟨278, false, (4683/8000)⟩⟩]
def state29 : List Endpoint := [⟨278, false, (4683/8000)⟩, ⟨278, true, (68253/200000)⟩, ⟨247, true, (166381/500000)⟩, ⟨146, false, (575613/1000000)⟩, ⟨123, true, (72839/200000)⟩, ⟨34, true, (408903/1000000)⟩, ⟨28, true, (28867/100000)⟩, ⟨24, true, (83277/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 90, [13, 16, 82], ⟨134, true, (122831/250000)⟩⟩, ⟨.polynomial 52, [83, 23, 80], ⟨148, true, (82353/250000)⟩⟩, ⟨.polynomial 53, [12, 26, 57], ⟨469, true, (390913/1000000)⟩⟩, ⟨.polynomial 57, [33, 66], ⟨149, true, (36691/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 97, 24, 106, 46, 98, 93], ⟨368, true, (129471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 33, 101, 107, 46, 51, 3], ⟨146, true, (102231/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 93, 59, 107, 17, 95, 4], ⟨468, true, (14723/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 21, 26, 105, 104, 88, 37], ⟨179, true, (3613/31250)⟩⟩]
def state30 : List Endpoint := [⟨179, true, (3613/31250)⟩, ⟨468, true, (14723/100000)⟩, ⟨146, true, (102231/250000)⟩, ⟨368, true, (129471/1000000)⟩, ⟨149, true, (36691/250000)⟩, ⟨469, true, (390913/1000000)⟩, ⟨148, true, (82353/250000)⟩, ⟨134, true, (122831/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [79, 95, 37, 103, 9, 59, 87], ⟨678, true, (30869/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 96, 38, 104, 24, 95, 1], ⟨679, true, (55581/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 97, 39, 105, 54, 43, 40], ⟨689, true, (189721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [80, 93, 59, 13, 80], ⟨127, false, (210523/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [81, 94, 60, 14, 16, 77], ⟨137, false, (332651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [82, 95, 61, 15, 39, 11], ⟨478, true, (14659/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [83, 96, 62, 16, 59, 10], ⟨479, true, (33903/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [52, 25, 105, 108, 118, 56, 64], ⟨16, true, (153241/1000000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (153241/1000000)⟩, ⟨479, true, (33903/250000)⟩, ⟨478, true, (14659/100000)⟩, ⟨137, false, (332651/1000000)⟩, ⟨127, false, (210523/500000)⟩, ⟨689, true, (189721/500000)⟩, ⟨679, true, (55581/500000)⟩, ⟨678, true, (30869/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [53, 26, 106, 109, 61, 31], ⟨269, true, (10253/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [85, 14, 0, 110, 43, 61], ⟨268, true, (26143/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [86, 15, 1, 111, 86], ⟨469, false, (309497/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 4, 34, 21, 113, 108, 52], ⟨378, true, (199661/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [20, 11, 2, 110, 41, 12, 50], ⟨169, true, (145819/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [87, 10, 4, 3, 59, 105, 104], ⟨456, true, (227779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [86, 7, 108, 35, 65, 63, 119], ⟨17, true, (171227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [87, 8, 109, 36, 27, 69, 44], ⟨127, true, (244703/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (244703/1000000)⟩, ⟨17, true, (171227/1000000)⟩, ⟨456, true, (227779/1000000)⟩, ⟨169, true, (145819/1000000)⟩, ⟨378, true, (199661/1000000)⟩, ⟨469, false, (309497/500000)⟩, ⟨268, true, (26143/250000)⟩, ⟨269, true, (10253/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (244703/1000000)⟩, ⟨17, true, (171227/1000000)⟩, ⟨456, true, (227779/1000000)⟩, ⟨169, true, (145819/1000000)⟩, ⟨378, true, (199661/1000000)⟩, ⟨469, false, (309497/500000)⟩, ⟨268, true, (26143/250000)⟩, ⟨269, true, (10253/62500)⟩, ⟨16, true, (153241/1000000)⟩, ⟨479, true, (33903/250000)⟩, ⟨478, true, (14659/100000)⟩, ⟨137, false, (332651/1000000)⟩, ⟨127, false, (210523/500000)⟩, ⟨679, true, (55581/500000)⟩, ⟨678, true, (30869/200000)⟩, ⟨179, true, (3613/31250)⟩, ⟨468, true, (14723/100000)⟩, ⟨146, true, (102231/250000)⟩, ⟨368, true, (129471/1000000)⟩, ⟨149, true, (36691/250000)⟩, ⟨134, true, (122831/250000)⟩, ⟨247, true, (166381/500000)⟩, ⟨146, false, (575613/1000000)⟩, ⟨123, true, (72839/200000)⟩, ⟨34, true, (408903/1000000)⟩, ⟨28, true, (28867/100000)⟩, ⟨24, true, (83277/250000)⟩, ⟨157, true, (24787/200000)⟩, ⟨568, true, (8201/31250)⟩, ⟨467, true, (73381/500000)⟩, ⟨48, true, (118317/500000)⟩, ⟨168, true, (50951/200000)⟩, ⟨347, true, (216439/1000000)⟩, ⟨578, true, (90821/500000)⟩, ⟨279, true, (197667/1000000)⟩, ⟨369, true, (65479/500000)⟩, ⟨346, true, (33759/200000)⟩, ⟨129, true, (29559/250000)⟩, ⟨345, true, (31373/200000)⟩, ⟨248, true, (39027/250000)⟩, ⟨126, true, (35639/200000)⟩, ⟨569, true, (166341/500000)⟩, ⟨38, true, (157321/500000)⟩, ⟨13, true, (166741/500000)⟩, ⟨35, true, (35561/50000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 45, 47, 50, 53, 55, 66, 67, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 9, 69, 32, 70, 17, 3], ⟨167, true, (74627/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 0, 30, 66, 67, 65, 42], ⟨579, true, (32931/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [48, 64, 12, 67, 28, 88, 27], ⟨27, true, (8511/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [49, 65, 13, 68, 39, 73, 21], ⟨367, true, (112893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [49, 66, 37, 31, 48, 47, 46], ⟨37, true, (5726/15625)⟩⟩, ⟨.polynomial 59, [1, 68], ⟨35, true, (712743/1000000)⟩⟩, ⟨.polynomial 60, [79, 5], ⟨124, true, (46819/62500)⟩⟩, ⟨.polynomial 61, [80, 20], ⟨249, true, (177753/250000)⟩⟩]
def state33 : List Endpoint := [⟨249, true, (177753/250000)⟩, ⟨124, true, (46819/62500)⟩, ⟨35, true, (712743/1000000)⟩, ⟨37, true, (5726/15625)⟩, ⟨367, true, (112893/1000000)⟩, ⟨27, true, (8511/50000)⟩, ⟨579, true, (32931/250000)⟩, ⟨167, true, (74627/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [81, 21], ⟨289, true, (177753/250000)⟩⟩, ⟨.polynomial 63, [6, 90, 83], ⟨25, true, (17811/50000)⟩⟩, ⟨.polynomial 64, [94, 18, 80], ⟨13, true, (339241/1000000)⟩⟩, ⟨.polynomial 65, [95, 90, 29], ⟨38, true, (315471/1000000)⟩⟩, ⟨.polynomial 66, [94, 13, 77], ⟨14, true, (357227/1000000)⟩⟩, ⟨.polynomial 68, [91, 86, 9], ⟨237, true, (298893/1000000)⟩⟩, ⟨.polynomial 69, [92, 21, 49], ⟨239, true, (194003/500000)⟩⟩, ⟨.polynomial 1, [91, 90, 17], ⟨245, true, (413779/1000000)⟩⟩]
def state34 : List Endpoint := [⟨245, true, (413779/1000000)⟩, ⟨239, true, (194003/500000)⟩, ⟨237, true, (298893/1000000)⟩, ⟨14, true, (357227/1000000)⟩, ⟨38, true, (315471/1000000)⟩, ⟨13, true, (339241/1000000)⟩, ⟨25, true, (17811/50000)⟩, ⟨289, true, (177753/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 2, [68, 16, 81], ⟨247, false, (101821/200000)⟩⟩, ⟨.polynomial 72, [92, 23, 45], ⟨258, true, (115001/250000)⟩⟩, ⟨.polynomial 100, [58, 24, 49], ⟨128, true, (268761/500000)⟩⟩, ⟨.polynomial 73, [92, 25, 33], ⟨278, true, (351917/1000000)⟩⟩, ⟨.polynomial 74, [24, 89, 81], ⟨389, true, (385661/1000000)⟩⟩, ⟨.polynomial 75, [86, 31, 83], ⟨148, true, (33259/100000)⟩⟩, ⟨.polynomial 76, [85, 20, 35], ⟨569, true, (167943/500000)⟩⟩, ⟨.polynomial 77, [85, 38, 84], ⟨189, true, (18851/62500)⟩⟩]
def state35 : List Endpoint := [⟨189, true, (18851/62500)⟩, ⟨569, true, (167943/500000)⟩, ⟨148, true, (33259/100000)⟩, ⟨389, true, (385661/1000000)⟩, ⟨278, true, (351917/1000000)⟩, ⟨128, true, (268761/500000)⟩, ⟨258, true, (115001/250000)⟩, ⟨247, false, (101821/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [50, 61, 110, 16, 76], ⟨29, true, (31149/250000)⟩⟩, ⟨.polynomial 5, [48, 64, 102, 18, 75], ⟨234, true, (6067/40000)⟩⟩, ⟨.polynomial 79, [19, 99, 102, 26, 9], ⟨126, true, (90771/500000)⟩⟩, ⟨.polynomial 80, [103, 61, 19, 100, 10], ⟨269, true, (165991/1000000)⟩⟩, ⟨.polynomial 81, [104, 19, 67, 0, 79], ⟨268, true, (105059/1000000)⟩⟩, ⟨.polynomial 7, [23, 101, 17, 67, 87], ⟨358, true, (7391/40000)⟩⟩, ⟨.polynomial 8, [19, 102, 18, 50, 88], ⟨138, true, (297737/1000000)⟩⟩, ⟨.polynomial 11, [5, 9, 24, 103, 79], ⟨248, true, (80131/500000)⟩⟩]
def state36 : List Endpoint := [⟨248, true, (80131/500000)⟩, ⟨138, true, (297737/1000000)⟩, ⟨358, true, (7391/40000)⟩, ⟨268, true, (105059/1000000)⟩, ⟨269, true, (165991/1000000)⟩, ⟨126, true, (90771/500000)⟩, ⟨234, true, (6067/40000)⟩, ⟨29, true, (31149/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨248, true, (80131/500000)⟩, ⟨138, true, (297737/1000000)⟩, ⟨358, true, (7391/40000)⟩, ⟨268, true, (105059/1000000)⟩, ⟨126, true, (90771/500000)⟩, ⟨29, true, (31149/250000)⟩, ⟨189, true, (18851/62500)⟩, ⟨569, true, (167943/500000)⟩, ⟨148, true, (33259/100000)⟩, ⟨389, true, (385661/1000000)⟩, ⟨278, true, (351917/1000000)⟩, ⟨128, true, (268761/500000)⟩, ⟨258, true, (115001/250000)⟩, ⟨247, false, (101821/200000)⟩, ⟨245, true, (413779/1000000)⟩, ⟨239, true, (194003/500000)⟩, ⟨237, true, (298893/1000000)⟩, ⟨14, true, (357227/1000000)⟩, ⟨38, true, (315471/1000000)⟩, ⟨13, true, (339241/1000000)⟩, ⟨25, true, (17811/50000)⟩, ⟨289, true, (177753/250000)⟩, ⟨249, true, (177753/250000)⟩, ⟨124, true, (46819/62500)⟩, ⟨35, true, (712743/1000000)⟩, ⟨37, true, (5726/15625)⟩, ⟨127, true, (244703/1000000)⟩, ⟨17, true, (171227/1000000)⟩, ⟨456, true, (227779/1000000)⟩, ⟨169, true, (145819/1000000)⟩, ⟨378, true, (199661/1000000)⟩, ⟨469, false, (309497/500000)⟩, ⟨16, true, (153241/1000000)⟩, ⟨137, false, (332651/1000000)⟩, ⟨127, false, (210523/500000)⟩, ⟨679, true, (55581/500000)⟩, ⟨678, true, (30869/200000)⟩, ⟨468, true, (14723/100000)⟩, ⟨146, true, (102231/250000)⟩, ⟨368, true, (129471/1000000)⟩, ⟨149, true, (36691/250000)⟩, ⟨247, true, (166381/500000)⟩, ⟨34, true, (408903/1000000)⟩, ⟨48, true, (118317/500000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 40, 43, 44, 45, 46, 48, 49, 50, 51, 53, 56, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 82, [14, 64, 41, 67, 51], ⟨457, true, (70211/500000)⟩⟩, ⟨.polynomial 12, [42, 41, 23, 65, 52], ⟨479, true, (67879/500000)⟩⟩, ⟨.polynomial 13, [26, 68, 84, 4, 57], ⟨345, true, (2467/15625)⟩⟩, ⟨.polynomial 19, [44, 64, 13, 67, 37], ⟨478, true, (15123/100000)⟩⟩, ⟨.polynomial 20, [9, 10, 83, 25, 58], ⟨129, true, (1861/15625)⟩⟩, ⟨.polynomial 26, [13, 30, 6, 86, 76, 32, 52], ⟨78, true, (13801/62500)⟩⟩, ⟨.polynomial 101, [43, 91, 84, 29, 49, 10, 55], ⟨46, true, (151433/1000000)⟩⟩, ⟨.polynomial 84, [30, 46, 15, 84, 7, 76, 56], ⟨346, true, (171219/1000000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (171219/1000000)⟩, ⟨46, true, (151433/1000000)⟩, ⟨78, true, (13801/62500)⟩, ⟨129, true, (1861/15625)⟩, ⟨478, true, (15123/100000)⟩, ⟨345, true, (2467/15625)⟩, ⟨479, true, (67879/500000)⟩, ⟨457, true, (70211/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [14, 85, 29, 77, 3, 47, 57], ⟨369, true, (26277/200000)⟩⟩, ⟨.polynomial 33, [20, 77, 15, 25, 4, 39, 57], ⟨137, true, (37423/200000)⟩⟩, ⟨.polynomial 37, [26, 50, 78, 33, 25, 74, 57], ⟨279, true, (199631/1000000)⟩⟩, ⟨.polynomial 38, [84, 19, 21, 78, 23, 75, 62], ⟨578, true, (187493/1000000)⟩⟩, ⟨.polynomial 85, [88, 10, 21, 53, 27, 8, 60], ⟨347, true, (45577/200000)⟩⟩, ⟨.polynomial 95, [84, 45, 56, 82, 31, 51, 70], ⟨168, true, (65941/250000)⟩⟩, ⟨.polynomial 86, [56, 75, 85, 41, 32, 78, 47], ⟨48, true, (50077/200000)⟩⟩, ⟨.polynomial 96, [90, 76, 87, 23, 56, 1, 64], ⟨467, true, (152671/1000000)⟩⟩]
def state38 : List Endpoint := [⟨467, true, (152671/1000000)⟩, ⟨48, true, (50077/200000)⟩, ⟨168, true, (65941/250000)⟩, ⟨347, true, (45577/200000)⟩, ⟨578, true, (187493/1000000)⟩, ⟨279, true, (199631/1000000)⟩, ⟨137, true, (37423/200000)⟩, ⟨369, true, (26277/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 97, [13, 94, 98, 55, 40, 53, 73], ⟨568, true, (268089/1000000)⟩⟩, ⟨.polynomial 87, [84, 52, 81, 24, 16, 46, 48], ⟨157, true, (2539/20000)⟩⟩, ⟨.polynomial 39, [102, 11, 93], ⟨24, true, (337433/1000000)⟩⟩, ⟨.polynomial 98, [103, 97, 22], ⟨28, true, (291059/1000000)⟩⟩, ⟨.polynomial 88, [103, 13, 12], ⟨34, true, (103913/250000)⟩⟩, ⟨.polynomial 44, [98, 25, 90], ⟨123, true, (183771/500000)⟩⟩, ⟨.polynomial 99, [73, 97, 26], ⟨146, false, (286133/500000)⟩⟩, ⟨.polynomial 47, [98, 95, 7], ⟨247, true, (338671/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (338671/1000000)⟩, ⟨146, false, (286133/500000)⟩, ⟨123, true, (183771/500000)⟩, ⟨34, true, (103913/250000)⟩, ⟨28, true, (291059/1000000)⟩, ⟨24, true, (337433/1000000)⟩, ⟨157, true, (2539/20000)⟩, ⟨568, true, (268089/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 89, [96, 27, 60], ⟨278, true, (88101/250000)⟩⟩, ⟨.polynomial 49, [14, 73, 85], ⟨278, false, (583411/1000000)⟩⟩, ⟨.polynomial 90, [13, 16, 90], ⟨134, true, (127/250)⟩⟩, ⟨.polynomial 52, [91, 23, 88], ⟨148, true, (33723/100000)⟩⟩, ⟨.polynomial 53, [12, 26, 63], ⟨469, true, (399591/1000000)⟩⟩, ⟨.polynomial 57, [35, 74], ⟨149, true, (146879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 105, 23, 114, 48, 106, 101], ⟨368, true, (129607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 34, 109, 115, 48, 54, 3], ⟨146, true, (16613/40000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (16613/40000)⟩, ⟨368, true, (129607/1000000)⟩, ⟨149, true, (146879/1000000)⟩, ⟨469, true, (399591/1000000)⟩, ⟨148, true, (33723/100000)⟩, ⟨134, true, (127/250)⟩, ⟨278, false, (583411/1000000)⟩, ⟨278, true, (88101/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [88, 101, 64, 115, 17, 103, 4], ⟨468, true, (37577/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 21, 27, 113, 112, 96, 39], ⟨179, true, (57821/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [87, 103, 38, 111, 9, 64, 95], ⟨678, true, (6389/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 104, 39, 112, 24, 103, 1], ⟨679, true, (55723/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 105, 40, 113, 57, 45, 42], ⟨689, true, (76689/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [89, 65, 111, 112, 18, 57], ⟨26, true, (23373/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [89, 102, 64, 14, 89], ⟨127, false, (415137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [90, 103, 65, 15, 17, 86], ⟨137, false, (163527/500000)⟩⟩]
def state41 : List Endpoint := [⟨137, false, (163527/500000)⟩, ⟨127, false, (415137/1000000)⟩, ⟨26, true, (23373/250000)⟩, ⟨689, true, (76689/200000)⟩, ⟨679, true, (55723/500000)⟩, ⟨678, true, (6389/40000)⟩, ⟨179, true, (57821/500000)⟩, ⟨468, true, (37577/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨137, false, (163527/500000)⟩, ⟨127, false, (415137/1000000)⟩, ⟨26, true, (23373/250000)⟩, ⟨689, true, (76689/200000)⟩, ⟨679, true, (55723/500000)⟩, ⟨678, true, (6389/40000)⟩, ⟨179, true, (57821/500000)⟩, ⟨468, true, (37577/250000)⟩, ⟨146, true, (16613/40000)⟩, ⟨368, true, (129607/1000000)⟩, ⟨149, true, (146879/1000000)⟩, ⟨469, true, (399591/1000000)⟩, ⟨148, true, (33723/100000)⟩, ⟨134, true, (127/250)⟩, ⟨278, false, (583411/1000000)⟩, ⟨247, true, (338671/1000000)⟩, ⟨146, false, (286133/500000)⟩, ⟨123, true, (183771/500000)⟩, ⟨34, true, (103913/250000)⟩, ⟨28, true, (291059/1000000)⟩, ⟨24, true, (337433/1000000)⟩, ⟨157, true, (2539/20000)⟩, ⟨568, true, (268089/1000000)⟩, ⟨467, true, (152671/1000000)⟩, ⟨48, true, (50077/200000)⟩, ⟨347, true, (45577/200000)⟩, ⟨578, true, (187493/1000000)⟩, ⟨279, true, (199631/1000000)⟩, ⟨369, true, (26277/200000)⟩, ⟨346, true, (171219/1000000)⟩, ⟨46, true, (151433/1000000)⟩, ⟨129, true, (1861/15625)⟩, ⟨345, true, (2467/15625)⟩, ⟨248, true, (80131/500000)⟩, ⟨126, true, (90771/500000)⟩, ⟨189, true, (18851/62500)⟩, ⟨569, true, (167943/500000)⟩, ⟨389, true, (385661/1000000)⟩, ⟨247, false, (101821/200000)⟩, ⟨245, true, (413779/1000000)⟩, ⟨14, true, (357227/1000000)⟩, ⟨38, true, (315471/1000000)⟩, ⟨13, true, (339241/1000000)⟩, ⟨289, true, (177753/250000)⟩, ⟨249, true, (177753/250000)⟩, ⟨124, true, (46819/62500)⟩, ⟨35, true, (712743/1000000)⟩, ⟨127, true, (244703/1000000)⟩, ⟨17, true, (171227/1000000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 35, 37, 40, 44, 46, 47, 49, 53, 54, 57, 58, 59, 61, 62, 63, 64, 66, 67, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [56, 69, 47, 15, 33, 12], ⟨478, true, (152471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [57, 70, 48, 16, 45, 11], ⟨479, true, (34207/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [40, 25, 79, 82, 91, 42, 50], ⟨16, true, (155557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [41, 26, 80, 83, 47, 30], ⟨269, true, (3327/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [42, 27, 81, 84, 58, 16, 70], ⟨168, false, (90161/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [60, 16, 1, 85, 38, 48], ⟨268, true, (13239/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [61, 17, 2, 86, 61], ⟨469, false, (154173/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [62, 5, 34, 22, 88, 83, 44], ⟨378, true, (10307/50000)⟩⟩]
def state42 : List Endpoint := [⟨378, true, (10307/50000)⟩, ⟨469, false, (154173/250000)⟩, ⟨268, true, (13239/125000)⟩, ⟨168, false, (90161/200000)⟩, ⟨269, true, (3327/20000)⟩, ⟨16, true, (155557/1000000)⟩, ⟨479, true, (34207/250000)⟩, ⟨478, true, (152471/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [22, 13, 2, 85, 39, 14, 43], ⟨169, true, (29247/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 12, 5, 3, 48, 80, 79], ⟨456, true, (46681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 8, 83, 35, 52, 50, 94], ⟨17, true, (17331/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 9, 84, 36, 85, 19, 2], ⟨167, true, (151039/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [28, 0, 35, 81, 82, 80, 48], ⟨579, true, (132471/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [63, 79, 12, 82, 33, 102, 32], ⟨27, true, (17141/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [64, 80, 13, 83, 43, 88, 23], ⟨367, true, (113347/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [8, 19, 13, 38, 60, 49, 46], ⟨127, true, (30851/125000)⟩⟩]
def state43 : List Endpoint := [⟨127, true, (30851/125000)⟩, ⟨367, true, (113347/1000000)⟩, ⟨27, true, (17141/100000)⟩, ⟨579, true, (132471/1000000)⟩, ⟨167, true, (151039/1000000)⟩, ⟨17, true, (17331/100000)⟩, ⟨456, true, (46681/200000)⟩, ⟨169, true, (29247/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [65, 82, 42, 37, 62, 58, 57], ⟨37, true, (184353/500000)⟩⟩, ⟨.polynomial 59, [2, 84], ⟨35, true, (713197/1000000)⟩⟩, ⟨.polynomial 60, [95, 6], ⟨124, true, (750889/1000000)⟩⟩, ⟨.polynomial 61, [96, 23], ⟨249, true, (11114/15625)⟩⟩, ⟨.polynomial 62, [97, 24], ⟨289, true, (11114/15625)⟩⟩, ⟨.polynomial 102, [23, 51, 101], ⟨24, true, (13517/40000)⟩⟩, ⟨.polynomial 63, [8, 107, 100], ⟨25, true, (35741/100000)⟩⟩, ⟨.polynomial 64, [111, 20, 97], ⟨13, true, (341557/1000000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (341557/1000000)⟩, ⟨25, true, (35741/100000)⟩, ⟨24, true, (13517/40000)⟩, ⟨289, true, (11114/15625)⟩, ⟨249, true, (11114/15625)⟩, ⟨124, true, (750889/1000000)⟩, ⟨35, true, (713197/1000000)⟩, ⟨37, true, (184353/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨13, true, (341557/1000000)⟩, ⟨25, true, (35741/100000)⟩, ⟨24, true, (13517/40000)⟩, ⟨289, true, (11114/15625)⟩, ⟨249, true, (11114/15625)⟩, ⟨124, true, (750889/1000000)⟩, ⟨35, true, (713197/1000000)⟩, ⟨37, true, (184353/500000)⟩, ⟨127, true, (30851/125000)⟩, ⟨367, true, (113347/1000000)⟩, ⟨579, true, (132471/1000000)⟩, ⟨17, true, (17331/100000)⟩, ⟨456, true, (46681/200000)⟩, ⟨378, true, (10307/50000)⟩, ⟨268, true, (13239/125000)⟩, ⟨168, false, (90161/200000)⟩, ⟨269, true, (3327/20000)⟩, ⟨16, true, (155557/1000000)⟩, ⟨478, true, (152471/1000000)⟩, ⟨137, false, (163527/500000)⟩, ⟨127, false, (415137/1000000)⟩, ⟨679, true, (55723/500000)⟩, ⟨678, true, (6389/40000)⟩, ⟨179, true, (57821/500000)⟩, ⟨468, true, (37577/250000)⟩, ⟨146, true, (16613/40000)⟩, ⟨368, true, (129607/1000000)⟩, ⟨149, true, (146879/1000000)⟩, ⟨134, true, (127/250)⟩, ⟨247, true, (338671/1000000)⟩, ⟨123, true, (183771/500000)⟩, ⟨34, true, (103913/250000)⟩, ⟨568, true, (268089/1000000)⟩, ⟨48, true, (50077/200000)⟩, ⟨279, true, (199631/1000000)⟩, ⟨369, true, (26277/200000)⟩, ⟨129, true, (1861/15625)⟩, ⟨345, true, (2467/15625)⟩, ⟨248, true, (80131/500000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 18, 19, 20, 21, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 37, 39, 41, 42, 46, 48, 51, 52, 55, 56, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 65, [78, 73, 26], ⟨38, true, (315607/1000000)⟩⟩, ⟨.polynomial 66, [77, 12, 60], ⟨14, true, (35931/100000)⟩⟩, ⟨.polynomial 68, [74, 69, 11], ⟨237, true, (299347/1000000)⟩⟩, ⟨.polynomial 69, [75, 19, 38], ⟨239, true, (78147/200000)⟩⟩, ⟨.polynomial 1, [74, 73, 16], ⟨245, true, (83881/200000)⟩⟩, ⟨.polynomial 2, [51, 13, 64], ⟨247, false, (507/1000)⟩⟩, ⟨.polynomial 72, [75, 20, 38], ⟨258, true, (467001/1000000)⟩⟩, ⟨.polynomial 73, [74, 21, 29], ⟨278, true, (358637/1000000)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (358637/1000000)⟩, ⟨258, true, (467001/1000000)⟩, ⟨247, false, (507/1000)⟩, ⟨245, true, (83881/200000)⟩, ⟨239, true, (78147/200000)⟩, ⟨237, true, (299347/1000000)⟩, ⟨14, true, (35931/100000)⟩, ⟨38, true, (315607/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 74, [21, 71, 63], ⟨389, true, (19607/50000)⟩⟩, ⟨.polynomial 75, [68, 27, 65], ⟨148, true, (338471/1000000)⟩⟩, ⟨.polynomial 76, [67, 20, 31], ⟨569, true, (336917/1000000)⟩⟩, ⟨.polynomial 77, [67, 34, 66], ⟨189, true, (150821/500000)⟩⟩, ⟨.polynomial 103, [14, 81, 13, 82, 59], ⟨26, true, (93719/1000000)⟩⟩, ⟨.polynomial 78, [15, 49, 92, 17, 59], ⟨29, true, (62823/500000)⟩⟩, ⟨.polynomial 5, [44, 52, 85, 19, 58], ⟨234, true, (154331/1000000)⟩⟩, ⟨.polynomial 79, [20, 82, 85, 23, 9], ⟨126, true, (183009/1000000)⟩⟩]
def state46 : List Endpoint := [⟨126, true, (183009/1000000)⟩, ⟨234, true, (154331/1000000)⟩, ⟨29, true, (62823/500000)⟩, ⟨26, true, (93719/1000000)⟩, ⟨189, true, (150821/500000)⟩, ⟨569, true, (336917/1000000)⟩, ⟨148, true, (338471/1000000)⟩, ⟨389, true, (19607/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 80, [86, 50, 20, 83, 10], ⟨269, true, (167093/1000000)⟩⟩, ⟨.polynomial 81, [87, 20, 55, 0, 62], ⟨268, true, (53039/500000)⟩⟩, ⟨.polynomial 7, [24, 84, 17, 55, 70], ⟨358, true, (11587/62500)⟩⟩, ⟨.polynomial 8, [19, 85, 18, 47, 71], ⟨138, true, (76647/250000)⟩⟩, ⟨.polynomial 11, [5, 10, 25, 86, 62], ⟨248, true, (162873/1000000)⟩⟩, ⟨.polynomial 13, [27, 82, 98, 2, 71], ⟨345, true, (79103/500000)⟩⟩, ⟨.polynomial 19, [51, 78, 14, 81, 42], ⟨478, true, (39053/250000)⟩⟩, ⟨.polynomial 104, [52, 46, 57, 82, 43], ⟨479, true, (139063/1000000)⟩⟩]
def state47 : List Endpoint := [⟨479, true, (139063/1000000)⟩, ⟨478, true, (39053/250000)⟩, ⟨345, true, (79103/500000)⟩, ⟨248, true, (162873/1000000)⟩, ⟨138, true, (76647/250000)⟩, ⟨358, true, (11587/62500)⟩, ⟨268, true, (53039/500000)⟩, ⟨269, true, (167093/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 20, [10, 12, 98, 27, 73], ⟨129, true, (59751/500000)⟩⟩, ⟨.polynomial 26, [15, 32, 5, 101, 91, 36, 67], ⟨78, true, (226061/1000000)⟩⟩, ⟨.polynomial 101, [50, 105, 99, 31, 59, 10, 70], ⟨46, true, (9713/62500)⟩⟩, ⟨.polynomial 84, [32, 53, 17, 99, 6, 91, 71], ⟨346, true, (34513/200000)⟩⟩, ⟨.polynomial 32, [16, 100, 31, 92, 3, 54, 72], ⟨369, true, (263/2000)⟩⟩, ⟨.polynomial 37, [26, 56, 92, 34, 25, 88, 71], ⟨279, true, (100163/500000)⟩⟩, ⟨.polynomial 38, [98, 20, 22, 92, 23, 89, 76], ⟨578, true, (7633/40000)⟩⟩, ⟨.polynomial 85, [102, 7, 22, 60, 27, 8, 74], ⟨347, true, (47207/200000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (47207/200000)⟩, ⟨578, true, (7633/40000)⟩, ⟨279, true, (100163/500000)⟩, ⟨369, true, (263/2000)⟩, ⟨346, true, (34513/200000)⟩, ⟨46, true, (9713/62500)⟩, ⟨78, true, (226061/1000000)⟩, ⟨129, true, (59751/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 95, [98, 49, 65, 96, 31, 57, 84], ⟨168, true, (134731/500000)⟩⟩, ⟨.polynomial 105, [99, 17, 12, 97, 104, 58, 48], ⟨234, true, (31407/200000)⟩⟩, ⟨.polynomial 86, [65, 90, 100, 45, 33, 93, 53], ⟨48, true, (12861/50000)⟩⟩, ⟨.polynomial 96, [105, 91, 102, 25, 64, 2, 79], ⟨467, true, (39377/250000)⟩⟩, ⟨.polynomial 39, [23, 9, 106], ⟨24, true, (342127/1000000)⟩⟩, ⟨.polynomial 98, [24, 110, 19], ⟨28, true, (292797/1000000)⟩⟩, ⟨.polynomial 88, [116, 11, 10], ⟨34, true, (420973/1000000)⟩⟩, ⟨.polynomial 44, [111, 23, 103], ⟨123, true, (369009/1000000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (369009/1000000)⟩, ⟨34, true, (420973/1000000)⟩, ⟨28, true, (292797/1000000)⟩, ⟨24, true, (342127/1000000)⟩, ⟨467, true, (39377/250000)⟩, ⟨48, true, (12861/50000)⟩, ⟨234, true, (31407/200000)⟩, ⟨168, true, (134731/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨123, true, (369009/1000000)⟩, ⟨34, true, (420973/1000000)⟩, ⟨28, true, (292797/1000000)⟩, ⟨24, true, (342127/1000000)⟩, ⟨467, true, (39377/250000)⟩, ⟨48, true, (12861/50000)⟩, ⟨234, true, (31407/200000)⟩, ⟨347, true, (47207/200000)⟩, ⟨578, true, (7633/40000)⟩, ⟨279, true, (100163/500000)⟩, ⟨369, true, (263/2000)⟩, ⟨346, true, (34513/200000)⟩, ⟨46, true, (9713/62500)⟩, ⟨78, true, (226061/1000000)⟩, ⟨129, true, (59751/500000)⟩, ⟨479, true, (139063/1000000)⟩, ⟨478, true, (39053/250000)⟩, ⟨345, true, (79103/500000)⟩, ⟨248, true, (162873/1000000)⟩, ⟨268, true, (53039/500000)⟩, ⟨126, true, (183009/1000000)⟩, ⟨26, true, (93719/1000000)⟩, ⟨189, true, (150821/500000)⟩, ⟨569, true, (336917/1000000)⟩, ⟨389, true, (19607/50000)⟩, ⟨247, false, (507/1000)⟩, ⟨245, true, (83881/200000)⟩, ⟨14, true, (35931/100000)⟩, ⟨38, true, (315607/1000000)⟩, ⟨13, true, (341557/1000000)⟩, ⟨25, true, (35741/100000)⟩, ⟨289, true, (11114/15625)⟩, ⟨249, true, (11114/15625)⟩, ⟨124, true, (750889/1000000)⟩, ⟨127, true, (30851/125000)⟩, ⟨17, true, (17331/100000)⟩, ⟨456, true, (46681/200000)⟩, ⟨378, true, (10307/50000)⟩, ⟨16, true, (155557/1000000)⟩, ⟨679, true, (55723/500000)⟩, ⟨678, true, (6389/40000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 27, 28, 29, 31, 34, 35, 38, 39, 40, 41, 43, 44, 45, 48, 51, 52, 53, 57, 61, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 99, [48, 72, 20], ⟨146, false, (570799/1000000)⟩⟩, ⟨.polynomial 47, [73, 70, 5], ⟨247, true, (85877/250000)⟩⟩, ⟨.polynomial 89, [71, 21, 42], ⟨278, true, (358803/1000000)⟩⟩, ⟨.polynomial 49, [12, 48, 60], ⟨278, false, (145679/250000)⟩⟩, ⟨.polynomial 52, [65, 20, 62], ⟨148, true, (85553/250000)⟩⟩, ⟨.polynomial 53, [9, 20, 44], ⟨469, true, (408017/1000000)⟩⟩, ⟨.polynomial 57, [28, 48], ⟨149, true, (36723/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 79, 19, 28, 35, 80, 75], ⟨368, true, (12963/100000)⟩⟩]
def state50 : List Endpoint := [⟨368, true, (12963/100000)⟩, ⟨149, true, (36723/250000)⟩, ⟨469, true, (408017/1000000)⟩, ⟨148, true, (85553/250000)⟩, ⟨278, false, (145679/250000)⟩, ⟨278, true, (358803/1000000)⟩, ⟨247, true, (85877/250000)⟩, ⟨146, false, (570799/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 27, 83, 29, 35, 41, 3], ⟨146, true, (419177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [62, 75, 47, 89, 14, 77, 4], ⟨468, true, (75997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 18, 23, 87, 86, 70, 32], ⟨179, true, (23129/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 77, 31, 85, 8, 48, 69], ⟨678, true, (81349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 78, 32, 86, 21, 77, 1], ⟨679, true, (55773/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 79, 33, 87, 44, 37, 35], ⟨689, true, (385509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [63, 50, 85, 86, 17, 44], ⟨26, true, (18857/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [63, 76, 49, 13, 63], ⟨127, false, (4103/10000)⟩⟩]
def state51 : List Endpoint := [⟨127, false, (4103/10000)⟩, ⟨26, true, (18857/200000)⟩, ⟨689, true, (385509/1000000)⟩, ⟨679, true, (55773/500000)⟩, ⟨678, true, (81349/500000)⟩, ⟨179, true, (23129/200000)⟩, ⟨468, true, (75997/500000)⟩, ⟨146, true, (419177/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [64, 77, 50, 14, 16, 60], ⟨137, false, (80653/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [65, 78, 51, 15, 35, 12], ⟨478, true, (31341/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [43, 22, 87, 90, 99, 45, 53], ⟨16, true, (156581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [44, 23, 88, 91, 51, 28], ⟨269, true, (8361/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [45, 24, 89, 92, 66, 15, 78], ⟨168, false, (448299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [68, 15, 1, 93, 39, 52], ⟨268, true, (533/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 37, 31, 20, 95, 90, 46], ⟨378, true, (26287/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [19, 11, 1, 92, 37, 12, 45], ⟨169, true, (73203/500000)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (73203/500000)⟩, ⟨378, true, (26287/125000)⟩, ⟨268, true, (533/5000)⟩, ⟨168, false, (448299/1000000)⟩, ⟨269, true, (8361/50000)⟩, ⟨16, true, (156581/1000000)⟩, ⟨478, true, (31341/200000)⟩, ⟨137, false, (80653/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 10, 4, 2, 50, 87, 86], ⟨456, true, (236637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 40, 90, 32, 54, 52, 101], ⟨17, true, (8739/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 41, 91, 33, 26, 59, 40], ⟨127, true, (124131/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 42, 92, 34, 93, 18, 3], ⟨167, true, (76093/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 0, 32, 89, 90, 88, 51], ⟨579, true, (132741/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [71, 87, 11, 90, 32, 110, 31], ⟨27, true, (3451/20000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [72, 88, 12, 91, 41, 96, 22], ⟨367, true, (11359/100000)⟩⟩, ⟨.polynomial 59, [0, 90], ⟨35, true, (4459/6250)⟩⟩]
def state53 : List Endpoint := [⟨35, true, (4459/6250)⟩, ⟨367, true, (11359/100000)⟩, ⟨27, true, (3451/20000)⟩, ⟨579, true, (132741/1000000)⟩, ⟨167, true, (76093/500000)⟩, ⟨127, true, (124131/500000)⟩, ⟨17, true, (8739/50000)⟩, ⟨456, true, (236637/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨35, true, (4459/6250)⟩, ⟨367, true, (11359/100000)⟩, ⟨27, true, (3451/20000)⟩, ⟨579, true, (132741/1000000)⟩, ⟨167, true, (76093/500000)⟩, ⟨127, true, (124131/500000)⟩, ⟨17, true, (8739/50000)⟩, ⟨456, true, (236637/1000000)⟩, ⟨378, true, (26287/125000)⟩, ⟨268, true, (533/5000)⟩, ⟨168, false, (448299/1000000)⟩, ⟨269, true, (8361/50000)⟩, ⟨16, true, (156581/1000000)⟩, ⟨478, true, (31341/200000)⟩, ⟨137, false, (80653/250000)⟩, ⟨127, false, (4103/10000)⟩, ⟨26, true, (18857/200000)⟩, ⟨679, true, (55773/500000)⟩, ⟨678, true, (81349/500000)⟩, ⟨179, true, (23129/200000)⟩, ⟨468, true, (75997/500000)⟩, ⟨146, true, (419177/1000000)⟩, ⟨368, true, (12963/100000)⟩, ⟨149, true, (36723/250000)⟩, ⟨247, true, (85877/250000)⟩, ⟨34, true, (420973/1000000)⟩, ⟨48, true, (12861/50000)⟩, ⟨234, true, (31407/200000)⟩, ⟨279, true, (100163/500000)⟩, ⟨369, true, (263/2000)⟩, ⟨46, true, (9713/62500)⟩, ⟨129, true, (59751/500000)⟩, ⟨345, true, (79103/500000)⟩, ⟨248, true, (162873/1000000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 30, 33, 37, 38, 41, 42, 44, 46, 49, 50, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 60, [61, 4], ⟨124, true, (188009/250000)⟩⟩, ⟨.polynomial 61, [62, 18], ⟨249, true, (177849/250000)⟩⟩, ⟨.polynomial 62, [63, 19], ⟨289, true, (177849/250000)⟩⟩, ⟨.polynomial 102, [19, 33, 67], ⟨24, true, (342693/1000000)⟩⟩, ⟨.polynomial 64, [75, 16, 62], ⟨13, true, (342581/1000000)⟩⟩, ⟨.polynomial 65, [76, 72, 27], ⟨38, true, (31563/100000)⟩⟩, ⟨.polynomial 66, [75, 12, 59], ⟨14, true, (18039/50000)⟩⟩, ⟨.polynomial 68, [73, 68, 8], ⟨237, true, (29959/100000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (29959/100000)⟩, ⟨14, true, (18039/50000)⟩, ⟨38, true, (31563/100000)⟩, ⟨13, true, (342581/1000000)⟩, ⟨24, true, (342693/1000000)⟩, ⟨289, true, (177849/250000)⟩, ⟨249, true, (177849/250000)⟩, ⟨124, true, (188009/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 69, [74, 19, 37], ⟨239, true, (9793/25000)⟩⟩, ⟨.polynomial 1, [73, 72, 16], ⟨245, true, (422637/1000000)⟩⟩, ⟨.polynomial 2, [51, 15, 63], ⟨247, false, (252773/500000)⟩⟩, ⟨.polynomial 73, [72, 20, 29], ⟨278, true, (181149/500000)⟩⟩, ⟨.polynomial 74, [20, 69, 61], ⟨389, true, (49537/125000)⟩⟩, ⟨.polynomial 75, [66, 26, 63], ⟨148, true, (68541/200000)⟩⟩, ⟨.polynomial 76, [65, 17, 31], ⟨569, true, (337287/1000000)⟩⟩, ⟨.polynomial 77, [65, 34, 64], ⟨189, true, (60329/200000)⟩⟩]
def state55 : List Endpoint := [⟨189, true, (60329/200000)⟩, ⟨569, true, (337287/1000000)⟩, ⟨148, true, (68541/200000)⟩, ⟨389, true, (49537/125000)⟩, ⟨278, true, (181149/500000)⟩, ⟨247, false, (252773/500000)⟩, ⟨245, true, (422637/1000000)⟩, ⟨239, true, (9793/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 78, [12, 47, 88, 14, 57], ⟨29, true, (126489/1000000)⟩⟩, ⟨.polynomial 106, [13, 78, 19, 81, 6], ⟨26, true, (94783/1000000)⟩⟩, ⟨.polynomial 79, [17, 79, 82, 23, 7], ⟨126, true, (92007/500000)⟩⟩, ⟨.polynomial 80, [83, 47, 17, 80, 8], ⟨269, true, (167719/1000000)⟩⟩, ⟨.polynomial 81, [84, 17, 53, 0, 60], ⟨268, true, (106703/1000000)⟩⟩, ⟨.polynomial 7, [21, 81, 15, 53, 67], ⟨358, true, (92797/500000)⟩⟩, ⟨.polynomial 11, [49, 8, 21, 82, 59], ⟨248, true, (41281/250000)⟩⟩, ⟨.polynomial 13, [23, 78, 93, 1, 67], ⟨345, true, (158321/1000000)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (158321/1000000)⟩, ⟨248, true, (41281/250000)⟩, ⟨358, true, (92797/500000)⟩, ⟨268, true, (106703/1000000)⟩, ⟨269, true, (167719/1000000)⟩, ⟨126, true, (92007/500000)⟩, ⟨26, true, (94783/1000000)⟩, ⟨29, true, (126489/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 19, [48, 74, 12, 77, 39], ⟨478, true, (7999/50000)⟩⟩, ⟨.polynomial 104, [49, 44, 53, 78, 40], ⟨479, true, (5689/40000)⟩⟩, ⟨.polynomial 20, [9, 10, 94, 23, 69], ⟨129, true, (23961/200000)⟩⟩, ⟨.polynomial 101, [47, 99, 94, 26, 53, 8, 66], ⟨46, true, (157533/1000000)⟩⟩, ⟨.polynomial 84, [27, 50, 14, 94, 5, 86, 67], ⟨346, true, (173487/1000000)⟩⟩, ⟨.polynomial 32, [13, 95, 26, 87, 2, 51, 68], ⟨369, true, (65781/500000)⟩⟩, ⟨.polynomial 37, [22, 53, 87, 29, 21, 83, 67], ⟨279, true, (200643/1000000)⟩⟩, ⟨.polynomial 85, [96, 5, 18, 55, 22, 6, 69], ⟨347, true, (121013/500000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (121013/500000)⟩, ⟨279, true, (200643/1000000)⟩, ⟨369, true, (65781/500000)⟩, ⟨346, true, (173487/1000000)⟩, ⟨46, true, (157533/1000000)⟩, ⟨129, true, (23961/200000)⟩, ⟨479, true, (5689/40000)⟩, ⟨478, true, (7999/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 95, [92, 44, 58, 90, 26, 53, 78], ⟨168, true, (54517/200000)⟩⟩, ⟨.polynomial 105, [93, 14, 10, 91, 98, 54, 43], ⟨234, true, (159387/1000000)⟩⟩, ⟨.polynomial 86, [59, 84, 94, 40, 28, 87, 48], ⟨48, true, (131363/500000)⟩⟩, ⟨.polynomial 96, [99, 85, 96, 21, 59, 2, 74], ⟨467, true, (160829/1000000)⟩⟩, ⟨.polynomial 39, [18, 8, 100], ⟨24, true, (86329/250000)⟩⟩, ⟨.polynomial 98, [19, 104, 16], ⟨28, true, (147243/500000)⟩⟩, ⟨.polynomial 88, [109, 10, 9], ⟨34, true, (21201/50000)⟩⟩, ⟨.polynomial 44, [105, 20, 97], ⟨123, true, (185007/500000)⟩⟩]
def state58 : List Endpoint := [⟨123, true, (185007/500000)⟩, ⟨34, true, (21201/50000)⟩, ⟨28, true, (147243/500000)⟩, ⟨24, true, (86329/250000)⟩, ⟨467, true, (160829/1000000)⟩, ⟨48, true, (131363/500000)⟩, ⟨234, true, (159387/1000000)⟩, ⟨168, true, (54517/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨123, true, (185007/500000)⟩, ⟨34, true, (21201/50000)⟩, ⟨28, true, (147243/500000)⟩, ⟨24, true, (86329/250000)⟩, ⟨467, true, (160829/1000000)⟩, ⟨48, true, (131363/500000)⟩, ⟨234, true, (159387/1000000)⟩, ⟨347, true, (121013/500000)⟩, ⟨279, true, (200643/1000000)⟩, ⟨369, true, (65781/500000)⟩, ⟨346, true, (173487/1000000)⟩, ⟨46, true, (157533/1000000)⟩, ⟨129, true, (23961/200000)⟩, ⟨479, true, (5689/40000)⟩, ⟨478, true, (7999/50000)⟩, ⟨345, true, (158321/1000000)⟩, ⟨248, true, (41281/250000)⟩, ⟨268, true, (106703/1000000)⟩, ⟨126, true, (92007/500000)⟩, ⟨26, true, (94783/1000000)⟩, ⟨189, true, (60329/200000)⟩, ⟨569, true, (337287/1000000)⟩, ⟨389, true, (49537/125000)⟩, ⟨247, false, (252773/500000)⟩, ⟨245, true, (422637/1000000)⟩, ⟨14, true, (18039/50000)⟩, ⟨38, true, (31563/100000)⟩, ⟨13, true, (342581/1000000)⟩, ⟨289, true, (177849/250000)⟩, ⟨249, true, (177849/250000)⟩, ⟨124, true, (188009/250000)⟩, ⟨27, true, (3451/20000)⟩, ⟨127, true, (124131/500000)⟩, ⟨17, true, (8739/50000)⟩, ⟨378, true, (26287/125000)⟩, ⟨16, true, (156581/1000000)⟩, ⟨679, true, (55773/500000)⟩, ⟨678, true, (81349/500000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 27, 29, 30, 33, 34, 35, 37, 38, 39, 42, 45, 46, 48, 52, 57, 58, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 99, [46, 69, 18], ⟨146, false, (284897/500000)⟩⟩, ⟨.polynomial 47, [70, 67, 5], ⟨247, true, (346829/1000000)⟩⟩, ⟨.polynomial 89, [68, 19, 39], ⟨278, true, (362401/1000000)⟩⟩, ⟨.polynomial 49, [11, 46, 57], ⟨278, false, (582399/1000000)⟩⟩, ⟨.polynomial 52, [62, 18, 59], ⟨148, true, (17299/50000)⟩⟩, ⟨.polynomial 53, [9, 18, 41], ⟨469, true, (2073/5000)⟩⟩, ⟨.polynomial 57, [26, 46], ⟨149, true, (73447/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 76, 18, 26, 33, 77, 72], ⟨368, true, (129633/1000000)⟩⟩]
def state59 : List Endpoint := [⟨368, true, (129633/1000000)⟩, ⟨149, true, (73447/500000)⟩, ⟨469, true, (2073/5000)⟩, ⟨148, true, (17299/50000)⟩, ⟨278, false, (582399/1000000)⟩, ⟨278, true, (362401/1000000)⟩, ⟨247, true, (346829/1000000)⟩, ⟨146, false, (284897/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 25, 80, 27, 33, 38, 3], ⟨146, true, (422021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 72, 44, 85, 14, 74, 4], ⟨468, true, (153317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 73, 28, 81, 7, 44, 65], ⟨678, true, (164559/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 74, 29, 82, 19, 73, 49], ⟨679, true, (111591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 75, 30, 83, 40, 34, 32], ⟨689, true, (193419/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [59, 71, 45, 11, 59], ⟨127, false, (406979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [60, 72, 46, 12, 14, 56], ⟨137, false, (159781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [38, 19, 81, 84, 18, 46], ⟨26, true, (47633/500000)⟩⟩]
def state60 : List Endpoint := [⟨26, true, (47633/500000)⟩, ⟨137, false, (159781/500000)⟩, ⟨127, false, (406979/1000000)⟩, ⟨689, true, (193419/500000)⟩, ⟨679, true, (111591/1000000)⟩, ⟨678, true, (164559/1000000)⟩, ⟨468, true, (153317/1000000)⟩, ⟨146, true, (422021/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [39, 20, 82, 85, 93, 41, 49], ⟨16, true, (19663/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [40, 21, 83, 86, 46, 25], ⟨269, true, (83889/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [41, 22, 84, 87, 62, 13, 73], ⟨168, false, (13953/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [64, 13, 1, 88, 35, 47], ⟨268, true, (21429/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 33, 28, 18, 90, 85, 42], ⟨378, true, (53269/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [17, 10, 1, 87, 33, 59, 41], ⟨169, true, (146521/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [65, 9, 4, 2, 46, 82, 81], ⟨456, true, (238559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 36, 85, 30, 50, 48, 96], ⟨17, true, (44063/250000)⟩⟩]
def state61 : List Endpoint := [⟨17, true, (44063/250000)⟩, ⟨456, true, (238559/1000000)⟩, ⟨169, true, (146521/1000000)⟩, ⟨378, true, (53269/250000)⟩, ⟨268, true, (21429/200000)⟩, ⟨168, false, (13953/31250)⟩, ⟨269, true, (83889/500000)⟩, ⟨16, true, (19663/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [65, 37, 86, 31, 24, 54, 36], ⟨127, true, (124949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 38, 87, 32, 88, 16, 3], ⟨167, true, (15303/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 0, 30, 84, 85, 83, 47], ⟨579, true, (132871/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [67, 82, 41, 85, 30, 104, 29], ⟨27, true, (86707/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [68, 83, 42, 86, 38, 91, 20], ⟨367, true, (113753/1000000)⟩⟩, ⟨.polynomial 59, [0, 85], ⟨35, true, (713603/1000000)⟩⟩, ⟨.polynomial 60, [96, 4], ⟨124, true, (9411/12500)⟩⟩, ⟨.polynomial 61, [97, 19], ⟨249, true, (711441/1000000)⟩⟩]
def state62 : List Endpoint := [⟨249, true, (711441/1000000)⟩, ⟨124, true, (9411/12500)⟩, ⟨35, true, (713603/1000000)⟩, ⟨367, true, (113753/1000000)⟩, ⟨27, true, (86707/500000)⟩, ⟨579, true, (132871/1000000)⟩, ⟨167, true, (15303/100000)⟩, ⟨127, true, (124949/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨249, true, (711441/1000000)⟩, ⟨124, true, (9411/12500)⟩, ⟨35, true, (713603/1000000)⟩, ⟨367, true, (113753/1000000)⟩, ⟨27, true, (86707/500000)⟩, ⟨579, true, (132871/1000000)⟩, ⟨127, true, (124949/500000)⟩, ⟨17, true, (44063/250000)⟩, ⟨456, true, (238559/1000000)⟩, ⟨378, true, (53269/250000)⟩, ⟨268, true, (21429/200000)⟩, ⟨168, false, (13953/31250)⟩, ⟨269, true, (83889/500000)⟩, ⟨16, true, (19663/125000)⟩, ⟨26, true, (47633/500000)⟩, ⟨137, false, (159781/500000)⟩, ⟨127, false, (406979/1000000)⟩, ⟨689, true, (193419/500000)⟩, ⟨679, true, (111591/1000000)⟩, ⟨678, true, (164559/1000000)⟩, ⟨468, true, (153317/1000000)⟩, ⟨146, true, (422021/1000000)⟩, ⟨368, true, (129633/1000000)⟩, ⟨149, true, (73447/500000)⟩, ⟨148, true, (17299/50000)⟩, ⟨247, true, (346829/1000000)⟩, ⟨34, true, (21201/50000)⟩, ⟨48, true, (131363/500000)⟩, ⟨234, true, (159387/1000000)⟩, ⟨279, true, (200643/1000000)⟩, ⟨369, true, (65781/500000)⟩, ⟨46, true, (157533/1000000)⟩, ⟨129, true, (23961/200000)⟩, ⟨345, true, (158321/1000000)⟩, ⟨248, true, (41281/250000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 33, 37, 38, 40, 41, 43, 44, 47, 48, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 62, [63, 18], ⟨289, true, (711441/1000000)⟩⟩, ⟨.polynomial 102, [15, 32, 67], ⟨24, true, (345799/1000000)⟩⟩, ⟨.polynomial 64, [75, 15, 62], ⟨13, true, (42913/125000)⟩⟩, ⟨.polynomial 65, [76, 72, 25], ⟨38, true, (315633/1000000)⟩⟩, ⟨.polynomial 66, [75, 11, 59], ⟨14, true, (90563/250000)⟩⟩, ⟨.polynomial 68, [73, 68, 8], ⟨237, true, (299753/1000000)⟩⟩, ⟨.polynomial 69, [74, 18, 36], ⟨239, true, (19617/50000)⟩⟩, ⟨.polynomial 1, [73, 72, 15], ⟨245, true, (424559/1000000)⟩⟩]
def state63 : List Endpoint := [⟨245, true, (424559/1000000)⟩, ⟨239, true, (19617/50000)⟩, ⟨237, true, (299753/1000000)⟩, ⟨14, true, (90563/250000)⟩, ⟨38, true, (315633/1000000)⟩, ⟨13, true, (42913/125000)⟩, ⟨24, true, (345799/1000000)⟩, ⟨289, true, (711441/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 2, [52, 14, 63], ⟨247, false, (50391/100000)⟩⟩, ⟨.polynomial 73, [72, 19, 28], ⟨278, true, (11397/31250)⟩⟩, ⟨.polynomial 74, [19, 69, 61], ⟨389, true, (99769/250000)⟩⟩, ⟨.polynomial 76, [64, 16, 29], ⟨569, true, (168731/500000)⟩⟩, ⟨.polynomial 78, [10, 44, 86, 12, 56], ⟨29, true, (7941/62500)⟩⟩, ⟨.polynomial 106, [11, 76, 17, 79, 4], ⟨26, true, (5989/62500)⟩⟩, ⟨.polynomial 79, [15, 77, 80, 20, 5], ⟨126, true, (185069/1000000)⟩⟩, ⟨.polynomial 80, [81, 44, 15, 78, 6], ⟨269, true, (168331/1000000)⟩⟩]
def state64 : List Endpoint := [⟨269, true, (168331/1000000)⟩, ⟨126, true, (185069/1000000)⟩, ⟨26, true, (5989/62500)⟩, ⟨29, true, (7941/62500)⟩, ⟨569, true, (168731/500000)⟩, ⟨389, true, (99769/250000)⟩, ⟨278, true, (11397/31250)⟩, ⟨247, false, (50391/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [82, 15, 50, 0, 59], ⟨268, true, (53627/500000)⟩⟩, ⟨.polynomial 7, [19, 79, 13, 50, 65], ⟨358, true, (185677/1000000)⟩⟩, ⟨.polynomial 11, [46, 42, 19, 80, 58], ⟨248, true, (167001/1000000)⟩⟩, ⟨.polynomial 13, [21, 76, 91, 1, 66], ⟨345, true, (1267/8000)⟩⟩, ⟨.polynomial 19, [45, 72, 10, 75, 36], ⟨478, true, (81297/500000)⟩⟩, ⟨.polynomial 104, [46, 57, 50, 76, 37], ⟨479, true, (72201/500000)⟩⟩, ⟨.polynomial 20, [9, 57, 92, 21, 68], ⟨129, true, (60003/500000)⟩⟩, ⟨.polynomial 101, [43, 97, 92, 24, 50, 8, 65], ⟨46, true, (79661/500000)⟩⟩]
def state65 : List Endpoint := [⟨46, true, (79661/500000)⟩, ⟨129, true, (60003/500000)⟩, ⟨479, true, (72201/500000)⟩, ⟨478, true, (81297/500000)⟩, ⟨345, true, (1267/8000)⟩, ⟨248, true, (167001/1000000)⟩, ⟨358, true, (185677/1000000)⟩, ⟨268, true, (53627/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 84, [25, 46, 48, 92, 5, 84, 66], ⟨346, true, (34839/200000)⟩⟩, ⟨.polynomial 32, [60, 93, 24, 85, 2, 47, 67], ⟨369, true, (131599/1000000)⟩⟩, ⟨.polynomial 37, [20, 49, 85, 27, 19, 81, 66], ⟨279, true, (100429/500000)⟩⟩, ⟨.polynomial 85, [94, 5, 16, 52, 20, 6, 68], ⟨347, true, (3846/15625)⟩⟩, ⟨.polynomial 95, [90, 41, 55, 88, 24, 49, 76], ⟨168, true, (4296/15625)⟩⟩, ⟨.polynomial 105, [91, 14, 10, 89, 96, 50, 40], ⟨234, true, (80617/500000)⟩⟩, ⟨.polynomial 86, [56, 82, 92, 37, 26, 85, 45], ⟨48, true, (266549/1000000)⟩⟩, ⟨.polynomial 96, [97, 83, 94, 55, 56, 2, 73], ⟨467, true, (8163/50000)⟩⟩]
def state66 : List Endpoint := [⟨467, true, (8163/50000)⟩, ⟨48, true, (266549/1000000)⟩, ⟨234, true, (80617/500000)⟩, ⟨168, true, (4296/15625)⟩, ⟨347, true, (3846/15625)⟩, ⟨279, true, (100429/500000)⟩, ⟨369, true, (131599/1000000)⟩, ⟨346, true, (34839/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨467, true, (8163/50000)⟩, ⟨48, true, (266549/1000000)⟩, ⟨234, true, (80617/500000)⟩, ⟨347, true, (3846/15625)⟩, ⟨279, true, (100429/500000)⟩, ⟨369, true, (131599/1000000)⟩, ⟨346, true, (34839/200000)⟩, ⟨46, true, (79661/500000)⟩, ⟨129, true, (60003/500000)⟩, ⟨479, true, (72201/500000)⟩, ⟨478, true, (81297/500000)⟩, ⟨345, true, (1267/8000)⟩, ⟨248, true, (167001/1000000)⟩, ⟨268, true, (53627/500000)⟩, ⟨126, true, (185069/1000000)⟩, ⟨26, true, (5989/62500)⟩, ⟨569, true, (168731/500000)⟩, ⟨389, true, (99769/250000)⟩, ⟨247, false, (50391/100000)⟩, ⟨245, true, (424559/1000000)⟩, ⟨14, true, (90563/250000)⟩, ⟨38, true, (315633/1000000)⟩, ⟨13, true, (42913/125000)⟩, ⟨289, true, (711441/1000000)⟩, ⟨249, true, (711441/1000000)⟩, ⟨124, true, (9411/12500)⟩, ⟨27, true, (86707/500000)⟩, ⟨127, true, (124949/500000)⟩, ⟨17, true, (44063/250000)⟩, ⟨378, true, (53269/250000)⟩, ⟨168, false, (13953/31250)⟩, ⟨689, true, (193419/500000)⟩, ⟨679, true, (111591/1000000)⟩, ⟨678, true, (164559/1000000)⟩, ⟨149, true, (73447/500000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (9042820099/16000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 24, 27, 28, 29, 31, 32, 33, 36, 38, 39, 41, 43, 49, 50, 51, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 107, [74, 31, 8, 69, 70, 13, 30], ⟨29, true, (127909/1000000)⟩⟩, ⟨.polynomial 39, [16, 8, 67], ⟨24, true, (174073/500000)⟩⟩, ⟨.polynomial 98, [17, 71, 15], ⟨28, true, (148039/500000)⟩⟩, ⟨.polynomial 88, [76, 10, 9], ⟨34, true, (426517/1000000)⟩⟩, ⟨.polynomial 44, [72, 18, 64], ⟨123, true, (371069/1000000)⟩⟩, ⟨.polynomial 99, [49, 71, 19], ⟨146, false, (568739/1000000)⟩⟩, ⟨.polynomial 47, [72, 69, 6], ⟨247, true, (17463/50000)⟩⟩, ⟨.polynomial 108, [0, 50, 11], ⟨479, false, (81481/250000)⟩⟩]
def state67 : List Endpoint := [⟨479, false, (81481/250000)⟩, ⟨247, true, (17463/50000)⟩, ⟨146, false, (568739/1000000)⟩, ⟨123, true, (371069/1000000)⟩, ⟨34, true, (426517/1000000)⟩, ⟨28, true, (148039/500000)⟩, ⟨24, true, (174073/500000)⟩, ⟨29, true, (127909/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 89, [71, 21, 41], ⟨278, true, (364813/1000000)⟩⟩, ⟨.polynomial 49, [13, 50, 60], ⟨278, false, (72773/125000)⟩⟩, ⟨.polynomial 52, [65, 20, 62], ⟨148, true, (174297/500000)⟩⟩, ⟨.polynomial 53, [11, 20, 43], ⟨469, true, (419253/1000000)⟩⟩, ⟨.polynomial 109, [1, 6], ⟨468, true, (19349/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 79, 20, 28, 34, 80, 75], ⟨368, true, (64817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 27, 83, 29, 34, 39, 3], ⟨146, true, (84819/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 75, 29, 83, 6, 44, 67], ⟨678, true, (165883/1000000)⟩⟩]
def state68 : List Endpoint := [⟨678, true, (165883/1000000)⟩, ⟨146, true, (84819/200000)⟩, ⟨368, true, (64817/500000)⟩, ⟨468, true, (19349/125000)⟩, ⟨469, true, (419253/1000000)⟩, ⟨148, true, (174297/500000)⟩, ⟨278, false, (72773/125000)⟩, ⟨278, true, (364813/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 76, 30, 84, 20, 75, 52], ⟨679, true, (55811/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 77, 31, 85, 40, 34, 52], ⟨689, true, (387787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [62, 73, 45, 11, 62], ⟨127, false, (101137/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [63, 74, 46, 12, 14, 59], ⟨137, false, (63459/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [38, 20, 83, 86, 18, 46], ⟨26, true, (96257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [39, 21, 84, 87, 95, 41, 49], ⟨16, true, (19757/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [40, 22, 85, 88, 46, 26], ⟨269, true, (16837/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [41, 23, 86, 89, 66, 15], ⟨469, false, (122567/200000)⟩⟩]
def state69 : List Endpoint := [⟨469, false, (122567/200000)⟩, ⟨269, true, (16837/100000)⟩, ⟨16, true, (19757/125000)⟩, ⟨26, true, (96257/1000000)⟩, ⟨137, false, (63459/200000)⟩, ⟨127, false, (101137/250000)⟩, ⟨689, true, (387787/1000000)⟩, ⟨679, true, (55811/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [42, 24, 87, 90, 66, 13, 76], ⟨168, false, (88951/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [68, 13, 2, 91, 37, 48], ⟨268, true, (53811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 35, 30, 19, 93, 88, 43], ⟨378, true, (107513/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [17, 11, 1, 90, 35, 63, 62], ⟨169, true, (146599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 10, 5, 2, 47, 85, 84], ⟨456, true, (239767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 38, 88, 32, 51, 49, 99], ⟨17, true, (88667/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 39, 89, 33, 25, 55, 38], ⟨127, true, (125551/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 40, 90, 34, 91, 16, 3], ⟨167, true, (76813/500000)⟩⟩]
def state70 : List Endpoint := [⟨167, true, (76813/500000)⟩, ⟨127, true, (125551/500000)⟩, ⟨17, true, (88667/500000)⟩, ⟨456, true, (239767/1000000)⟩, ⟨169, true, (146599/1000000)⟩, ⟨378, true, (107513/500000)⟩, ⟨268, true, (53811/500000)⟩, ⟨168, false, (88951/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 0, 32, 87, 88, 86, 48], ⟨579, true, (66487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [71, 85, 43, 88, 31, 107, 30], ⟨27, true, (87099/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [72, 86, 44, 89, 40, 94, 20], ⟨367, true, (113879/1000000)⟩⟩, ⟨.polynomial 59, [0, 88], ⟨35, true, (713729/1000000)⟩⟩, ⟨.polynomial 60, [99, 4], ⟨124, true, (188369/250000)⟩⟩, ⟨.polynomial 61, [100, 20], ⟨249, true, (44467/62500)⟩⟩, ⟨.polynomial 62, [101, 21], ⟨289, true, (44467/62500)⟩⟩, ⟨.polynomial 102, [18, 46, 105], ⟨24, true, (348579/1000000)⟩⟩]
def state71 : List Endpoint := [⟨24, true, (348579/1000000)⟩, ⟨289, true, (44467/62500)⟩, ⟨249, true, (44467/62500)⟩, ⟨124, true, (188369/250000)⟩, ⟨35, true, (713729/1000000)⟩, ⟨367, true, (113879/1000000)⟩, ⟨27, true, (87099/500000)⟩, ⟨579, true, (66487/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨24, true, (348579/1000000)⟩, ⟨289, true, (44467/62500)⟩, ⟨249, true, (44467/62500)⟩, ⟨124, true, (188369/250000)⟩, ⟨35, true, (713729/1000000)⟩, ⟨367, true, (113879/1000000)⟩, ⟨27, true, (87099/500000)⟩, ⟨579, true, (66487/500000)⟩, ⟨127, true, (125551/500000)⟩, ⟨17, true, (88667/500000)⟩, ⟨456, true, (239767/1000000)⟩, ⟨169, true, (146599/1000000)⟩, ⟨378, true, (107513/500000)⟩, ⟨268, true, (53811/500000)⟩, ⟨168, false, (88951/200000)⟩, ⟨469, false, (122567/200000)⟩, ⟨269, true, (16837/100000)⟩, ⟨16, true, (19757/125000)⟩, ⟨137, false, (63459/200000)⟩, ⟨127, false, (101137/250000)⟩, ⟨689, true, (387787/1000000)⟩, ⟨679, true, (55811/500000)⟩, ⟨678, true, (165883/1000000)⟩, ⟨146, true, (84819/200000)⟩, ⟨368, true, (64817/500000)⟩, ⟨468, true, (19349/125000)⟩, ⟨148, true, (174297/500000)⟩, ⟨247, true, (17463/50000)⟩, ⟨34, true, (426517/1000000)⟩, ⟨29, true, (127909/1000000)⟩, ⟨48, true, (266549/1000000)⟩, ⟨234, true, (80617/500000)⟩, ⟨279, true, (100429/500000)⟩, ⟨369, true, (131599/1000000)⟩, ⟨345, true, (1267/8000)⟩, ⟨248, true, (167001/1000000)⟩, ⟨149, true, (73447/500000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 33, 36, 39, 41, 42, 44, 45, 51, 52, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 64, [74, 17, 61], ⟨13, true, (43007/125000)⟩⟩, ⟨.polynomial 65, [75, 71, 25], ⟨38, true, (157817/500000)⟩⟩, ⟨.polynomial 66, [74, 11, 58], ⟨14, true, (181667/500000)⟩⟩, ⟨.polynomial 68, [72, 67, 8], ⟨237, true, (299879/1000000)⟩⟩, ⟨.polynomial 69, [73, 20, 37], ⟨239, true, (392969/1000000)⟩⟩, ⟨.polynomial 1, [72, 71, 15], ⟨245, true, (425767/1000000)⟩⟩, ⟨.polynomial 2, [52, 14, 62], ⟨247, false, (251353/500000)⟩⟩, ⟨.polynomial 73, [71, 20, 29], ⟨278, true, (73301/200000)⟩⟩]
def state72 : List Endpoint := [⟨278, true, (73301/200000)⟩, ⟨247, false, (251353/500000)⟩, ⟨245, true, (425767/1000000)⟩, ⟨239, true, (392969/1000000)⟩, ⟨237, true, (299879/1000000)⟩, ⟨14, true, (181667/500000)⟩, ⟨38, true, (157817/500000)⟩, ⟨13, true, (43007/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 74, [20, 68, 60], ⟨389, true, (200513/500000)⟩⟩, ⟨.polynomial 76, [63, 16, 30], ⟨569, true, (84399/250000)⟩⟩, ⟨.polynomial 106, [10, 74, 16, 77, 3], ⟨26, true, (96713/1000000)⟩⟩, ⟨.polynomial 79, [14, 75, 78, 19, 4], ⟨126, true, (37169/200000)⟩⟩, ⟨.polynomial 80, [79, 44, 14, 76, 5], ⟨269, true, (168779/1000000)⟩⟩, ⟨.polynomial 81, [80, 14, 48, 0, 58], ⟨268, true, (107703/1000000)⟩⟩, ⟨.polynomial 7, [18, 77, 12, 48, 64], ⟨358, true, (185723/1000000)⟩⟩, ⟨.polynomial 11, [46, 41, 18, 78, 57], ⟨248, true, (16849/100000)⟩⟩]
def state73 : List Endpoint := [⟨248, true, (16849/100000)⟩, ⟨358, true, (185723/1000000)⟩, ⟨268, true, (107703/1000000)⟩, ⟨269, true, (168779/1000000)⟩, ⟨126, true, (37169/200000)⟩, ⟨26, true, (96713/1000000)⟩, ⟨569, true, (84399/250000)⟩, ⟨389, true, (200513/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 110, [10, 39, 83, 75, 62], ⟨456, true, (9591/40000)⟩⟩, ⟨.polynomial 82, [11, 73, 44, 76, 63], ⟨457, true, (9153/62500)⟩⟩, ⟨.polynomial 13, [22, 76, 91, 3, 67], ⟨345, true, (19801/125000)⟩⟩, ⟨.polynomial 19, [46, 72, 11, 75, 38], ⟨478, true, (2571/15625)⟩⟩, ⟨.polynomial 104, [47, 58, 52, 76, 39], ⟨479, true, (73007/500000)⟩⟩, ⟨.polynomial 20, [50, 58, 92, 22, 69], ⟨129, true, (24061/200000)⟩⟩, ⟨.polynomial 101, [47, 97, 92, 25, 52, 10, 66], ⟨46, true, (160649/1000000)⟩⟩, ⟨.polynomial 84, [26, 47, 49, 92, 7, 84, 67], ⟨346, true, (87373/500000)⟩⟩]
def state74 : List Endpoint := [⟨346, true, (87373/500000)⟩, ⟨46, true, (160649/1000000)⟩, ⟨129, true, (24061/200000)⟩, ⟨479, true, (73007/500000)⟩, ⟨478, true, (2571/15625)⟩, ⟨345, true, (19801/125000)⟩, ⟨457, true, (9153/62500)⟩, ⟨456, true, (9591/40000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 32, [61, 93, 25, 85, 2, 48, 68], ⟨369, true, (131649/1000000)⟩⟩, ⟨.polynomial 37, [21, 61, 85, 28, 20, 81, 67], ⟨279, true, (100517/500000)⟩⟩, ⟨.polynomial 85, [94, 5, 17, 53, 21, 6, 69], ⟨347, true, (249191/1000000)⟩⟩, ⟨.polynomial 95, [90, 44, 57, 88, 25, 50, 77], ⟨168, true, (69167/250000)⟩⟩, ⟨.polynomial 105, [91, 16, 12, 89, 96, 51, 42], ⟨234, true, (40693/250000)⟩⟩, ⟨.polynomial 86, [57, 82, 92, 38, 27, 85, 47], ⟨48, true, (269503/1000000)⟩⟩, ⟨.polynomial 96, [97, 83, 94, 56, 57, 2, 74], ⟨467, true, (6603/40000)⟩⟩, ⟨.polynomial 107, [106, 51, 9, 101, 102, 17, 45], ⟨29, true, (25753/200000)⟩⟩]
def state75 : List Endpoint := [⟨29, true, (25753/200000)⟩, ⟨467, true, (6603/40000)⟩, ⟨48, true, (269503/1000000)⟩, ⟨234, true, (40693/250000)⟩, ⟨168, true, (69167/250000)⟩, ⟨347, true, (249191/1000000)⟩, ⟨279, true, (100517/500000)⟩, ⟨369, true, (131649/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 87, [91, 53, 88, 22, 14, 43, 47], ⟨157, true, (130287/1000000)⟩⟩, ⟨.polynomial 39, [22, 10, 100], ⟨24, true, (175181/500000)⟩⟩, ⟨.polynomial 98, [23, 104, 20], ⟨28, true, (37177/125000)⟩⟩, ⟨.polynomial 88, [109, 12, 11], ⟨34, true, (85679/200000)⟩⟩, ⟨.polynomial 44, [105, 24, 97], ⟨123, true, (74369/200000)⟩⟩, ⟨.polynomial 45, [104, 103, 20], ⟨245, true, (17031/40000)⟩⟩, ⟨.polynomial 99, [84, 105, 26], ⟨146, false, (567963/1000000)⟩⟩, ⟨.polynomial 47, [106, 103, 8], ⟨247, true, (14043/40000)⟩⟩]
def state76 : List Endpoint := [⟨247, true, (14043/40000)⟩, ⟨146, false, (567963/1000000)⟩, ⟨245, true, (17031/40000)⟩, ⟨123, true, (74369/200000)⟩, ⟨34, true, (85679/200000)⟩, ⟨28, true, (37177/125000)⟩, ⟨24, true, (175181/500000)⟩, ⟨157, true, (130287/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨247, true, (14043/40000)⟩, ⟨146, false, (567963/1000000)⟩, ⟨245, true, (17031/40000)⟩, ⟨123, true, (74369/200000)⟩, ⟨34, true, (85679/200000)⟩, ⟨28, true, (37177/125000)⟩, ⟨24, true, (175181/500000)⟩, ⟨157, true, (130287/1000000)⟩, ⟨29, true, (25753/200000)⟩, ⟨467, true, (6603/40000)⟩, ⟨48, true, (269503/1000000)⟩, ⟨234, true, (40693/250000)⟩, ⟨168, true, (69167/250000)⟩, ⟨347, true, (249191/1000000)⟩, ⟨279, true, (100517/500000)⟩, ⟨369, true, (131649/1000000)⟩, ⟨346, true, (87373/500000)⟩, ⟨46, true, (160649/1000000)⟩, ⟨129, true, (24061/200000)⟩, ⟨479, true, (73007/500000)⟩, ⟨478, true, (2571/15625)⟩, ⟨345, true, (19801/125000)⟩, ⟨248, true, (16849/100000)⟩, ⟨268, true, (107703/1000000)⟩, ⟨126, true, (37169/200000)⟩, ⟨26, true, (96713/1000000)⟩, ⟨569, true, (84399/250000)⟩, ⟨389, true, (200513/500000)⟩, ⟨247, false, (251353/500000)⟩, ⟨14, true, (181667/500000)⟩, ⟨38, true, (157817/500000)⟩, ⟨13, true, (43007/125000)⟩, ⟨289, true, (44467/62500)⟩, ⟨249, true, (44467/62500)⟩, ⟨124, true, (188369/250000)⟩, ⟨27, true, (87099/500000)⟩, ⟨127, true, (125551/500000)⟩, ⟨17, true, (88667/500000)⟩, ⟨378, true, (107513/500000)⟩, ⟨679, true, (55811/500000)⟩, ⟨678, true, (165883/1000000)⟩, ⟨368, true, (64817/500000)⟩, ⟨149, true, (73447/500000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 28, 29, 30, 31, 33, 37, 38, 39, 41, 42, 43, 46, 48, 49, 52, 61, 62, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 89, [70, 23, 40], ⟨278, true, (183293/500000)⟩⟩, ⟨.polynomial 49, [15, 50, 59], ⟨278, false, (72751/125000)⟩⟩, ⟨.polynomial 52, [64, 22, 61], ⟨148, true, (21909/62500)⟩⟩, ⟨.polynomial 53, [12, 22, 42], ⟨469, true, (422711/1000000)⟩⟩, ⟨.polynomial 109, [1, 5], ⟨468, true, (38981/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 28, 81, 30, 34, 39, 2], ⟨146, true, (425633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 73, 30, 81, 5, 44, 65], ⟨678, true, (33367/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 74, 31, 82, 21, 73, 51], ⟨679, true, (111647/1000000)⟩⟩]
def state77 : List Endpoint := [⟨679, true, (111647/1000000)⟩, ⟨678, true, (33367/200000)⟩, ⟨146, true, (425633/1000000)⟩, ⟨468, true, (38981/250000)⟩, ⟨469, true, (422711/1000000)⟩, ⟨148, true, (21909/62500)⟩, ⟨278, false, (72751/125000)⟩, ⟨278, true, (183293/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 75, 32, 83, 40, 35, 51], ⟨689, true, (388463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 71, 45, 9, 61], ⟨127, false, (402733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 72, 46, 10, 13, 58], ⟨137, false, (315603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [39, 20, 81, 84, 17, 46], ⟨26, true, (48521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [40, 21, 82, 85, 93, 41, 49], ⟨16, true, (158613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [41, 22, 83, 86, 46, 27], ⟨269, true, (42203/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [65, 10, 0, 87, 36, 46], ⟨268, true, (107997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 34, 29, 15, 89, 84, 42], ⟨378, true, (216441/1000000)⟩⟩]
def state78 : List Endpoint := [⟨378, true, (216441/1000000)⟩, ⟨268, true, (107997/1000000)⟩, ⟨269, true, (42203/250000)⟩, ⟨16, true, (158613/1000000)⟩, ⟨26, true, (48521/500000)⟩, ⟨137, false, (315603/1000000)⟩, ⟨127, false, (402733/1000000)⟩, ⟨689, true, (388463/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [14, 9, 1, 86, 34, 60, 59], ⟨169, true, (73351/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 8, 3, 2, 19, 81, 80], ⟨456, true, (120281/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 37, 84, 31, 49, 47, 95], ⟨17, true, (8909/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 38, 85, 32, 22, 53, 37], ⟨127, true, (252093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 39, 86, 33, 87, 14, 3], ⟨167, true, (38521/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 0, 30, 83, 84, 82, 47], ⟨579, true, (2661/20000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [68, 81, 42, 84, 28, 103, 27], ⟨27, true, (43707/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [69, 82, 43, 85, 39, 90, 64], ⟨367, true, (113977/1000000)⟩⟩]
def state79 : List Endpoint := [⟨367, true, (113977/1000000)⟩, ⟨27, true, (43707/250000)⟩, ⟨579, true, (2661/20000)⟩, ⟨167, true, (38521/250000)⟩, ⟨127, true, (252093/1000000)⟩, ⟨17, true, (8909/50000)⟩, ⟨456, true, (120281/500000)⟩, ⟨169, true, (73351/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨367, true, (113977/1000000)⟩, ⟨27, true, (43707/250000)⟩, ⟨579, true, (2661/20000)⟩, ⟨167, true, (38521/250000)⟩, ⟨127, true, (252093/1000000)⟩, ⟨17, true, (8909/50000)⟩, ⟨456, true, (120281/500000)⟩, ⟨378, true, (216441/1000000)⟩, ⟨268, true, (107997/1000000)⟩, ⟨269, true, (42203/250000)⟩, ⟨16, true, (158613/1000000)⟩, ⟨26, true, (48521/500000)⟩, ⟨137, false, (315603/1000000)⟩, ⟨127, false, (402733/1000000)⟩, ⟨679, true, (111647/1000000)⟩, ⟨678, true, (33367/200000)⟩, ⟨146, true, (425633/1000000)⟩, ⟨468, true, (38981/250000)⟩, ⟨148, true, (21909/62500)⟩, ⟨247, true, (14043/40000)⟩, ⟨34, true, (85679/200000)⟩, ⟨157, true, (130287/1000000)⟩, ⟨29, true, (25753/200000)⟩, ⟨48, true, (269503/1000000)⟩, ⟨234, true, (40693/250000)⟩, ⟨168, true, (69167/250000)⟩, ⟨279, true, (100517/500000)⟩, ⟨369, true, (131649/1000000)⟩, ⟨46, true, (160649/1000000)⟩, ⟨345, true, (19801/125000)⟩, ⟨248, true, (16849/100000)⟩, ⟨126, true, (37169/200000)⟩, ⟨38, true, (157817/500000)⟩, ⟨368, true, (64817/500000)⟩, ⟨149, true, (73447/500000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2987594601/8000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 24, 28, 31, 32, 34, 35, 36, 38, 39, 41, 45, 46, 48, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 59, [0, 52], ⟨35, true, (713827/1000000)⟩⟩, ⟨.polynomial 60, [63, 4], ⟨124, true, (376967/500000)⟩⟩, ⟨.polynomial 61, [64, 16], ⟨249, true, (711497/1000000)⟩⟩, ⟨.polynomial 62, [65, 17], ⟨289, true, (711497/1000000)⟩⟩, ⟨.polynomial 102, [15, 32, 69], ⟨24, true, (350691/1000000)⟩⟩, ⟨.polynomial 64, [77, 15, 64], ⟨13, true, (344613/1000000)⟩⟩, ⟨.polynomial 66, [76, 11, 60], ⟨14, true, (18209/50000)⟩⟩, ⟨.polynomial 68, [74, 69, 7], ⟨237, true, (299977/1000000)⟩⟩]
def state80 : List Endpoint := [⟨237, true, (299977/1000000)⟩, ⟨14, true, (18209/50000)⟩, ⟨13, true, (344613/1000000)⟩, ⟨24, true, (350691/1000000)⟩, ⟨289, true, (711497/1000000)⟩, ⟨249, true, (711497/1000000)⟩, ⟨124, true, (376967/500000)⟩, ⟨35, true, (713827/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 69, [75, 17, 35], ⟨239, true, (393461/1000000)⟩⟩, ⟨.polynomial 1, [74, 73, 15], ⟨245, true, (213281/500000)⟩⟩, ⟨.polynomial 2, [54, 14, 64], ⟨247, false, (100343/200000)⟩⟩, ⟨.polynomial 100, [42, 19, 36], ⟨128, true, (57051/100000)⟩⟩, ⟨.polynomial 73, [74, 20, 27], ⟨278, true, (45979/125000)⟩⟩, ⟨.polynomial 74, [20, 71, 63], ⟨389, true, (402441/1000000)⟩⟩, ⟨.polynomial 111, [35, 66, 17], ⟨156, true, (377371/1000000)⟩⟩, ⟨.polynomial 76, [67, 17, 29], ⟨569, true, (337697/1000000)⟩⟩]
def state81 : List Endpoint := [⟨569, true, (337697/1000000)⟩, ⟨156, true, (377371/1000000)⟩, ⟨389, true, (402441/1000000)⟩, ⟨278, true, (45979/125000)⟩, ⟨128, true, (57051/100000)⟩, ⟨247, false, (100343/200000)⟩, ⟨245, true, (213281/500000)⟩, ⟨239, true, (393461/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 106, [11, 78, 17, 81, 5], ⟨26, true, (24353/250000)⟩⟩, ⟨.polynomial 79, [15, 79, 82, 21, 6], ⟨126, true, (186481/1000000)⟩⟩, ⟨.polynomial 80, [83, 44, 15, 80, 7], ⟨269, true, (3383/20000)⟩⟩, ⟨.polynomial 81, [84, 15, 49, 0, 62], ⟨268, true, (3377/31250)⟩⟩, ⟨.polynomial 7, [19, 81, 52, 49, 68], ⟨358, true, (92877/500000)⟩⟩, ⟨.polynomial 11, [45, 39, 19, 82, 61], ⟨248, true, (33937/200000)⟩⟩, ⟨.polynomial 110, [12, 38, 87, 79, 66], ⟨456, true, (60237/250000)⟩⟩, ⟨.polynomial 13, [22, 79, 94, 2, 70], ⟨345, true, (158433/1000000)⟩⟩]
def state82 : List Endpoint := [⟨345, true, (158433/1000000)⟩, ⟨456, true, (60237/250000)⟩, ⟨248, true, (33937/200000)⟩, ⟨358, true, (92877/500000)⟩, ⟨268, true, (3377/31250)⟩, ⟨269, true, (3383/20000)⟩, ⟨126, true, (186481/1000000)⟩, ⟨26, true, (24353/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 19, [43, 75, 11, 78, 37], ⟨478, true, (166011/1000000)⟩⟩, ⟨.polynomial 104, [44, 61, 51, 79, 38], ⟨479, true, (73617/500000)⟩⟩, ⟨.polynomial 20, [48, 61, 95, 22, 72], ⟨129, true, (30151/250000)⟩⟩, ⟨.polynomial 112, [87, 92, 12, 51, 86, 17, 71], ⟨356, true, (7043/40000)⟩⟩, ⟨.polynomial 101, [45, 101, 96, 26, 51, 10, 70], ⟨46, true, (16169/100000)⟩⟩, ⟨.polynomial 84, [27, 62, 47, 96, 7, 88, 71], ⟨346, true, (2737/15625)⟩⟩, ⟨.polynomial 32, [65, 97, 26, 89, 3, 63, 72], ⟨369, true, (65849/500000)⟩⟩, ⟨.polynomial 33, [19, 89, 66, 23, 4, 38, 72], ⟨137, true, (48413/250000)⟩⟩]
def state83 : List Endpoint := [⟨137, true, (48413/250000)⟩, ⟨369, true, (65849/500000)⟩, ⟨346, true, (2737/15625)⟩, ⟨46, true, (16169/100000)⟩, ⟨356, true, (7043/40000)⟩, ⟨129, true, (30151/250000)⟩, ⟨479, true, (73617/500000)⟩, ⟨478, true, (166011/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 37, [24, 66, 90, 30, 23, 86, 72], ⟨279, true, (201171/1000000)⟩⟩, ⟨.polynomial 85, [99, 7, 19, 52, 24, 8, 74], ⟨347, true, (25147/100000)⟩⟩, ⟨.polynomial 95, [95, 44, 57, 93, 66, 50, 82], ⟨168, true, (69491/250000)⟩⟩, ⟨.polynomial 86, [55, 86, 96, 40, 67, 89, 47], ⟨48, true, (271751/1000000)⟩⟩, ⟨.polynomial 96, [101, 87, 98, 54, 55, 1, 78], ⟨467, true, (166439/1000000)⟩⟩, ⟨.polynomial 97, [13, 105, 108, 70, 36, 54, 85], ⟨568, true, (278427/1000000)⟩⟩, ⟨.polynomial 39, [21, 9, 103], ⟨24, true, (176051/500000)⟩⟩, ⟨.polynomial 98, [22, 107, 19], ⟨28, true, (74619/250000)⟩⟩]
def state84 : List Endpoint := [⟨28, true, (74619/250000)⟩, ⟨24, true, (176051/500000)⟩, ⟨568, true, (278427/1000000)⟩, ⟨467, true, (166439/1000000)⟩, ⟨48, true, (271751/1000000)⟩, ⟨168, true, (69491/250000)⟩, ⟨347, true, (25147/100000)⟩, ⟨279, true, (201171/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨28, true, (74619/250000)⟩, ⟨24, true, (176051/500000)⟩, ⟨568, true, (278427/1000000)⟩, ⟨467, true, (166439/1000000)⟩, ⟨48, true, (271751/1000000)⟩, ⟨347, true, (25147/100000)⟩, ⟨279, true, (201171/1000000)⟩, ⟨137, true, (48413/250000)⟩, ⟨369, true, (65849/500000)⟩, ⟨346, true, (2737/15625)⟩, ⟨46, true, (16169/100000)⟩, ⟨356, true, (7043/40000)⟩, ⟨129, true, (30151/250000)⟩, ⟨479, true, (73617/500000)⟩, ⟨478, true, (166011/1000000)⟩, ⟨456, true, (60237/250000)⟩, ⟨248, true, (33937/200000)⟩, ⟨268, true, (3377/31250)⟩, ⟨126, true, (186481/1000000)⟩, ⟨26, true, (24353/250000)⟩, ⟨569, true, (337697/1000000)⟩, ⟨247, false, (100343/200000)⟩, ⟨14, true, (18209/50000)⟩, ⟨13, true, (344613/1000000)⟩, ⟨289, true, (711497/1000000)⟩, ⟨249, true, (711497/1000000)⟩, ⟨124, true, (376967/500000)⟩, ⟨27, true, (43707/250000)⟩, ⟨127, true, (252093/1000000)⟩, ⟨17, true, (8909/50000)⟩, ⟨378, true, (216441/1000000)⟩, ⟨679, true, (111647/1000000)⟩, ⟨678, true, (33367/200000)⟩, ⟨38, true, (157817/500000)⟩, ⟨368, true, (64817/500000)⟩, ⟨149, true, (73447/500000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (10496459969/20000000000)⟩, ⟨349, false, (1451008940463/2000000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 29, 33, 34, 36, 37, 38, 41, 44, 45, 47, 54, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 112, 113] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 88, [66, 10, 9], ⟨34, true, (214929/500000)⟩⟩, ⟨.polynomial 43, [64, 62, 12], ⟨235, true, (14483/40000)⟩⟩, ⟨.polynomial 44, [65, 20, 59], ⟨123, true, (372481/1000000)⟩⟩, ⟨.polynomial 45, [65, 64, 18], ⟨245, true, (106737/250000)⟩⟩, ⟨.polynomial 99, [49, 66, 22], ⟨146, false, (567327/1000000)⟩⟩, ⟨.polynomial 47, [67, 64, 8], ⟨247, true, (352439/1000000)⟩⟩, ⟨.polynomial 108, [0, 50, 12], ⟨479, false, (5038/15625)⟩⟩, ⟨.polynomial 89, [66, 24, 39], ⟨278, true, (367899/1000000)⟩⟩]
def state85 : List Endpoint := [⟨278, true, (367899/1000000)⟩, ⟨479, false, (5038/15625)⟩, ⟨247, true, (352439/1000000)⟩, ⟨146, false, (567327/1000000)⟩, ⟨245, true, (106737/250000)⟩, ⟨123, true, (372481/1000000)⟩, ⟨235, true, (14483/40000)⟩, ⟨34, true, (214929/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 49, [14, 50, 57], ⟨278, false, (581871/1000000)⟩⟩, ⟨.polynomial 90, [14, 16, 62], ⟨134, true, (269061/500000)⟩⟩, ⟨.polynomial 52, [63, 24, 60], ⟨148, true, (352011/1000000)⟩⟩, ⟨.polynomial 53, [14, 24, 42], ⟨469, true, (10633/25000)⟩⟩, ⟨.polynomial 109, [1, 7], ⟨468, true, (31359/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 30, 77, 32, 35, 39, 2], ⟨146, true, (213399/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 71, 32, 77, 6, 44, 64], ⟨678, true, (83773/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 72, 33, 78, 21, 71, 52], ⟨679, true, (55833/500000)⟩⟩]
def state86 : List Endpoint := [⟨679, true, (55833/500000)⟩, ⟨678, true, (83773/500000)⟩, ⟨146, true, (213399/500000)⟩, ⟨468, true, (31359/200000)⟩, ⟨469, true, (10633/25000)⟩, ⟨148, true, (352011/1000000)⟩, ⟨134, true, (269061/500000)⟩, ⟨278, false, (581871/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [61, 2, 34, 78, 12, 71], ⟨456, true, (24173/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [62, 70, 45, 11, 62], ⟨127, false, (401369/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [63, 71, 46, 12, 15, 59], ⟨137, false, (157163/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [40, 22, 78, 81, 20, 46], ⟨26, true, (97673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [41, 23, 79, 82, 87, 42, 49], ⟨16, true, (9941/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [42, 24, 80, 83, 46, 27], ⟨269, true, (6767/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [43, 25, 81, 84, 66, 15], ⟨469, false, (152759/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [67, 11, 1, 85, 39, 47], ⟨268, true, (1083/10000)⟩⟩]
def state87 : List Endpoint := [⟨268, true, (1083/10000)⟩, ⟨469, false, (152759/250000)⟩, ⟨269, true, (6767/40000)⟩, ⟨16, true, (9941/62500)⟩, ⟨26, true, (97673/1000000)⟩, ⟨137, false, (157163/500000)⟩, ⟨127, false, (401369/1000000)⟩, ⟨456, true, (24173/100000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [15, 9, 0, 83, 36, 61, 60], ⟨169, true, (146801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 38, 81, 30, 48, 47, 90], ⟨17, true, (22353/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 39, 82, 31, 23, 52, 38], ⟨127, true, (31613/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 40, 83, 32, 84, 13, 2], ⟨167, true, (38609/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 0, 31, 81, 82, 80, 48], ⟨579, true, (16639/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [68, 79, 43, 82, 30, 96, 29], ⟨27, true, (43831/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [69, 80, 44, 83, 39, 87, 64], ⟨367, true, (28513/250000)⟩⟩, ⟨.polynomial 59, [0, 82], ⟨35, true, (356951/500000)⟩⟩]
def state88 : List Endpoint := [⟨35, true, (356951/500000)⟩, ⟨367, true, (28513/250000)⟩, ⟨27, true, (43831/250000)⟩, ⟨579, true, (16639/125000)⟩, ⟨167, true, (38609/250000)⟩, ⟨127, true, (31613/125000)⟩, ⟨17, true, (22353/125000)⟩, ⟨169, true, (146801/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨35, true, (356951/500000)⟩, ⟨367, true, (28513/250000)⟩, ⟨27, true, (43831/250000)⟩, ⟨579, true, (16639/125000)⟩, ⟨167, true, (38609/250000)⟩, ⟨127, true, (31613/125000)⟩, ⟨17, true, (22353/125000)⟩, ⟨169, true, (146801/1000000)⟩, ⟨268, true, (1083/10000)⟩, ⟨469, false, (152759/250000)⟩, ⟨269, true, (6767/40000)⟩, ⟨16, true, (9941/62500)⟩, ⟨26, true, (97673/1000000)⟩, ⟨137, false, (157163/500000)⟩, ⟨127, false, (401369/1000000)⟩, ⟨456, true, (24173/100000)⟩, ⟨679, true, (55833/500000)⟩, ⟨678, true, (83773/500000)⟩, ⟨146, true, (213399/500000)⟩, ⟨468, true, (31359/200000)⟩, ⟨148, true, (352011/1000000)⟩, ⟨134, true, (269061/500000)⟩, ⟨247, true, (352439/1000000)⟩, ⟨235, true, (14483/40000)⟩, ⟨34, true, (214929/500000)⟩, ⟨568, true, (278427/1000000)⟩, ⟨48, true, (271751/1000000)⟩, ⟨279, true, (201171/1000000)⟩, ⟨369, true, (65849/500000)⟩, ⟨46, true, (16169/100000)⟩, ⟨248, true, (33937/200000)⟩, ⟨38, true, (157817/500000)⟩, ⟨149, true, (73447/500000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨134, false, (11991543723/16000000000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨34, false, (5012405399/8000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 26, 30, 31, 34, 36, 38, 40, 42, 48, 65, 67, 69, 70, 73, 75, 76, 77, 78, 79, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 60, [49, 4], ⟨124, true, (377143/500000)⟩⟩, ⟨.polynomial 61, [50, 17], ⟨249, true, (177879/250000)⟩⟩, ⟨.polynomial 62, [51, 18], ⟨289, true, (177879/250000)⟩⟩, ⟨.polynomial 102, [15, 32, 55], ⟨24, true, (352363/1000000)⟩⟩, ⟨.polynomial 64, [60, 15, 51], ⟨13, true, (10783/31250)⟩⟩, ⟨.polynomial 68, [58, 54, 6], ⟨237, true, (75013/250000)⟩⟩, ⟨.polynomial 69, [59, 16, 34], ⟨239, true, (393873/1000000)⟩⟩, ⟨.polynomial 1, [59, 58, 22], ⟨245, true, (42773/100000)⟩⟩]
def state89 : List Endpoint := [⟨245, true, (42773/100000)⟩, ⟨239, true, (393873/1000000)⟩, ⟨237, true, (75013/250000)⟩, ⟨13, true, (10783/31250)⟩, ⟨24, true, (352363/1000000)⟩, ⟨289, true, (177879/250000)⟩, ⟨249, true, (177879/250000)⟩, ⟨124, true, (377143/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 2, [46, 13, 52], ⟨247, false, (62613/125000)⟩⟩, ⟨.polynomial 72, [60, 17, 34], ⟨258, true, (479727/1000000)⟩⟩, ⟨.polynomial 73, [59, 18, 27], ⟨278, true, (184423/500000)⟩⟩, ⟨.polynomial 76, [53, 14, 27], ⟨569, true, (168889/500000)⟩⟩, ⟨.polynomial 106, [8, 61, 14, 64, 3], ⟨26, true, (24493/250000)⟩⟩, ⟨.polynomial 79, [12, 62, 65, 18, 4], ⟨126, true, (186999/1000000)⟩⟩, ⟨.polynomial 80, [66, 41, 12, 63, 5], ⟨269, true, (169453/1000000)⟩⟩, ⟨.polynomial 81, [67, 12, 45, 0, 52], ⟨268, true, (27089/250000)⟩⟩]
def state90 : List Endpoint := [⟨268, true, (27089/250000)⟩, ⟨269, true, (169453/1000000)⟩, ⟨126, true, (186999/1000000)⟩, ⟨26, true, (24493/250000)⟩, ⟨569, true, (168889/500000)⟩, ⟨278, true, (184423/500000)⟩, ⟨258, true, (479727/1000000)⟩, ⟨247, false, (62613/125000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 82, [8, 60, 38, 61, 54], ⟨457, true, (147571/1000000)⟩⟩, ⟨.polynomial 19, [39, 58, 6, 61, 31], ⟨478, true, (83563/500000)⟩⟩, ⟨.polynomial 101, [37, 75, 72, 17, 44, 4, 54], ⟨46, true, (81249/500000)⟩⟩, ⟨.polynomial 36, [42, 63, 69, 40, 13, 64, 57], ⟨357, true, (92253/500000)⟩⟩, ⟨.polynomial 37, [14, 52, 66, 19, 13, 64, 55], ⟨279, true, (201281/1000000)⟩⟩, ⟨.polynomial 38, [71, 41, 10, 66, 11, 65, 59], ⟨578, true, (12289/62500)⟩⟩, ⟨.polynomial 95, [70, 33, 48, 69, 53, 40, 62], ⟨168, true, (278951/1000000)⟩⟩, ⟨.polynomial 86, [47, 64, 71, 29, 54, 67, 36], ⟨48, true, (136739/500000)⟩⟩]
def state91 : List Endpoint := [⟨48, true, (136739/500000)⟩, ⟨168, true, (278951/1000000)⟩, ⟨578, true, (12289/62500)⟩, ⟨279, true, (201281/1000000)⟩, ⟨357, true, (92253/500000)⟩, ⟨46, true, (81249/500000)⟩, ⟨478, true, (83563/500000)⟩, ⟨457, true, (147571/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨48, true, (136739/500000)⟩, ⟨168, true, (278951/1000000)⟩, ⟨578, true, (12289/62500)⟩, ⟨279, true, (201281/1000000)⟩, ⟨357, true, (92253/500000)⟩, ⟨46, true, (81249/500000)⟩, ⟨478, true, (83563/500000)⟩, ⟨457, true, (147571/1000000)⟩, ⟨268, true, (27089/250000)⟩, ⟨126, true, (186999/1000000)⟩, ⟨26, true, (24493/250000)⟩, ⟨569, true, (168889/500000)⟩, ⟨247, false, (62613/125000)⟩, ⟨237, true, (75013/250000)⟩, ⟨13, true, (10783/31250)⟩, ⟨289, true, (177879/250000)⟩, ⟨249, true, (177879/250000)⟩, ⟨124, true, (377143/500000)⟩, ⟨35, true, (356951/500000)⟩, ⟨579, true, (16639/125000)⟩, ⟨127, true, (31613/125000)⟩, ⟨169, true, (146801/1000000)⟩, ⟨469, false, (152759/250000)⟩, ⟨679, true, (55833/500000)⟩, ⟨148, true, (352011/1000000)⟩, ⟨247, true, (352439/1000000)⟩, ⟨38, true, (157817/500000)⟩, ⟨179, true, (23129/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨124, false, (33872289817/40000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (9668111299/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 18, 19, 21, 22, 23, 24, 27, 29, 31, 33, 40, 44, 46, 55, 57, 58, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 96, [42, 32, 40, 24, 25, 1, 29], ⟨467, true, (83737/500000)⟩⟩, ⟨.polynomial 87, [37, 24, 36, 12, 8, 22, 23], ⟨157, true, (65517/500000)⟩⟩, ⟨.polynomial 98, [12, 46, 10], ⟨28, true, (4677/15625)⟩⟩, ⟨.polynomial 44, [46, 12, 41], ⟨123, true, (372999/1000000)⟩⟩, ⟨.polynomial 47, [46, 44, 3], ⟨247, true, (176737/500000)⟩⟩, ⟨.polynomial 48, [46, 8, 24], ⟨259, true, (427393/1000000)⟩⟩, ⟨.polynomial 52, [41, 12, 38], ⟨148, true, (176563/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [38, 45, 16, 50, 10, 44, 34], ⟨679, true, (55841/500000)⟩⟩]
def state92 : List Endpoint := [⟨679, true, (55841/500000)⟩, ⟨148, true, (176563/500000)⟩, ⟨259, true, (427393/1000000)⟩, ⟨247, true, (176737/500000)⟩, ⟨123, true, (372999/1000000)⟩, ⟨28, true, (4677/15625)⟩, ⟨157, true, (65517/500000)⟩, ⟨467, true, (83737/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [38, 43, 28, 3, 38], ⟨127, false, (200167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [21, 8, 49, 51, 25, 12], ⟨269, true, (169473/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 42, 12, 8, 28, 24, 36], ⟨37, true, (46337/125000)⟩⟩]
def state93 : List Endpoint := [⟨37, true, (46337/125000)⟩, ⟨269, true, (169473/1000000)⟩, ⟨127, false, (200167/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-157817/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-356951/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-10783/31250),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-136739/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-372999/1000000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-177879/250000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-377143/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-427393/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-176563/500000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-169473/1000000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-92253/500000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-201281/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-81249/500000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-46337/125000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-176737/500000),[])]
def factor22 : Polynomial := [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5]), ((200167/500000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
def factor31 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-4677/15625),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-83563/500000),[])]
def factor35 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-75013/250000),[])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-55841/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (157817/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((157817/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (356951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((356951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (10783/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((10783/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (136739/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((136739/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (372999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((372999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (177879/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((177879/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (377143/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((377143/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (427393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((427393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (176563/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((176563/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨269, true, (169473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((169473/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (92253/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((92253/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (201281/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((201281/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (81249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((81249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (46337/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((46337/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (176737/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((176737/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, false, (200167/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,1,7)) ≤ (((200167/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (4677/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((4677/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (83563/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((83563/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (75013/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((75013/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (55841/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((55841/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((162013/500000),(204847/500000)), ((44789/250000),(66079/200000)), ((661279/1000000),(76683/100000)), ((116709/200000),(1293329/2000000)), ((300699/500000),(76683/100000)), ((775713/1000000),(1349/1600)), ((72261/200000),(60661/125000)), ((56203/250000),(34941/125000)), ((410399/1000000),(132003/250000)), ((297417/500000),(169283/250000)), ((467449/500000),1), ((49563/200000),(153413/500000)), ((44789/250000),(352183/1000000)), ((118059/125000),1)]

def box0 : Box := [((124873/1000000),(477917/1000000)), ((61979/500000),(386439/1000000)), ((140773/250000),(434349/500000)), ((2183/5000),(1293329/2000000)), ((255687/500000),(434349/500000)), ((630379/1000000),(875127/1000000)), ((67891/250000),(638481/1000000)), ((124873/1000000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((417737/500000),1), ((170129/1000000),(373187/1000000)), ((61979/500000),(240723/500000)), ((403209/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(170129/1000000)⟩, ⟨1,2,true,(140773/250000)⟩, ⟨2,0,false,(477917/1000000)⟩, ⟨3,3,true,(2183/5000)⟩, ⟨3,11,false,(373187/1000000)⟩, ⟨4,1,false,(110619/250000)⟩, ⟨5,1,false,(386439/1000000)⟩, ⟨5,10,true,(417737/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124873/1000000),(477917/1000000)), ((61979/500000),(386439/1000000)), ((140773/250000),(402421/500000)), ((226981/500000),(1293329/2000000)), ((551351/1000000),(434349/500000)), ((384757/500000),(875127/1000000)), ((67891/250000),(638481/1000000)), ((124873/1000000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((417737/500000),1), ((170129/1000000),(331127/1000000)), ((61979/500000),(88261/200000)), ((909459/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(812193/1000000)⟩, ⟨6,5,true,(384757/500000)⟩, ⟨7,4,true,(551351/1000000)⟩, ⟨7,12,false,(88261/200000)⟩, ⟨8,2,false,(402421/500000)⟩, ⟨9,3,true,(226981/500000)⟩, ⟨9,11,false,(331127/1000000)⟩, ⟨10,13,true,(909459/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124873/1000000),(477917/1000000)), ((61979/500000),(386439/1000000)), ((140773/250000),(402421/500000)), ((226981/500000),(1293329/2000000)), ((551351/1000000),(434349/500000)), ((384757/500000),(875127/1000000)), ((293431/1000000),(114591/200000)), ((18941/125000),(51513/125000)), ((325239/1000000),(335083/500000)), ((110579/250000),(707823/1000000)), ((417737/500000),1), ((170129/1000000),(331127/1000000)), ((61979/500000),(88261/200000)), ((909459/1000000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(136587/1000000)⟩, ⟨12,6,false,(114591/200000)⟩, ⟨13,6,true,(293431/1000000)⟩, ⟨14,8,false,(335083/500000)⟩, ⟨15,8,true,(325239/1000000)⟩, ⟨16,9,false,(707823/1000000)⟩, ⟨17,7,true,(18941/125000)⟩, ⟨18,7,false,(51513/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((136587/1000000),(477917/1000000)), ((61979/500000),(386439/1000000)), ((140773/250000),(402421/500000)), ((226981/500000),(1293329/2000000)), ((551351/1000000),(402421/500000)), ((384757/500000),(863413/1000000)), ((293431/1000000),(114591/200000)), ((18941/125000),(68369/200000)), ((325239/1000000),(317397/500000)), ((31737/62500),(707823/1000000)), ((417737/500000),1), ((170129/1000000),(331127/1000000)), ((61979/500000),(88261/200000)), ((909459/1000000),1)]
def cutGroup3 : List Cut := [⟨19,7,false,(68369/200000)⟩, ⟨20,9,true,(481477/1000000)⟩, ⟨21,9,true,(31737/62500)⟩, ⟨22,8,false,(162919/250000)⟩, ⟨23,8,false,(317397/500000)⟩, ⟨24,4,false,(402421/500000)⟩, ⟨25,0,true,(136587/1000000)⟩, ⟨26,5,false,(863413/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((2793/10000),(477917/1000000)), ((31843/200000),(386439/1000000)), ((125549/200000),(402421/500000)), ((226981/500000),(1293329/2000000)), ((551351/1000000),(402421/500000)), ((384757/500000),(863413/1000000)), ((293431/1000000),(114591/200000)), ((18941/125000),(68369/200000)), ((325239/1000000),(317397/500000)), ((31737/62500),(707823/1000000)), ((170649/200000),1), ((170129/1000000),(331127/1000000)), ((127953/1000000),(401347/1000000)), ((909459/1000000),1)]
def cutGroup4 : List Cut := [⟨26,12,false,(401347/1000000)⟩, ⟨27,12,true,(127953/1000000)⟩, ⟨28,1,true,(127953/1000000)⟩, ⟨29,2,true,(125549/200000)⟩, ⟨30,0,true,(26159/125000)⟩, ⟨31,0,true,(2793/10000)⟩, ⟨32,1,true,(31843/200000)⟩, ⟨0,10,true,(170649/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((2793/10000),(6792/15625)), ((31843/200000),(352479/1000000)), ((126131/200000),(402421/500000)), ((492877/1000000),(1293329/2000000)), ((551351/1000000),(402421/500000)), ((384757/500000),(863413/1000000)), ((293431/1000000),(114591/200000)), ((18941/125000),(68369/200000)), ((325239/1000000),(317397/500000)), ((31737/62500),(707823/1000000)), ((870731/1000000),1), ((219399/1000000),(331127/1000000)), ((31843/200000),(401347/1000000)), ((909459/1000000),1)]
def cutGroup5 : List Cut := [⟨0,11,true,(219399/1000000)⟩, ⟨1,2,true,(126131/200000)⟩, ⟨2,0,false,(6792/15625)⟩, ⟨3,3,true,(492877/1000000)⟩, ⟨33,12,true,(31843/200000)⟩, ⟨4,1,false,(372837/1000000)⟩, ⟨5,1,false,(352479/1000000)⟩, ⟨5,10,true,(870731/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((2793/10000),(6792/15625)), ((31843/200000),(352479/1000000)), ((126131/200000),(782337/1000000)), ((4321/8000),(1293329/2000000)), ((36663/62500),(402421/500000)), ((154933/200000),(427977/500000)), ((293431/1000000),(114591/200000)), ((18941/125000),(68369/200000)), ((325239/1000000),(317397/500000)), ((31737/62500),(707823/1000000)), ((44989/50000),1), ((219399/1000000),(157631/500000)), ((31843/200000),(377449/1000000)), ((909459/1000000),1)]
def cutGroup6 : List Cut := [⟨6,5,true,(154933/200000)⟩, ⟨7,4,true,(36663/62500)⟩, ⟨7,12,false,(377449/1000000)⟩, ⟨8,2,false,(782337/1000000)⟩, ⟨8,10,true,(44989/50000)⟩, ⟨9,3,true,(4321/8000)⟩, ⟨9,11,false,(157631/500000)⟩, ⟨10,5,false,(427977/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((2793/10000),(6792/15625)), ((31843/200000),(352479/1000000)), ((126131/200000),(782337/1000000)), ((4321/8000),(1293329/2000000)), ((36663/62500),(402421/500000)), ((154933/200000),(427977/500000)), ((333693/1000000),(535191/1000000)), ((18941/125000),(68369/200000)), ((22531/62500),(301189/500000)), ((31737/62500),(707823/1000000)), ((44989/50000),1), ((219399/1000000),(157631/500000)), ((31843/200000),(377449/1000000)), ((934791/1000000),1)]
def cutGroup7 : List Cut := [⟨10,13,true,(934791/1000000)⟩, ⟨12,6,false,(535191/1000000)⟩, ⟨13,6,true,(20543/62500)⟩, ⟨34,8,false,(623193/1000000)⟩, ⟨14,8,false,(613761/1000000)⟩, ⟨15,8,true,(22531/62500)⟩, ⟨35,6,true,(333693/1000000)⟩, ⟨36,8,false,(301189/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((2793/10000),(6792/15625)), ((31843/200000),(352479/1000000)), ((126131/200000),(782337/1000000)), ((4321/8000),(1293329/2000000)), ((36663/62500),(402421/500000)), ((154933/200000),(427977/500000)), ((333693/1000000),(535191/1000000)), ((11859/62500),(301837/1000000)), ((191707/500000),(285241/500000)), ((141109/250000),(343753/500000)), ((44989/50000),1), ((219399/1000000),(157631/500000)), ((31843/200000),(377449/1000000)), ((934791/1000000),1)]
def cutGroup8 : List Cut := [⟨16,9,false,(343753/500000)⟩, ⟨17,7,true,(11859/62500)⟩, ⟨19,7,false,(301837/1000000)⟩, ⟨37,8,true,(191707/500000)⟩, ⟨20,9,true,(269039/500000)⟩, ⟨21,8,false,(574991/1000000)⟩, ⟨21,9,true,(141109/250000)⟩, ⟨23,8,false,(285241/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((145327/500000),(6792/15625)), ((83021/500000),(352479/1000000)), ((19909/31250),(782337/1000000)), ((4321/8000),(1293329/2000000)), ((36663/62500),(782337/1000000)), ((154933/200000),(13293/15625)), ((333693/1000000),(535191/1000000)), ((11859/62500),(301837/1000000)), ((191707/500000),(285241/500000)), ((141109/250000),(343753/500000)), ((44989/50000),1), ((219399/1000000),(157631/500000)), ((162743/1000000),(369619/1000000)), ((934791/1000000),1)]
def cutGroup9 : List Cut := [⟨24,4,false,(782337/1000000)⟩, ⟨26,5,false,(13293/15625)⟩, ⟨26,12,false,(369619/1000000)⟩, ⟨27,12,true,(162743/1000000)⟩, ⟨28,1,true,(162743/1000000)⟩, ⟨29,2,true,(19909/31250)⟩, ⟨31,0,true,(145327/500000)⟩, ⟨32,1,true,(83021/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((316287/1000000),(204847/500000)), ((83021/500000),(42649/125000)), ((661279/1000000),(782337/1000000)), ((4321/8000),(1293329/2000000)), ((36663/62500),(782337/1000000)), ((154933/200000),(13293/15625)), ((333693/1000000),(535191/1000000)), ((11859/62500),(301837/1000000)), ((191707/500000),(285241/500000)), ((141109/250000),(343753/500000)), ((901149/1000000),1), ((49563/200000),(157631/500000)), ((34801/200000),(369619/1000000)), ((934791/1000000),1)]
def cutGroup10 : List Cut := [⟨0,0,true,(316287/1000000)⟩, ⟨0,10,true,(901149/1000000)⟩, ⟨0,11,true,(49563/200000)⟩, ⟨1,2,true,(661279/1000000)⟩, ⟨2,0,false,(204847/500000)⟩, ⟨33,12,true,(34801/200000)⟩, ⟨4,1,false,(343903/1000000)⟩, ⟨5,1,false,(42649/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((316287/1000000),(204847/500000)), ((83021/500000),(42649/125000)), ((661279/1000000),(76683/100000)), ((116709/200000),(1293329/2000000)), ((300699/500000),(782337/1000000)), ((775713/1000000),(847123/1000000)), ((333693/1000000),(535191/1000000)), ((11859/62500),(301837/1000000)), ((191707/500000),(285241/500000)), ((141109/250000),(343753/500000)), ((467449/500000),1), ((49563/200000),(153413/500000)), ((34801/200000),(5546/15625)), ((934791/1000000),1)]
def cutGroup11 : List Cut := [⟨6,5,true,(775713/1000000)⟩, ⟨7,4,true,(300699/500000)⟩, ⟨7,12,false,(5546/15625)⟩, ⟨8,2,false,(76683/100000)⟩, ⟨8,10,true,(467449/500000)⟩, ⟨9,3,true,(116709/200000)⟩, ⟨9,11,false,(153413/500000)⟩, ⟨10,5,false,(847123/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((316287/1000000),(204847/500000)), ((83021/500000),(66079/200000)), ((661279/1000000),(76683/100000)), ((116709/200000),(1293329/2000000)), ((300699/500000),(782337/1000000)), ((775713/1000000),(847123/1000000)), ((72261/200000),(60661/125000)), ((11859/62500),(301837/1000000)), ((384077/1000000),(110599/200000)), ((141109/250000),(169283/250000)), ((467449/500000),1), ((49563/200000),(153413/500000)), ((34801/200000),(5546/15625)), ((118059/125000),1)]
def cutGroup12 : List Cut := [⟨10,13,true,(118059/125000)⟩, ⟨12,6,false,(60661/125000)⟩, ⟨13,6,true,(13481/40000)⟩, ⟨38,1,false,(66079/200000)⟩, ⟨35,6,true,(72261/200000)⟩, ⟨36,8,false,(110599/200000)⟩, ⟨39,8,true,(384077/1000000)⟩, ⟨16,9,false,(169283/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((162013/500000),(204847/500000)), ((83021/500000),(66079/200000)), ((661279/1000000),(76683/100000)), ((116709/200000),(1293329/2000000)), ((300699/500000),(76683/100000)), ((775713/1000000),(847123/1000000)), ((72261/200000),(60661/125000)), ((56203/250000),(34941/125000)), ((410399/1000000),(132003/250000)), ((297417/500000),(169283/250000)), ((467449/500000),1), ((49563/200000),(153413/500000)), ((34801/200000),(5546/15625)), ((118059/125000),1)]
def cutGroup13 : List Cut := [⟨17,7,true,(56203/250000)⟩, ⟨19,0,true,(162013/500000)⟩, ⟨19,7,false,(34941/125000)⟩, ⟨37,8,true,(410399/1000000)⟩, ⟨20,9,true,(57377/100000)⟩, ⟨21,8,false,(132003/250000)⟩, ⟨21,9,true,(297417/500000)⟩, ⟨24,4,false,(76683/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨26,5,false,(1349/1600)⟩, ⟨26,12,false,(352183/1000000)⟩, ⟨27,12,true,(44789/250000)⟩, ⟨28,1,true,(44789/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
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
  exact coordinate_bounds p hbox hs hstate93


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-145283600983/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-108268992593/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-53825985013/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-31321309817/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-65668282271/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-129295161141/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2374081671/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14947245193/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-1965730863/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-786969093/1953125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-382720838913/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-11691610681/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-79061470601/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-39636436291/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-103849899753/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-72314276931/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((293837/500000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨349, false, (1300985657467/2000000000000)⟩, ⟨346, false, (130966466049/400000000000)⟩, ⟨249, false, (205211/250000)⟩, ⟨247, false, (420879042973/1000000000000)⟩, ⟨236, false, (10266958617/62500000000)⟩, ⟨38, false, (85417387957/250000000000)⟩, ⟨13, false, (39806068617/100000000000)⟩, ⟨34, false, (118282017703/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨478, true, (32652011843/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (786969093/1953125000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (105126044293/1000000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (218069545313/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (27805849359/100000000000)⟩, ⟨134, true, (7854410157/12500000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (129295161141/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (29460495881/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (17805541341/25000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (58053109571/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (495640464801/1000000000000)⟩, ⟨27, true, (90748412211/500000000000)⟩, ⟨24, true, (92630096491/250000000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,9) true (1300985657467/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((1300985657467/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (130966466049/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((130966466049/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (205211/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((205211/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (420879042973/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((420879042973/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (10266958617/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((10266958617/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (85417387957/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((85417387957/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (39806068617/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((39806068617/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (118282017703/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((118282017703/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,8) true (32652011843/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-32652011843/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (786969093/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-786969093/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,8) false (105126044293/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-105126044293/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (218069545313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-218069545313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (27805849359/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-27805849359/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (7854410157/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-7854410157/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (129295161141/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-129295161141/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,8) false (29460495881/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 true
              [(1,[11]), (-1,[1, 11]), (-1,[3, 10]), (1,[1, 3])] ((-29460495881/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (17805541341/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-17805541341/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,7) true (58053109571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 7 false
              [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((-58053109571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (495640464801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-495640464801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (90748412211/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-90748412211/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (92630096491/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-92630096491/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,6,8⟩
def clause : Clause := [[(1,[34, 368]), (-1,[36, 348]), (-1,[38, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(1,[13, 368]), (-1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (-1,[137, 368]), (1,[138, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,3,1⟩
def clause : Clause := [[(-1,[26, 136]), (-1,[36, 126]), (1,[16, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (-1,[36, 267]), (1,[67, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,2,3,8⟩
def clause : Clause := [[(1,[26, 368]), (-1,[36, 268]), (-1,[68, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(1,[26, 467]), (-1,[46, 267]), (-1,[67, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(-1,[26, 468]), (1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 30, 16], ⟨16, false, (212061/1000000)⟩⟩, ⟨.polynomial 1, [31, 30, 15], ⟨37, true, (151053/500000)⟩⟩, ⟨.polynomial 2, [32, 30, 15], ⟨38, true, (145563/500000)⟩⟩, ⟨.polynomial 2, [8, 33, 31], ⟨368, false, (15567/100000)⟩⟩, ⟨.polynomial 3, [7, 30, 26], ⟨467, false, (734/3125)⟩⟩, ⟨.polynomial 4, [15, 14, 13], ⟨148, true, (4947/15625)⟩⟩, ⟨.polynomial 5, [39, 28, 38, 32, 9], ⟨26, true, (121977/1000000)⟩⟩, ⟨.polynomial 6, [34, 29, 33, 30, 10], ⟨126, true, (53629/250000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (53629/250000)⟩, ⟨26, true, (121977/1000000)⟩, ⟨148, true, (4947/15625)⟩, ⟨467, false, (734/3125)⟩, ⟨368, false, (15567/100000)⟩, ⟨38, true, (145563/500000)⟩, ⟨37, true, (151053/500000)⟩, ⟨16, false, (212061/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [34, 29, 32, 30, 11], ⟨269, true, (1739/10000)⟩⟩, ⟨.polynomial 8, [35, 29, 34, 0, 11], ⟨268, true, (21967/200000)⟩⟩, ⟨.polynomial 9, [41, 26, 40, 29, 11], ⟨13, true, (319261/1000000)⟩⟩, ⟨.polynomial 10, [0, 28, 8, 30, 18], ⟨138, true, (71903/200000)⟩⟩, ⟨.polynomial 11, [19, 8, 42, 29, 9], ⟨346, false, (286529/1000000)⟩⟩, ⟨.polynomial 12, [11, 30, 10, 31, 20], ⟨378, true, (92191/500000)⟩⟩, ⟨.polynomial 13, [44, 2, 11, 30, 20], ⟨368, true, (152011/1000000)⟩⟩, ⟨.polynomial 13, [21, 11, 12, 31, 45], ⟨138, false, (375177/1000000)⟩⟩]
def state1 : List Endpoint := [⟨138, false, (375177/1000000)⟩, ⟨368, true, (152011/1000000)⟩, ⟨378, true, (92191/500000)⟩, ⟨346, false, (286529/1000000)⟩, ⟨138, true, (71903/200000)⟩, ⟨13, true, (319261/1000000)⟩, ⟨268, true, (21967/200000)⟩, ⟨269, true, (1739/10000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [35, 1, 33, 32, 0], ⟨346, true, (277643/1000000)⟩⟩, ⟨.polynomial 14, [4, 1, 34, 33, 2], ⟨134, false, (650283/1000000)⟩⟩, ⟨.polynomial 15, [37, 30, 36, 33, 18], ⟨137, true, (3661/20000)⟩⟩, ⟨.polynomial 16, [35, 5, 0, 4, 3], ⟨367, true, (119871/1000000)⟩⟩, ⟨.polynomial 17, [3, 14, 37, 31, 2], ⟨468, true, (96401/500000)⟩⟩, ⟨.polynomial 18, [14, 37, 51, 13, 20], ⟨236, true, (14757/100000)⟩⟩, ⟨.polynomial 18, [21, 26, 52, 14, 38], ⟨26, false, (8003/50000)⟩⟩, ⟨.polynomial 19, [16, 3, 53, 45, 27], ⟨67, true, (70829/500000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (70829/500000)⟩, ⟨26, false, (8003/50000)⟩, ⟨236, true, (14757/100000)⟩, ⟨468, true, (96401/500000)⟩, ⟨367, true, (119871/1000000)⟩, ⟨137, true, (3661/20000)⟩, ⟨134, false, (650283/1000000)⟩, ⟨346, true, (277643/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨67, true, (70829/500000)⟩, ⟨26, false, (8003/50000)⟩, ⟨236, true, (14757/100000)⟩, ⟨468, true, (96401/500000)⟩, ⟨268, true, (21967/200000)⟩, ⟨467, false, (734/3125)⟩, ⟨368, false, (15567/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 14, 19, 20, 46, 50, 52, 54] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [10, 4, 9, 2, 6], ⟨26, true, (76889/500000)⟩⟩, ⟨.polynomial 20, [2, 7, 10, 3, 11], ⟨268, false, (2407/20000)⟩⟩, ⟨.polynomial 21, [3, 7, 2, 10, 9], ⟨46, false, (262589/1000000)⟩⟩, ⟨.polynomial 22, [2, 6, 12, 11, 1], ⟨46, true, (318219/1000000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (318219/1000000)⟩, ⟨46, false, (262589/1000000)⟩, ⟨268, false, (2407/20000)⟩, ⟨26, true, (76889/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 0) (u := 1) (low := (318219/1000000)) (high := (262589/1000000))
    hstate3 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(1293329/2000000),true⟩)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmpppmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpmpl
