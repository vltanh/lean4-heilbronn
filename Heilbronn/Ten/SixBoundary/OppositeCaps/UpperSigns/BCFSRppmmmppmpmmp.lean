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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmppmpmm

/-! The scalar contradiction of the BC/FS route Rppmmmppmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppmpmmp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (4,7,9) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-108523946501/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-102719417257/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5013657241/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((34923445371/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-60123865167/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-102969705927/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3227484331/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-129162414379/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((180599921/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4541500011/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht10 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((32105219583/50000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((162429215279/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨158, false, (801604610213/1000000000000)⟩, ⟨149, false, (212839/500000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨258, false, (160093890069/200000000000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨249, false, (172649/200000)⟩, ⟨248, false, (31467179389/50000000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨239, false, (367877/500000)⟩, ⟨237, false, (143554066571/250000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨45, false, (58776128367/100000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨25, false, (81804007377/125000000000)⟩, ⟨24, false, (669703058487/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (79508253881/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127491/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (42673999289/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (21106359169/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (4852729539/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (9825140703/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (801604610213/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((801604610213/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (212839/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((212839/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (625895050983/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((625895050983/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (162429215279/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((162429215279/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (32105219583/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((32105219583/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (804148204333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((804148204333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (43647334013/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((43647334013/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (172649/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((172649/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (160093890069/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((160093890069/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50873059087/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50873059087/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (172649/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((172649/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (31467179389/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((31467179389/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (34938170131/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((34938170131/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (367877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((367877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (143554066571/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((143554066571/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (320975993393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((320975993393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (207679233001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((207679233001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (30174859297/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((30174859297/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (680047/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((680047/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (58776128367/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((58776128367/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (126105043641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((126105043641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (828732797803/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((828732797803/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (104702003767/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((104702003767/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (81804007377/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((81804007377/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (669703058487/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((669703058487/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (12702488259/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-12702488259/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (79508253881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-79508253881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (127491/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127491/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (42673999289/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-42673999289/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (287161/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-287161/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (46634550417/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-46634550417/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (21106359169/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21106359169/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (4852729539/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-4852729539/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (9825140703/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-9825140703/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 8 2 5 1 7
def clause : Clause := [[(1,[125, 478]), (-1,[157, 248]), (-1,[127, 458]), (-1,[257, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(-1,[136, 389]), (-1,[138, 369]), (1,[139, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(1,[26, 138]), (-1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C103

namespace C104
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C104

namespace C105
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    signed_clause hs C103.terms (by
      have h := p.upper_area.1
      norm_num [C103.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C104.terms (by
      have h := p.upper_area.2
      norm_num [C104.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 73, 60], ⟨25, true, (141527/500000)⟩⟩, ⟨.polynomial 1, [8, 51, 40], ⟨347, false, (500947/1000000)⟩⟩, ⟨.polynomial 2, [92, 77, 90, 85, 27], ⟨13, true, (55919/500000)⟩⟩, ⟨.polynomial 3, [91, 79, 88, 81, 29], ⟨18, true, (64573/500000)⟩⟩, ⟨.polynomial 4, [94, 68, 92, 74, 30], ⟨123, true, (59249/500000)⟩⟩, ⟨.polynomial 5, [68, 63, 66, 64, 17], ⟨269, true, (76501/500000)⟩⟩, ⟨.polynomial 6, [62, 52, 60, 57, 9], ⟨346, true, (144861/1000000)⟩⟩, ⟨.polynomial 7, [60, 53, 59, 58, 10], ⟨356, true, (69637/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (69637/500000)⟩, ⟨346, true, (144861/1000000)⟩, ⟨269, true, (76501/500000)⟩, ⟨123, true, (59249/500000)⟩, ⟨18, true, (64573/500000)⟩, ⟨13, true, (55919/500000)⟩, ⟨347, false, (500947/1000000)⟩, ⟨25, true, (141527/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [97, 46, 86, 70, 21], ⟨48, true, (167577/1000000)⟩⟩, ⟨.polynomial 9, [92, 69, 82, 78, 34], ⟨357, true, (138271/1000000)⟩⟩, ⟨.polynomial 10, [7, 46, 82, 63, 13], ⟨15, true, (115347/1000000)⟩⟩, ⟨.polynomial 11, [6, 50, 75, 61, 18], ⟨127, true, (196181/1000000)⟩⟩, ⟨.polynomial 12, [65, 51, 62, 55, 19], ⟨157, true, (114533/1000000)⟩⟩, ⟨.polynomial 13, [69, 49, 62, 56, 18], ⟨149, true, (114591/1000000)⟩⟩, ⟨.polynomial 14, [95, 53, 91, 64, 12], ⟨17, true, (103591/1000000)⟩⟩, ⟨.polynomial 15, [77, 47, 73, 56, 24], ⟨489, true, (28261/250000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (28261/250000)⟩, ⟨17, true, (103591/1000000)⟩, ⟨149, true, (114591/1000000)⟩, ⟨157, true, (114533/1000000)⟩, ⟨127, true, (196181/1000000)⟩, ⟨15, true, (115347/1000000)⟩, ⟨357, true, (138271/1000000)⟩, ⟨48, true, (167577/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 43, 74, 61, 18], ⟨279, true, (5783/40000)⟩⟩, ⟨.polynomial 17, [4, 107, 67, 16, 7, 105, 22], ⟨27, true, (117457/1000000)⟩⟩, ⟨.polynomial 18, [83, 99, 60, 108, 78, 102, 40], ⟨247, true, (22911/200000)⟩⟩, ⟨.polynomial 19, [70, 0, 67, 83, 69, 82, 35], ⟨167, true, (17527/125000)⟩⟩, ⟨.polynomial 20, [71, 81, 66, 84, 69, 83, 36], ⟨169, true, (86539/500000)⟩⟩, ⟨.polynomial 21, [78, 108, 100, 89, 104, 84, 44], ⟨256, true, (15437/125000)⟩⟩, ⟨.polynomial 22, [106, 82, 79, 4, 101, 89, 44], ⟨247, true, (37843/250000)⟩⟩, ⟨.polynomial 23, [86, 67, 82, 77, 85, 69, 37], ⟨468, true, (110731/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (110731/1000000)⟩, ⟨247, true, (37843/250000)⟩, ⟨256, true, (15437/125000)⟩, ⟨169, true, (86539/500000)⟩, ⟨167, true, (17527/125000)⟩, ⟨247, true, (22911/200000)⟩, ⟨27, true, (117457/1000000)⟩, ⟨279, true, (5783/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 63, 84, 80, 91, 67, 37], ⟨357, true, (144173/1000000)⟩⟩, ⟨.polynomial 25, [12, 87, 13, 66, 85, 63, 35], ⟨478, true, (93549/1000000)⟩⟩, ⟨.polynomial 26, [88, 59, 10, 86, 84, 68, 37], ⟨578, true, (58501/500000)⟩⟩, ⟨.polynomial 27, [91, 98, 105, 86, 115, 3, 53], ⟨168, true, (1071/8000)⟩⟩, ⟨.polynomial 28, [111, 58, 17, 73, 25, 61, 33], ⟨79, true, (24547/250000)⟩⟩, ⟨.polynomial 29, [11, 102, 89], ⟨25, true, (303457/1000000)⟩⟩, ⟨.polynomial 30, [107, 15, 69], ⟨14, true, (289591/1000000)⟩⟩, ⟨.polynomial 31, [99, 94, 24], ⟨234, true, (330861/1000000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (330861/1000000)⟩, ⟨14, true, (289591/1000000)⟩, ⟨25, true, (303457/1000000)⟩, ⟨79, true, (24547/250000)⟩, ⟨168, true, (1071/8000)⟩, ⟨578, true, (58501/500000)⟩, ⟨478, true, (93549/1000000)⟩, ⟨357, true, (144173/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [100, 10, 24], ⟨235, true, (35577/100000)⟩⟩, ⟨.polynomial 33, [101, 27, 79], ⟨239, true, (169501/500000)⟩⟩, ⟨.polynomial 34, [97, 93, 10], ⟨248, true, (296731/1000000)⟩⟩, ⟨.polynomial 35, [12, 18, 72], ⟨249, true, (388947/1000000)⟩⟩, ⟨.polynomial 36, [11, 81, 69], ⟨359, true, (330173/1000000)⟩⟩, ⟨.polynomial 37, [88, 85, 17], ⟨137, true, (40777/125000)⟩⟩, ⟨.polynomial 38, [89, 85, 10], ⟨138, true, (2559/8000)⟩⟩, ⟨.polynomial 39, [90, 85, 18], ⟨139, true, (179539/500000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (179539/500000)⟩, ⟨138, true, (2559/8000)⟩, ⟨137, true, (40777/125000)⟩, ⟨359, true, (330173/1000000)⟩, ⟨249, true, (388947/1000000)⟩, ⟨248, true, (296731/1000000)⟩, ⟨239, true, (169501/500000)⟩, ⟨235, true, (35577/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨139, true, (179539/500000)⟩, ⟨138, true, (2559/8000)⟩, ⟨137, true, (40777/125000)⟩, ⟨359, true, (330173/1000000)⟩, ⟨249, true, (388947/1000000)⟩, ⟨248, true, (296731/1000000)⟩, ⟨239, true, (169501/500000)⟩, ⟨235, true, (35577/100000)⟩, ⟨234, true, (330861/1000000)⟩, ⟨14, true, (289591/1000000)⟩, ⟨25, true, (303457/1000000)⟩, ⟨79, true, (24547/250000)⟩, ⟨168, true, (1071/8000)⟩, ⟨578, true, (58501/500000)⟩, ⟨478, true, (93549/1000000)⟩, ⟨468, true, (110731/1000000)⟩, ⟨247, true, (37843/250000)⟩, ⟨167, true, (17527/125000)⟩, ⟨27, true, (117457/1000000)⟩, ⟨279, true, (5783/40000)⟩, ⟨17, true, (103591/1000000)⟩, ⟨149, true, (114591/1000000)⟩, ⟨157, true, (114533/1000000)⟩, ⟨127, true, (196181/1000000)⟩, ⟨48, true, (167577/1000000)⟩, ⟨356, true, (69637/500000)⟩, ⟨346, true, (144861/1000000)⟩, ⟨269, true, (76501/500000)⟩, ⟨18, true, (64573/500000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨149, false, (212839/500000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨248, false, (31467179389/50000000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨239, false, (367877/500000)⟩, ⟨237, false, (143554066571/250000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨45, false, (58776128367/100000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨25, false, (81804007377/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127491/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 23, 25, 26, 27, 28, 31, 32, 33, 34, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 74, 75, 76, 77, 79, 80, 81, 83, 85, 86, 87, 88, 91, 93, 95, 96, 97, 98, 99, 100, 103, 104, 105, 107, 108, 111, 112, 113, 114, 117, 119, 120, 121, 122, 123, 125, 127, 128, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [61, 14, 56], ⟨148, true, (279549/1000000)⟩⟩, ⟨.polynomial 41, [23, 59, 18], ⟨156, true, (347749/1000000)⟩⟩, ⟨.polynomial 42, [91, 50], ⟨78, true, (14143/100000)⟩⟩, ⟨.polynomial 43, [12, 50], ⟨15, true, (123207/1000000)⟩⟩, ⟨.polynomial 44, [12], ⟨123, true, (330861/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (123207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 82, 90, 24, 97, 13], ⟨357, true, (7459/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 83, 91, 25, 31, 12, 70], ⟨478, true, (132549/1000000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (132549/1000000)⟩, ⟨357, true, (7459/50000)⟩, ⟨13, true, (123207/1000000)⟩, ⟨123, true, (330861/1000000)⟩, ⟨15, true, (123207/1000000)⟩, ⟨78, true, (14143/100000)⟩, ⟨156, true, (347749/1000000)⟩, ⟨148, true, (279549/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 83, 90, 101, 95, 87, 71], ⟨456, true, (142659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 34, 94, 99, 92, 9, 68], ⟨169, true, (178083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 3, 94, 99, 93, 10, 69], ⟨179, true, (121361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 78, 93, 101, 20, 83, 10], ⟨146, true, (89453/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [58, 73, 32, 98, 100, 83, 13], ⟨378, true, (74731/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [58, 73, 24, 99, 106, 90, 40], ⟨267, true, (100397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [59, 74, 25, 100, 106, 19, 88], ⟨278, true, (332469/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [60, 75, 26, 101, 97, 30, 69], ⟨678, true, (59119/500000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (59119/500000)⟩, ⟨278, true, (332469/1000000)⟩, ⟨267, true, (100397/1000000)⟩, ⟨378, true, (74731/500000)⟩, ⟨146, true, (89453/250000)⟩, ⟨179, true, (121361/1000000)⟩, ⟨169, true, (178083/1000000)⟩, ⟨456, true, (142659/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [60, 69, 27, 13, 103, 79, 78], ⟨457, true, (56911/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 43, 94, 98, 27, 108, 104], ⟨56, true, (1077/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 44, 95, 99, 94, 11, 1], ⟨567, true, (20831/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [61, 87, 5, 100, 24, 90, 11], ⟨468, true, (132401/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 0, 95, 97, 114, 29, 48], ⟨16, true, (3981/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [60, 1, 96, 98, 25, 95], ⟨269, true, (16003/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 44, 45, 98, 30, 95, 94], ⟨347, true, (220833/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 45, 46, 99, 100, 14, 11], ⟨467, true, (16903/125000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (16903/125000)⟩, ⟨347, true, (220833/1000000)⟩, ⟨269, true, (16003/100000)⟩, ⟨16, true, (3981/31250)⟩, ⟨468, true, (132401/1000000)⟩, ⟨567, true, (20831/200000)⟩, ⟨56, true, (1077/3125)⟩, ⟨457, true, (56911/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [62, 46, 47, 100, 29, 87, 23], ⟨478, true, (7149/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,1, false⟩, [62, 78, 44, 10, 20, 58, 57], ⟨137, false, (271401/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 87, 28, 3, 21, 104], ⟨127, true, (249869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [63, 88, 29, 4, 97, 91], ⟨157, true, (30351/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [62, 26, 97, 53, 119, 22], ⟨36, true, (93639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [63, 1, 31, 22, 124, 39, 123], ⟨27, true, (85843/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 47, 98, 99, 25, 110], ⟨236, true, (104489/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 48, 99, 100, 103, 8], ⟨346, true, (156741/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (156741/1000000)⟩, ⟨236, true, (104489/1000000)⟩, ⟨27, true, (85843/500000)⟩, ⟨36, true, (93639/1000000)⟩, ⟨157, true, (30351/250000)⟩, ⟨127, true, (249869/1000000)⟩, ⟨137, false, (271401/500000)⟩, ⟨478, true, (7149/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (156741/1000000)⟩, ⟨236, true, (104489/1000000)⟩, ⟨27, true, (85843/500000)⟩, ⟨36, true, (93639/1000000)⟩, ⟨157, true, (30351/250000)⟩, ⟨127, true, (249869/1000000)⟩, ⟨137, false, (271401/500000)⟩, ⟨478, true, (7149/50000)⟩, ⟨467, true, (16903/125000)⟩, ⟨269, true, (16003/100000)⟩, ⟨16, true, (3981/31250)⟩, ⟨567, true, (20831/200000)⟩, ⟨56, true, (1077/3125)⟩, ⟨457, true, (56911/500000)⟩, ⟨678, true, (59119/500000)⟩, ⟨267, true, (100397/1000000)⟩, ⟨378, true, (74731/500000)⟩, ⟨179, true, (121361/1000000)⟩, ⟨169, true, (178083/1000000)⟩, ⟨456, true, (142659/1000000)⟩, ⟨357, true, (7459/50000)⟩, ⟨13, true, (123207/1000000)⟩, ⟨123, true, (330861/1000000)⟩, ⟨148, true, (279549/1000000)⟩, ⟨138, true, (2559/8000)⟩, ⟨137, true, (40777/125000)⟩, ⟨359, true, (330173/1000000)⟩, ⟨239, true, (169501/500000)⟩, ⟨14, true, (289591/1000000)⟩, ⟨168, true, (1071/8000)⟩, ⟨578, true, (58501/500000)⟩, ⟨247, true, (37843/250000)⟩, ⟨167, true, (17527/125000)⟩, ⟨149, true, (114591/1000000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨149, false, (212839/500000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨239, false, (367877/500000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127491/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 27, 31, 33, 34, 35, 38, 41, 44, 45, 48, 49, 53, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 118, 124, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 32, 67, 68, 70, 23, 7], ⟨468, true, (5341/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [39, 30, 67, 69, 86, 85, 84], ⟨26, true, (119939/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [39, 20, 67, 70, 71, 28], ⟨356, true, (146599/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [40, 21, 68, 71, 44, 36], ⟨146, false, (606639/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [41, 22, 69, 72, 44, 39], ⟨469, false, (63487/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [42, 23, 70, 73, 44, 63], ⟨156, false, (609417/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [42, 60, 70, 22, 33, 79], ⟨279, true, (15349/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 39, 15, 67, 68, 65, 64], ⟨579, true, (60757/500000)⟩⟩]
def state9 : List Endpoint := [⟨579, true, (60757/500000)⟩, ⟨279, true, (15349/100000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨469, false, (63487/100000)⟩, ⟨146, false, (606639/1000000)⟩, ⟨356, true, (146599/1000000)⟩, ⟨26, true, (119939/1000000)⟩, ⟨468, true, (5341/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 63, 67, 16, 36, 18, 88], ⟨17, true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 41, 20, 13, 81, 80, 9], ⟨347, true, (230139/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 66, 40, 14, 22, 20, 89], ⟨67, true, (63607/500000)⟩⟩, ⟨.polynomial 46, [78, 22], ⟨35, true, (140801/200000)⟩⟩, ⟨.polynomial 47, [27, 67], ⟨289, true, (700247/1000000)⟩⟩, ⟨.polynomial 48, [80, 21], ⟨134, true, (367537/500000)⟩⟩, ⟨.polynomial 49, [81, 25], ⟨135, true, (140801/200000)⟩⟩, ⟨.polynomial 0, [17, 96, 90], ⟨25, true, (178843/500000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (178843/500000)⟩, ⟨135, true, (140801/200000)⟩, ⟨134, true, (367537/500000)⟩, ⟨289, true, (700247/1000000)⟩, ⟨35, true, (140801/200000)⟩, ⟨67, true, (63607/500000)⟩, ⟨347, true, (230139/1000000)⟩, ⟨17, true, (25367/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [14, 95, 90], ⟨28, true, (305939/1000000)⟩⟩, ⟨.polynomial 51, [20, 6, 84], ⟨37, true, (313853/1000000)⟩⟩, ⟨.polynomial 52, [100, 99, 31], ⟨45, true, (149911/500000)⟩⟩, ⟨.polynomial 53, [101, 10, 79], ⟨14, true, (62567/200000)⟩⟩, ⟨.polynomial 54, [21, 96, 20], ⟨234, true, (35423/100000)⟩⟩, ⟨.polynomial 55, [22, 36, 88], ⟨237, true, (148943/500000)⟩⟩, ⟨.polynomial 56, [23, 31, 87], ⟨239, true, (357519/1000000)⟩⟩, ⟨.polynomial 57, [99, 97, 22], ⟨248, true, (12781/40000)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (12781/40000)⟩, ⟨239, true, (357519/1000000)⟩, ⟨237, true, (148943/500000)⟩, ⟨234, true, (35423/100000)⟩, ⟨14, true, (62567/200000)⟩, ⟨45, true, (149911/500000)⟩, ⟨37, true, (313853/1000000)⟩, ⟨28, true, (305939/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [55, 17, 83], ⟨249, true, (198931/500000)⟩⟩, ⟨.polynomial 59, [100, 18, 17], ⟨259, true, (92001/250000)⟩⟩, ⟨.polynomial 60, [16, 90, 85], ⟨349, true, (416139/1000000)⟩⟩, ⟨.polynomial 61, [47, 91, 19], ⟨359, true, (181847/500000)⟩⟩, ⟨.polynomial 62, [96, 93, 46], ⟨139, true, (364083/1000000)⟩⟩, ⟨.polynomial 63, [45, 93, 83], ⟨389, true, (167731/500000)⟩⟩, ⟨.polynomial 64, [90, 37, 86], ⟨148, true, (16449/50000)⟩⟩, ⟨.polynomial 65, [42, 23, 86], ⟨569, true, (318669/1000000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (318669/1000000)⟩, ⟨148, true, (16449/50000)⟩, ⟨389, true, (167731/500000)⟩, ⟨139, true, (364083/1000000)⟩, ⟨359, true, (181847/500000)⟩, ⟨349, true, (416139/1000000)⟩, ⟨259, true, (92001/250000)⟩, ⟨249, true, (198931/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨569, true, (318669/1000000)⟩, ⟨148, true, (16449/50000)⟩, ⟨389, true, (167731/500000)⟩, ⟨139, true, (364083/1000000)⟩, ⟨359, true, (181847/500000)⟩, ⟨349, true, (416139/1000000)⟩, ⟨259, true, (92001/250000)⟩, ⟨249, true, (198931/500000)⟩, ⟨248, true, (12781/40000)⟩, ⟨239, true, (357519/1000000)⟩, ⟨237, true, (148943/500000)⟩, ⟨234, true, (35423/100000)⟩, ⟨14, true, (62567/200000)⟩, ⟨45, true, (149911/500000)⟩, ⟨37, true, (313853/1000000)⟩, ⟨28, true, (305939/1000000)⟩, ⟨25, true, (178843/500000)⟩, ⟨135, true, (140801/200000)⟩, ⟨134, true, (367537/500000)⟩, ⟨289, true, (700247/1000000)⟩, ⟨35, true, (140801/200000)⟩, ⟨67, true, (63607/500000)⟩, ⟨347, true, (230139/1000000)⟩, ⟨579, true, (60757/500000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨356, true, (146599/1000000)⟩, ⟨127, true, (249869/1000000)⟩, ⟨137, false, (271401/500000)⟩, ⟨467, true, (16903/125000)⟩, ⟨567, true, (20831/200000)⟩, ⟨56, true, (1077/3125)⟩, ⟨457, true, (56911/500000)⟩, ⟨678, true, (59119/500000)⟩, ⟨179, true, (121361/1000000)⟩, ⟨456, true, (142659/1000000)⟩, ⟨13, true, (123207/1000000)⟩, ⟨123, true, (330861/1000000)⟩, ⟨138, true, (2559/8000)⟩, ⟨137, true, (40777/125000)⟩, ⟨247, true, (37843/250000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨239, false, (367877/500000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 37, 38, 40, 43, 44, 45, 46, 49, 51, 53, 54, 56, 57, 63, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 99, 100, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [32, 58, 57], ⟨689, true, (152119/500000)⟩⟩, ⟨.polynomial 67, [21, 69, 36, 26, 44], ⟨36, true, (4787/50000)⟩⟩, ⟨.polynomial 68, [38, 69, 12, 70, 29], ⟨236, true, (4309/40000)⟩⟩, ⟨.polynomial 69, [21, 70, 25, 71, 30], ⟨346, true, (165373/1000000)⟩⟩, ⟨.polynomial 7, [21, 70, 8, 72, 45], ⟨356, true, (152829/1000000)⟩⟩, ⟨.polynomial 70, [73, 7, 42, 71, 46], ⟨368, true, (23451/250000)⟩⟩, ⟨.polynomial 71, [86, 24, 18, 42, 53], ⟨13, true, (98383/500000)⟩⟩, ⟨.polynomial 72, [0, 68, 19, 45, 51], ⟨17, true, (137867/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (137867/1000000)⟩, ⟨13, true, (98383/500000)⟩, ⟨368, true, (23451/250000)⟩, ⟨356, true, (152829/1000000)⟩, ⟨346, true, (165373/1000000)⟩, ⟨236, true, (4309/40000)⟩, ⟨36, true, (4787/50000)⟩, ⟨689, true, (152119/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [1, 68, 85, 25, 49], ⟨15, true, (25787/200000)⟩⟩, ⟨.polynomial 12, [26, 70, 47, 73, 53], ⟨157, true, (12247/100000)⟩⟩, ⟨.polynomial 13, [28, 70, 13, 74, 53], ⟨149, true, (32839/250000)⟩⟩, ⟨.polynomial 16, [20, 68, 30, 76, 51], ⟨279, true, (15717/100000)⟩⟩, ⟨.polynomial 73, [13, 26, 49, 91, 81, 4, 56], ⟨78, true, (41761/250000)⟩⟩, ⟨.polynomial 19, [81, 52, 80, 87, 51, 86, 62], ⟨167, true, (15239/100000)⟩⟩, ⟨.polynomial 20, [82, 21, 80, 88, 17, 87, 63], ⟨169, true, (38717/200000)⟩⟩, ⟨.polynomial 74, [31, 53, 87, 8, 93, 51, 58], ⟨27, true, (189971/1000000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (189971/1000000)⟩, ⟨169, true, (38717/200000)⟩, ⟨167, true, (15239/100000)⟩, ⟨78, true, (41761/250000)⟩, ⟨279, true, (15717/100000)⟩, ⟨149, true, (32839/250000)⟩, ⟨157, true, (12247/100000)⟩, ⟨15, true, (25787/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [87, 9, 92, 52, 31, 84, 58], ⟨26, true, (12073/100000)⟩⟩, ⟨.polynomial 76, [92, 85, 51, 53, 90, 34, 61], ⟨256, true, (9309/62500)⟩⟩, ⟨.polynomial 77, [93, 56, 49, 54, 90, 36, 61], ⟨247, true, (23907/125000)⟩⟩, ⟨.polynomial 78, [92, 57, 47, 55, 0, 87, 63], ⟨267, true, (106381/1000000)⟩⟩, ⟨.polynomial 79, [2, 23, 20, 56, 26, 88, 63], ⟨269, true, (111109/500000)⟩⟩, ⟨.polynomial 23, [94, 23, 92, 26, 29, 87, 69], ⟨468, true, (135391/1000000)⟩⟩, ⟨.polynomial 80, [82, 44, 25, 53, 26, 83, 65], ⟨479, true, (13849/125000)⟩⟩, ⟨.polynomial 81, [34, 13, 41, 95, 59, 54, 70], ⟨357, true, (171049/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (171049/1000000)⟩, ⟨479, true, (13849/125000)⟩, ⟨468, true, (135391/1000000)⟩, ⟨269, true, (111109/500000)⟩, ⟨267, true, (106381/1000000)⟩, ⟨247, true, (23907/125000)⟩, ⟨256, true, (9309/62500)⟩, ⟨26, true, (12073/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [42, 100, 36, 18, 17, 2, 79], ⟨168, true, (30009/200000)⟩⟩, ⟨.polynomial 28, [45, 58, 16, 90, 18, 48, 68], ⟨79, true, (139069/1000000)⟩⟩, ⟨.polynomial 29, [10, 104, 98], ⟨25, true, (375971/1000000)⟩⟩, ⟨.polynomial 83, [10, 103, 98], ⟨28, true, (30673/100000)⟩⟩, ⟨.polynomial 84, [26, 49, 95], ⟨37, true, (157977/500000)⟩⟩, ⟨.polynomial 85, [27, 105, 23], ⟨38, true, (17659/62500)⟩⟩, ⟨.polynomial 30, [109, 22, 91], ⟨14, true, (323867/1000000)⟩⟩, ⟨.polynomial 31, [28, 104, 27], ⟨234, true, (183049/500000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (183049/500000)⟩, ⟨14, true, (323867/1000000)⟩, ⟨38, true, (17659/62500)⟩, ⟨37, true, (157977/500000)⟩, ⟨28, true, (30673/100000)⟩, ⟨25, true, (375971/1000000)⟩, ⟨79, true, (139069/1000000)⟩, ⟨168, true, (30009/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [29, 12, 99], ⟨237, true, (153553/500000)⟩⟩, ⟨.polynomial 33, [30, 12, 99], ⟨239, true, (422943/1000000)⟩⟩, ⟨.polynomial 34, [107, 105, 12], ⟨248, true, (321391/1000000)⟩⟩, ⟨.polynomial 87, [57, 100, 12], ⟨349, true, (433931/1000000)⟩⟩, ⟨.polynomial 36, [12, 101, 59], ⟨359, true, (385563/1000000)⟩⟩, ⟨.polynomial 37, [105, 104, 23], ⟨137, true, (33839/100000)⟩⟩, ⟨.polynomial 38, [106, 32, 13], ⟨138, true, (336849/1000000)⟩⟩, ⟨.polynomial 39, [107, 105, 24], ⟨139, true, (75917/200000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (75917/200000)⟩, ⟨138, true, (336849/1000000)⟩, ⟨137, true, (33839/100000)⟩, ⟨359, true, (385563/1000000)⟩, ⟨349, true, (433931/1000000)⟩, ⟨248, true, (321391/1000000)⟩, ⟨239, true, (422943/1000000)⟩, ⟨237, true, (153553/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨139, true, (75917/200000)⟩, ⟨138, true, (336849/1000000)⟩, ⟨137, true, (33839/100000)⟩, ⟨359, true, (385563/1000000)⟩, ⟨349, true, (433931/1000000)⟩, ⟨248, true, (321391/1000000)⟩, ⟨239, true, (422943/1000000)⟩, ⟨237, true, (153553/500000)⟩, ⟨234, true, (183049/500000)⟩, ⟨14, true, (323867/1000000)⟩, ⟨38, true, (17659/62500)⟩, ⟨37, true, (157977/500000)⟩, ⟨28, true, (30673/100000)⟩, ⟨25, true, (375971/1000000)⟩, ⟨79, true, (139069/1000000)⟩, ⟨168, true, (30009/200000)⟩, ⟨357, true, (171049/1000000)⟩, ⟨479, true, (13849/125000)⟩, ⟨468, true, (135391/1000000)⟩, ⟨269, true, (111109/500000)⟩, ⟨247, true, (23907/125000)⟩, ⟨256, true, (9309/62500)⟩, ⟨26, true, (12073/100000)⟩, ⟨27, true, (189971/1000000)⟩, ⟨167, true, (15239/100000)⟩, ⟨78, true, (41761/250000)⟩, ⟨279, true, (15717/100000)⟩, ⟨149, true, (32839/250000)⟩, ⟨157, true, (12247/100000)⟩, ⟨17, true, (137867/1000000)⟩, ⟨13, true, (98383/500000)⟩, ⟨368, true, (23451/250000)⟩, ⟨356, true, (152829/1000000)⟩, ⟨346, true, (165373/1000000)⟩, ⟨236, true, (4309/40000)⟩, ⟨36, true, (4787/50000)⟩, ⟨689, true, (152119/500000)⟩, ⟨569, true, (318669/1000000)⟩, ⟨148, true, (16449/50000)⟩, ⟨389, true, (167731/500000)⟩, ⟨45, true, (149911/500000)⟩, ⟨135, true, (140801/200000)⟩, ⟨134, true, (367537/500000)⟩, ⟨289, true, (700247/1000000)⟩, ⟨35, true, (140801/200000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨127, true, (249869/1000000)⟩, ⟨567, true, (20831/200000)⟩, ⟨56, true, (1077/3125)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 53, 57, 58, 59, 60, 64, 66, 69, 70, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [28, 47, 24], ⟨156, true, (75803/200000)⟩⟩, ⟨.polynomial 44, [9], ⟨123, true, (183049/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 81, 86, 24, 42, 85, 73], ⟨456, true, (73179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 35, 51, 38, 88, 3, 71], ⟨169, true, (1031/5000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 35, 88, 39, 13, 46, 42], ⟨146, true, (400651/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [65, 74, 34, 92, 15, 82, 6], ⟨378, true, (38067/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 23, 20, 93, 28, 87, 25], ⟨267, true, (56501/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [66, 24, 21, 94, 19, 12, 50], ⟨278, true, (178973/500000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (178973/500000)⟩, ⟨267, true, (56501/500000)⟩, ⟨378, true, (38067/250000)⟩, ⟨146, true, (400651/1000000)⟩, ⟨169, true, (1031/5000)⟩, ⟨456, true, (73179/500000)⟩, ⟨123, true, (183049/500000)⟩, ⟨156, true, (75803/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [67, 25, 22, 95, 92, 26, 44], ⟨678, true, (15857/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 74, 23, 34, 49, 80, 79], ⟨457, true, (58077/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 43, 91, 44, 23, 54, 50], ⟨56, true, (47249/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 44, 92, 45, 34, 22, 98], ⟨67, true, (3757/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 45, 93, 46, 92, 28, 2], ⟨567, true, (3381/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 41, 59, 93, 21, 91, 55], ⟨347, true, (232811/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [69, 42, 60, 94, 95, 11, 9], ⟨467, true, (14453/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [70, 43, 61, 95, 20, 86, 53], ⟨478, true, (6173/40000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (6173/40000)⟩, ⟨467, true, (14453/100000)⟩, ⟨347, true, (232811/1000000)⟩, ⟨567, true, (3381/31250)⟩, ⟨67, true, (3757/25000)⟩, ⟨56, true, (47249/125000)⟩, ⟨457, true, (58077/500000)⟩, ⟨678, true, (15857/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,9, false⟩, [70, 81, 42, 8, 70], ⟨279, false, (412299/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,1, false⟩, [71, 82, 43, 9, 15, 68, 67], ⟨137, false, (107779/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [71, 87, 20, 4, 48, 27], ⟨17, true, (73253/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [72, 88, 21, 5, 17, 101], ⟨127, true, (261633/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [73, 89, 22, 6, 73], ⟨347, false, (441557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [74, 90, 23, 7, 62, 93], ⟨157, true, (124241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [74, 21, 98, 54, 66, 52], ⟨36, true, (1711/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [75, 1, 25, 39, 112, 36, 111], ⟨27, true, (101373/500000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (101373/500000)⟩, ⟨36, true, (1711/15625)⟩, ⟨157, true, (124241/1000000)⟩, ⟨347, false, (441557/1000000)⟩, ⟨127, true, (261633/1000000)⟩, ⟨17, true, (73253/500000)⟩, ⟨137, false, (107779/200000)⟩, ⟨279, false, (412299/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [6, 48, 99, 100, 22, 31], ⟨236, true, (58089/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 49, 100, 101, 102, 63, 9], ⟨468, true, (144307/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [77, 41, 57, 102, 115, 114, 38], ⟨26, true, (24791/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [77, 23, 101, 103, 69, 31], ⟨346, true, (16733/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [78, 24, 102, 104, 69, 31], ⟨356, true, (155959/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [79, 25, 103, 105, 30, 68], ⟨368, true, (48117/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [80, 26, 104, 106, 83, 57], ⟨146, false, (604239/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [80, 96, 104, 25, 37, 74], ⟨279, true, (166891/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (166891/1000000)⟩, ⟨146, false, (604239/1000000)⟩, ⟨368, true, (48117/500000)⟩, ⟨356, true, (155959/1000000)⟩, ⟨346, true, (16733/100000)⟩, ⟨26, true, (24791/200000)⟩, ⟨468, true, (144307/1000000)⟩, ⟨236, true, (58089/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (166891/1000000)⟩, ⟨146, false, (604239/1000000)⟩, ⟨368, true, (48117/500000)⟩, ⟨356, true, (155959/1000000)⟩, ⟨346, true, (16733/100000)⟩, ⟨26, true, (24791/200000)⟩, ⟨468, true, (144307/1000000)⟩, ⟨236, true, (58089/500000)⟩, ⟨27, true, (101373/500000)⟩, ⟨36, true, (1711/15625)⟩, ⟨157, true, (124241/1000000)⟩, ⟨347, false, (441557/1000000)⟩, ⟨127, true, (261633/1000000)⟩, ⟨17, true, (73253/500000)⟩, ⟨279, false, (412299/1000000)⟩, ⟨478, true, (6173/40000)⟩, ⟨467, true, (14453/100000)⟩, ⟨567, true, (3381/31250)⟩, ⟨67, true, (3757/25000)⟩, ⟨56, true, (47249/125000)⟩, ⟨457, true, (58077/500000)⟩, ⟨678, true, (15857/125000)⟩, ⟨278, true, (178973/500000)⟩, ⟨267, true, (56501/500000)⟩, ⟨378, true, (38067/250000)⟩, ⟨169, true, (1031/5000)⟩, ⟨456, true, (73179/500000)⟩, ⟨123, true, (183049/500000)⟩, ⟨137, true, (33839/100000)⟩, ⟨168, true, (30009/200000)⟩, ⟨357, true, (171049/1000000)⟩, ⟨479, true, (13849/125000)⟩, ⟨269, true, (111109/500000)⟩, ⟨247, true, (23907/125000)⟩, ⟨256, true, (9309/62500)⟩, ⟨167, true, (15239/100000)⟩, ⟨13, true, (98383/500000)⟩, ⟨569, true, (318669/1000000)⟩, ⟨134, true, (367537/500000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 34, 47, 48, 49, 51, 52, 53, 56, 62, 69, 74, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 35, 16, 60, 61, 59, 37], ⟨579, true, (127733/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [40, 36, 18, 11, 70, 39, 5], ⟨347, true, (243479/1000000)⟩⟩, ⟨.polynomial 46, [68, 19], ⟨35, true, (354021/500000)⟩⟩, ⟨.polynomial 47, [26, 60], ⟨289, true, (178213/250000)⟩⟩, ⟨.polynomial 48, [70, 20], ⟨134, true, (37219/50000)⟩⟩, ⟨.polynomial 49, [71, 22], ⟨135, true, (354021/500000)⟩⟩, ⟨.polynomial 0, [14, 82, 77], ⟨25, true, (194373/500000)⟩⟩, ⟨.polynomial 50, [12, 81, 77], ⟨28, true, (61991/200000)⟩⟩]
def state22 : List Endpoint := [⟨28, true, (61991/200000)⟩, ⟨25, true, (194373/500000)⟩, ⟨135, true, (354021/500000)⟩, ⟨134, true, (37219/50000)⟩, ⟨289, true, (178213/250000)⟩, ⟨35, true, (354021/500000)⟩, ⟨347, true, (243479/1000000)⟩, ⟨579, true, (127733/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 51, [17, 26, 74], ⟨37, true, (22049/62500)⟩⟩, ⟨.polynomial 52, [86, 85, 29], ⟨45, true, (151077/500000)⟩⟩, ⟨.polynomial 53, [87, 23, 70], ⟨14, true, (166253/500000)⟩⟩, ⟨.polynomial 54, [18, 83, 15], ⟨234, true, (94127/250000)⟩⟩, ⟨.polynomial 88, [19, 46, 15], ⟨235, true, (421081/1000000)⟩⟩, ⟨.polynomial 55, [20, 36, 79], ⟨237, true, (16109/50000)⟩⟩, ⟨.polynomial 56, [21, 46, 79], ⟨239, true, (107849/250000)⟩⟩, ⟨.polynomial 57, [87, 85, 21], ⟨248, true, (330307/1000000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (330307/1000000)⟩, ⟨239, true, (107849/250000)⟩, ⟨237, true, (16109/50000)⟩, ⟨235, true, (421081/1000000)⟩, ⟨234, true, (94127/250000)⟩, ⟨14, true, (166253/500000)⟩, ⟨45, true, (151077/500000)⟩, ⟨37, true, (22049/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 58, [49, 16, 47], ⟨249, true, (468939/1000000)⟩⟩, ⟨.polynomial 59, [88, 17, 16], ⟨259, true, (48453/125000)⟩⟩, ⟨.polynomial 1, [62, 16, 78], ⟨137, false, (134117/250000)⟩⟩, ⟨.polynomial 61, [49, 83, 18], ⟨359, true, (195891/500000)⟩⟩, ⟨.polynomial 89, [87, 22, 49], ⟨138, true, (339279/1000000)⟩⟩, ⟨.polynomial 62, [88, 86, 46], ⟨139, true, (1961/5000)⟩⟩, ⟨.polynomial 63, [46, 86, 78], ⟨389, true, (84567/250000)⟩⟩, ⟨.polynomial 64, [83, 38, 81], ⟨148, true, (13613/40000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (13613/40000)⟩, ⟨389, true, (84567/250000)⟩, ⟨139, true, (1961/5000)⟩, ⟨138, true, (339279/1000000)⟩, ⟨359, true, (195891/500000)⟩, ⟨137, false, (134117/250000)⟩, ⟨259, true, (48453/125000)⟩, ⟨249, true, (468939/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [41, 23, 81], ⟨569, true, (13157/40000)⟩⟩, ⟨.polynomial 66, [46, 82, 81], ⟨689, true, (39107/125000)⟩⟩, ⟨.polynomial 67, [23, 93, 62, 29, 69], ⟨36, true, (110641/1000000)⟩⟩, ⟨.polynomial 68, [54, 93, 13, 94, 8], ⟨236, true, (119317/1000000)⟩⟩, ⟨.polynomial 69, [23, 94, 26, 95, 9], ⟨346, true, (171251/1000000)⟩⟩, ⟨.polynomial 7, [23, 94, 9, 96, 70], ⟨356, true, (39357/250000)⟩⟩, ⟨.polynomial 70, [97, 7, 9, 95, 71], ⟨368, true, (96983/1000000)⟩⟩, ⟨.polynomial 90, [24, 100, 21, 18, 84], ⟨245, true, (1621/8000)⟩⟩]
def state25 : List Endpoint := [⟨245, true, (1621/8000)⟩, ⟨368, true, (96983/1000000)⟩, ⟨356, true, (39357/250000)⟩, ⟨346, true, (171251/1000000)⟩, ⟨236, true, (119317/1000000)⟩, ⟨36, true, (110641/1000000)⟩, ⟨689, true, (39107/125000)⟩, ⟨569, true, (13157/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 71, [110, 27, 21, 59, 79], ⟨13, true, (109311/500000)⟩⟩, ⟨.polynomial 72, [0, 93, 22, 61, 77], ⟨17, true, (19023/125000)⟩⟩, ⟨.polynomial 13, [29, 93, 12, 97, 77], ⟨149, true, (136441/1000000)⟩⟩, ⟨.polynomial 91, [21, 91, 57, 99, 49], ⟨378, true, (38353/250000)⟩⟩, ⟨.polynomial 92, [66, 96, 64, 56, 47], ⟨157, true, (125041/1000000)⟩⟩, ⟨.polynomial 16, [22, 93, 33, 101, 77], ⟨279, true, (8501/50000)⟩⟩, ⟨.polynomial 73, [14, 29, 17, 115, 106, 4, 82], ⟨78, true, (189893/1000000)⟩⟩, ⟨.polynomial 93, [98, 30, 17, 115, 19, 5, 82], ⟨79, true, (73871/500000)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (73871/500000)⟩, ⟨78, true, (189893/1000000)⟩, ⟨279, true, (8501/50000)⟩, ⟨157, true, (125041/1000000)⟩, ⟨378, true, (38353/250000)⟩, ⟨149, true, (136441/1000000)⟩, ⟨17, true, (19023/125000)⟩, ⟨13, true, (109311/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨79, true, (73871/500000)⟩, ⟨78, true, (189893/1000000)⟩, ⟨279, true, (8501/50000)⟩, ⟨157, true, (125041/1000000)⟩, ⟨378, true, (38353/250000)⟩, ⟨149, true, (136441/1000000)⟩, ⟨17, true, (19023/125000)⟩, ⟨13, true, (109311/500000)⟩, ⟨245, true, (1621/8000)⟩, ⟨368, true, (96983/1000000)⟩, ⟨356, true, (39357/250000)⟩, ⟨346, true, (171251/1000000)⟩, ⟨236, true, (119317/1000000)⟩, ⟨36, true, (110641/1000000)⟩, ⟨689, true, (39107/125000)⟩, ⟨569, true, (13157/40000)⟩, ⟨148, true, (13613/40000)⟩, ⟨139, true, (1961/5000)⟩, ⟨359, true, (195891/500000)⟩, ⟨259, true, (48453/125000)⟩, ⟨249, true, (468939/1000000)⟩, ⟨248, true, (330307/1000000)⟩, ⟨234, true, (94127/250000)⟩, ⟨14, true, (166253/500000)⟩, ⟨45, true, (151077/500000)⟩, ⟨28, true, (61991/200000)⟩, ⟨25, true, (194373/500000)⟩, ⟨135, true, (354021/500000)⟩, ⟨134, true, (37219/50000)⟩, ⟨289, true, (178213/250000)⟩, ⟨35, true, (354021/500000)⟩, ⟨347, true, (243479/1000000)⟩, ⟨579, true, (127733/1000000)⟩, ⟨468, true, (144307/1000000)⟩, ⟨127, true, (261633/1000000)⟩, ⟨467, true, (14453/100000)⟩, ⟨567, true, (3381/31250)⟩, ⟨67, true, (3757/25000)⟩, ⟨56, true, (47249/125000)⟩, ⟨457, true, (58077/500000)⟩, ⟨456, true, (73179/500000)⟩, ⟨123, true, (183049/500000)⟩, ⟨137, true, (33839/100000)⟩, ⟨247, true, (23907/125000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 46, 52, 56, 57, 58, 59, 60, 66, 67, 68, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [72, 43, 71, 78, 42, 77, 53], ⟨167, true, (39983/250000)⟩⟩, ⟨.polynomial 20, [73, 21, 71, 79, 18, 78, 54], ⟨169, true, (51989/250000)⟩⟩, ⟨.polynomial 74, [28, 44, 78, 9, 83, 43, 50], ⟨27, true, (106547/500000)⟩⟩, ⟨.polynomial 75, [78, 10, 82, 44, 28, 75, 50], ⟨26, true, (129581/1000000)⟩⟩, ⟨.polynomial 76, [12, 76, 44, 45, 81, 31, 53], ⟨256, true, (79199/500000)⟩⟩, ⟨.polynomial 77, [13, 47, 44, 46, 81, 33, 53], ⟨247, true, (41333/200000)⟩⟩, ⟨.polynomial 78, [83, 48, 41, 47, 0, 78, 55], ⟨267, true, (118681/1000000)⟩⟩, ⟨.polynomial 79, [2, 24, 22, 48, 26, 79, 55], ⟨269, true, (62633/250000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (62633/250000)⟩, ⟨267, true, (118681/1000000)⟩, ⟨247, true, (41333/200000)⟩, ⟨256, true, (79199/500000)⟩, ⟨26, true, (129581/1000000)⟩, ⟨27, true, (106547/500000)⟩, ⟨169, true, (51989/250000)⟩, ⟨167, true, (39983/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 80, [72, 39, 25, 47, 26, 73, 56], ⟨479, true, (29981/250000)⟩⟩, ⟨.polynomial 81, [31, 12, 37, 85, 50, 48, 61], ⟨357, true, (181841/1000000)⟩⟩, ⟨.polynomial 82, [38, 89, 33, 19, 17, 43, 69], ⟨168, true, (80257/500000)⟩⟩, ⟨.polynomial 29, [8, 92, 87], ⟨25, true, (199547/500000)⟩⟩, ⟨.polynomial 83, [8, 91, 87], ⟨28, true, (315581/1000000)⟩⟩, ⟨.polynomial 84, [26, 50, 84], ⟨37, true, (353921/1000000)⟩⟩, ⟨.polynomial 85, [27, 93, 23], ⟨38, true, (18789/62500)⟩⟩, ⟨.polynomial 30, [97, 21, 80], ⟨14, true, (42273/125000)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (42273/125000)⟩, ⟨38, true, (18789/62500)⟩, ⟨37, true, (353921/1000000)⟩, ⟨28, true, (315581/1000000)⟩, ⟨25, true, (199547/500000)⟩, ⟨168, true, (80257/500000)⟩, ⟨357, true, (181841/1000000)⟩, ⟨479, true, (29981/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [28, 93, 27], ⟨234, true, (23973/62500)⟩⟩, ⟨.polynomial 86, [29, 10, 88], ⟨237, true, (165499/500000)⟩⟩, ⟨.polynomial 33, [30, 10, 88], ⟨239, true, (462849/1000000)⟩⟩, ⟨.polynomial 36, [9, 88, 51], ⟨359, true, (201287/500000)⟩⟩, ⟨.polynomial 37, [92, 91, 19], ⟨137, true, (86483/250000)⟩⟩, ⟨.polynomial 38, [93, 30, 10], ⟨138, true, (350497/1000000)⟩⟩, ⟨.polynomial 39, [94, 92, 20], ⟨139, true, (98489/250000)⟩⟩, ⟨.polynomial 94, [27, 92, 84], ⟨389, true, (84853/250000)⟩⟩]
def state29 : List Endpoint := [⟨389, true, (84853/250000)⟩, ⟨139, true, (98489/250000)⟩, ⟨138, true, (350497/1000000)⟩, ⟨137, true, (86483/250000)⟩, ⟨359, true, (201287/500000)⟩, ⟨239, true, (462849/1000000)⟩, ⟨237, true, (165499/500000)⟩, ⟨234, true, (23973/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [27, 60, 23], ⟨156, true, (78633/200000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (23973/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [86, 101, 105, 22, 50, 34, 93], ⟨456, true, (14963/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 37, 65, 40, 107, 4, 91], ⟨169, true, (223381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [85, 37, 107, 41, 12, 56, 44], ⟨146, true, (51693/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [85, 94, 35, 111, 14, 102, 7], ⟨378, true, (156607/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [85, 21, 30, 112, 17, 51, 59], ⟨278, true, (367441/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [86, 22, 31, 113, 110, 64, 45], ⟨678, true, (16269/125000)⟩⟩]
def state30 : List Endpoint := [⟨678, true, (16269/125000)⟩, ⟨278, true, (367441/1000000)⟩, ⟨378, true, (156607/1000000)⟩, ⟨146, true, (51693/125000)⟩, ⟨169, true, (223381/1000000)⟩, ⟨456, true, (14963/100000)⟩, ⟨123, true, (23973/62500)⟩, ⟨156, true, (78633/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨678, true, (16269/125000)⟩, ⟨278, true, (367441/1000000)⟩, ⟨378, true, (156607/1000000)⟩, ⟨146, true, (51693/125000)⟩, ⟨169, true, (223381/1000000)⟩, ⟨456, true, (14963/100000)⟩, ⟨123, true, (23973/62500)⟩, ⟨156, true, (78633/200000)⟩, ⟨389, true, (84853/250000)⟩, ⟨138, true, (350497/1000000)⟩, ⟨137, true, (86483/250000)⟩, ⟨359, true, (201287/500000)⟩, ⟨239, true, (462849/1000000)⟩, ⟨237, true, (165499/500000)⟩, ⟨14, true, (42273/125000)⟩, ⟨37, true, (353921/1000000)⟩, ⟨28, true, (315581/1000000)⟩, ⟨25, true, (199547/500000)⟩, ⟨168, true, (80257/500000)⟩, ⟨357, true, (181841/1000000)⟩, ⟨269, true, (62633/250000)⟩, ⟨267, true, (118681/1000000)⟩, ⟨247, true, (41333/200000)⟩, ⟨256, true, (79199/500000)⟩, ⟨27, true, (106547/500000)⟩, ⟨167, true, (39983/250000)⟩, ⟨79, true, (73871/500000)⟩, ⟨78, true, (189893/1000000)⟩, ⟨279, true, (8501/50000)⟩, ⟨157, true, (125041/1000000)⟩, ⟨149, true, (136441/1000000)⟩, ⟨13, true, (109311/500000)⟩, ⟨356, true, (39357/250000)⟩, ⟨346, true, (171251/1000000)⟩, ⟨236, true, (119317/1000000)⟩, ⟨569, true, (13157/40000)⟩, ⟨148, true, (13613/40000)⟩, ⟨248, true, (330307/1000000)⟩, ⟨45, true, (151077/500000)⟩, ⟨135, true, (354021/500000)⟩, ⟨134, true, (37219/50000)⟩, ⟨289, true, (178213/250000)⟩, ⟨35, true, (354021/500000)⟩, ⟨347, true, (243479/1000000)⟩, ⟨127, true, (261633/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 42, 43, 44, 47, 48, 53, 56, 59, 60, 61, 62, 63, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 61, 26, 27, 38, 67, 66], ⟨457, true, (23283/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 34, 78, 35, 18, 43, 39], ⟨56, true, (77363/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 35, 79, 36, 26, 17, 84], ⟨67, true, (40709/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 36, 80, 37, 79, 22, 2], ⟨567, true, (55111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [57, 69, 48, 26, 10, 54], ⟨137, false, (66577/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 34, 49, 81, 82, 10, 8], ⟨467, true, (73913/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [58, 35, 50, 82, 43, 73, 42], ⟨478, true, (9857/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,9, false⟩, [58, 68, 35, 8, 58], ⟨279, false, (100701/250000)⟩⟩]
def state31 : List Endpoint := [⟨279, false, (100701/250000)⟩, ⟨478, true, (9857/62500)⟩, ⟨467, true, (73913/500000)⟩, ⟨137, false, (66577/125000)⟩, ⟨567, true, (55111/500000)⟩, ⟨67, true, (40709/250000)⟩, ⟨56, true, (77363/200000)⟩, ⟨457, true, (23283/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [58, 73, 18, 51, 39, 22], ⟨17, true, (78653/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [59, 74, 19, 52, 15, 87], ⟨127, true, (33557/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [60, 75, 20, 53, 60], ⟨347, false, (86803/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [61, 76, 21, 54, 50, 79], ⟨157, true, (125769/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 19, 84, 44, 54, 43], ⟨36, true, (22983/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 1, 23, 32, 97, 30, 96], ⟨27, true, (5359/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 39, 85, 86, 20, 27], ⟨236, true, (12477/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 40, 86, 87, 55, 58], ⟨346, true, (172489/1000000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (172489/1000000)⟩, ⟨236, true, (12477/100000)⟩, ⟨27, true, (5359/25000)⟩, ⟨36, true, (22983/200000)⟩, ⟨157, true, (125769/1000000)⟩, ⟨347, false, (86803/200000)⟩, ⟨127, true, (33557/125000)⟩, ⟨17, true, (78653/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 41, 87, 88, 89, 52, 9], ⟨468, true, (36871/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 21, 87, 89, 56, 28], ⟨356, true, (39743/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [65, 22, 88, 90, 27, 26], ⟨368, true, (98753/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [66, 23, 89, 91, 69, 49], ⟨146, false, (603511/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [66, 81, 89, 22, 32, 61], ⟨279, true, (87347/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [1, 46, 15, 86, 94, 30, 2], ⟨378, true, (78479/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 47, 16, 87, 88, 86, 57], ⟨579, true, (25871/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [68, 48, 19, 11, 97, 63, 7], ⟨347, true, (4967/20000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (4967/20000)⟩, ⟨579, true, (25871/200000)⟩, ⟨378, true, (78479/500000)⟩, ⟨279, true, (87347/500000)⟩, ⟨146, false, (603511/1000000)⟩, ⟨368, true, (98753/1000000)⟩, ⟨356, true, (39743/250000)⟩, ⟨468, true, (36871/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨347, true, (4967/20000)⟩, ⟨579, true, (25871/200000)⟩, ⟨378, true, (78479/500000)⟩, ⟨279, true, (87347/500000)⟩, ⟨368, true, (98753/1000000)⟩, ⟨356, true, (39743/250000)⟩, ⟨468, true, (36871/250000)⟩, ⟨346, true, (172489/1000000)⟩, ⟨236, true, (12477/100000)⟩, ⟨27, true, (5359/25000)⟩, ⟨36, true, (22983/200000)⟩, ⟨347, false, (86803/200000)⟩, ⟨127, true, (33557/125000)⟩, ⟨17, true, (78653/500000)⟩, ⟨279, false, (100701/250000)⟩, ⟨478, true, (9857/62500)⟩, ⟨467, true, (73913/500000)⟩, ⟨567, true, (55111/500000)⟩, ⟨67, true, (40709/250000)⟩, ⟨56, true, (77363/200000)⟩, ⟨457, true, (23283/200000)⟩, ⟨678, true, (16269/125000)⟩, ⟨278, true, (367441/1000000)⟩, ⟨169, true, (223381/1000000)⟩, ⟨456, true, (14963/100000)⟩, ⟨123, true, (23973/62500)⟩, ⟨137, true, (86483/250000)⟩, ⟨28, true, (315581/1000000)⟩, ⟨168, true, (80257/500000)⟩, ⟨357, true, (181841/1000000)⟩, ⟨269, true, (62633/250000)⟩, ⟨267, true, (118681/1000000)⟩, ⟨247, true, (41333/200000)⟩, ⟨256, true, (79199/500000)⟩, ⟨13, true, (109311/500000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨389, false, (625895050983/1000000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 29, 30, 34, 40, 42, 43, 44, 45, 46, 47, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [61, 17], ⟨35, true, (88759/125000)⟩⟩, ⟨.polynomial 47, [32, 53], ⟨289, true, (718531/1000000)⟩⟩, ⟨.polynomial 48, [63, 18], ⟨134, true, (186919/250000)⟩⟩, ⟨.polynomial 49, [64, 20], ⟨135, true, (88759/125000)⟩⟩, ⟨.polynomial 0, [13, 75, 70], ⟨25, true, (10009/25000)⟩⟩, ⟨.polynomial 51, [15, 23, 66], ⟨37, true, (370751/1000000)⟩⟩, ⟨.polynomial 52, [78, 77, 26], ⟨45, true, (60483/200000)⟩⟩, ⟨.polynomial 53, [79, 20, 62], ⟨14, true, (171653/500000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (171653/500000)⟩, ⟨45, true, (60483/200000)⟩, ⟨37, true, (370751/1000000)⟩, ⟨25, true, (10009/25000)⟩, ⟨135, true, (88759/125000)⟩, ⟨134, true, (186919/250000)⟩, ⟨289, true, (718531/1000000)⟩, ⟨35, true, (88759/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [16, 75, 15], ⟨234, true, (390259/1000000)⟩⟩, ⟨.polynomial 88, [17, 42, 14], ⟨235, true, (22107/50000)⟩⟩, ⟨.polynomial 55, [18, 41, 71], ⟨237, true, (336451/1000000)⟩⟩, ⟨.polynomial 56, [19, 41, 71], ⟨239, true, (234151/500000)⟩⟩, ⟨.polynomial 57, [79, 77, 18], ⟨248, true, (83371/250000)⟩⟩, ⟨.polynomial 59, [79, 16, 14], ⟨259, true, (397049/1000000)⟩⟩, ⟨.polynomial 1, [54, 14, 69], ⟨137, false, (531597/1000000)⟩⟩, ⟨.polynomial 61, [44, 74, 16], ⟨359, true, (101049/250000)⟩⟩]
def state35 : List Endpoint := [⟨359, true, (101049/250000)⟩, ⟨137, false, (531597/1000000)⟩, ⟨259, true, (397049/1000000)⟩, ⟨248, true, (83371/250000)⟩, ⟨239, true, (234151/500000)⟩, ⟨237, true, (336451/1000000)⟩, ⟨235, true, (22107/50000)⟩, ⟨234, true, (390259/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 89, [78, 20, 44], ⟨138, true, (352267/1000000)⟩⟩, ⟨.polynomial 62, [79, 77, 40], ⟨139, true, (409381/1000000)⟩⟩, ⟨.polynomial 63, [20, 77, 69], ⟨389, true, (171479/500000)⟩⟩, ⟨.polynomial 64, [74, 34, 72], ⟨148, true, (10741/31250)⟩⟩, ⟨.polynomial 65, [37, 21, 72], ⟨569, true, (332577/1000000)⟩⟩, ⟨.polynomial 66, [42, 73, 72], ⟨689, true, (39519/125000)⟩⟩, ⟨.polynomial 67, [21, 84, 56, 27, 61], ⟨36, true, (115519/1000000)⟩⟩, ⟨.polynomial 68, [48, 84, 12, 85, 8], ⟨236, true, (125963/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (125963/1000000)⟩, ⟨36, true, (115519/1000000)⟩, ⟨689, true, (39519/125000)⟩, ⟨569, true, (332577/1000000)⟩, ⟨148, true, (10741/31250)⟩, ⟨389, true, (171479/500000)⟩, ⟨139, true, (409381/1000000)⟩, ⟨138, true, (352267/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [21, 85, 24, 86, 9], ⟨346, true, (174249/1000000)⟩⟩, ⟨.polynomial 7, [21, 85, 9, 87, 62], ⟨356, true, (31899/200000)⟩⟩, ⟨.polynomial 70, [88, 7, 9, 86, 63], ⟨368, true, (49757/500000)⟩⟩, ⟨.polynomial 90, [22, 91, 20, 17, 75], ⟨245, true, (52937/250000)⟩⟩, ⟨.polynomial 71, [101, 25, 20, 53, 71], ⟨13, true, (230367/1000000)⟩⟩, ⟨.polynomial 72, [0, 84, 21, 55, 69], ⟨17, true, (160587/1000000)⟩⟩, ⟨.polynomial 13, [27, 84, 12, 88, 69], ⟨149, true, (69647/500000)⟩⟩, ⟨.polynomial 91, [20, 82, 53, 90, 45], ⟨378, true, (32503/200000)⟩⟩]
def state37 : List Endpoint := [⟨378, true, (32503/200000)⟩, ⟨149, true, (69647/500000)⟩, ⟨17, true, (160587/1000000)⟩, ⟨13, true, (230367/1000000)⟩, ⟨245, true, (52937/250000)⟩, ⟨368, true, (49757/500000)⟩, ⟨356, true, (31899/200000)⟩, ⟨346, true, (174249/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 92, [61, 87, 58, 52, 43], ⟨157, true, (131753/1000000)⟩⟩, ⟨.polynomial 16, [21, 84, 31, 92, 69], ⟨279, true, (44087/250000)⟩⟩, ⟨.polynomial 73, [14, 28, 17, 106, 97, 4, 74], ⟨78, true, (40123/200000)⟩⟩, ⟨.polynomial 93, [89, 29, 17, 106, 19, 5, 74], ⟨79, true, (78773/500000)⟩⟩, ⟨.polynomial 19, [98, 68, 97, 104, 62, 103, 80], ⟨167, true, (163257/1000000)⟩⟩, ⟨.polynomial 74, [32, 63, 103, 8, 108, 62, 76], ⟨27, true, (224173/1000000)⟩⟩, ⟨.polynomial 75, [103, 9, 107, 63, 65, 100, 76], ⟨26, true, (134627/1000000)⟩⟩, ⟨.polynomial 76, [11, 101, 63, 64, 106, 35, 79], ⟨256, true, (163953/1000000)⟩⟩]
def state38 : List Endpoint := [⟨256, true, (163953/1000000)⟩, ⟨26, true, (134627/1000000)⟩, ⟨27, true, (224173/1000000)⟩, ⟨167, true, (163257/1000000)⟩, ⟨79, true, (78773/500000)⟩, ⟨78, true, (40123/200000)⟩, ⟨279, true, (44087/250000)⟩, ⟨157, true, (131753/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨256, true, (163953/1000000)⟩, ⟨26, true, (134627/1000000)⟩, ⟨27, true, (224173/1000000)⟩, ⟨167, true, (163257/1000000)⟩, ⟨79, true, (78773/500000)⟩, ⟨78, true, (40123/200000)⟩, ⟨279, true, (44087/250000)⟩, ⟨157, true, (131753/1000000)⟩, ⟨378, true, (32503/200000)⟩, ⟨149, true, (69647/500000)⟩, ⟨17, true, (160587/1000000)⟩, ⟨13, true, (230367/1000000)⟩, ⟨245, true, (52937/250000)⟩, ⟨368, true, (49757/500000)⟩, ⟨356, true, (31899/200000)⟩, ⟨346, true, (174249/1000000)⟩, ⟨236, true, (125963/1000000)⟩, ⟨36, true, (115519/1000000)⟩, ⟨689, true, (39519/125000)⟩, ⟨569, true, (332577/1000000)⟩, ⟨148, true, (10741/31250)⟩, ⟨139, true, (409381/1000000)⟩, ⟨359, true, (101049/250000)⟩, ⟨259, true, (397049/1000000)⟩, ⟨248, true, (83371/250000)⟩, ⟨234, true, (390259/1000000)⟩, ⟨14, true, (171653/500000)⟩, ⟨45, true, (60483/200000)⟩, ⟨135, true, (88759/125000)⟩, ⟨134, true, (186919/250000)⟩, ⟨289, true, (718531/1000000)⟩, ⟨35, true, (88759/125000)⟩, ⟨347, true, (4967/20000)⟩, ⟨579, true, (25871/200000)⟩, ⟨468, true, (36871/250000)⟩, ⟨127, true, (33557/125000)⟩, ⟨467, true, (73913/500000)⟩, ⟨567, true, (55111/500000)⟩, ⟨67, true, (40709/250000)⟩, ⟨56, true, (77363/200000)⟩, ⟨457, true, (23283/200000)⟩, ⟨123, true, (23973/62500)⟩, ⟨137, true, (86483/250000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 31, 32, 33, 36, 37, 38, 39, 40, 41, 46, 52, 56, 57, 58, 59, 60, 65, 66, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 77, [12, 42, 40, 41, 72, 29, 46], ⟨247, true, (8593/40000)⟩⟩, ⟨.polynomial 78, [74, 43, 37, 42, 0, 69, 48], ⟨267, true, (62347/500000)⟩⟩, ⟨.polynomial 79, [2, 23, 21, 43, 25, 70, 48], ⟨269, true, (265453/1000000)⟩⟩, ⟨.polynomial 80, [64, 35, 24, 43, 25, 65, 49], ⟨479, true, (7761/62500)⟩⟩, ⟨.polynomial 81, [29, 11, 33, 76, 45, 44, 54], ⟨357, true, (189597/1000000)⟩⟩, ⟨.polynomial 82, [34, 79, 31, 18, 16, 39, 61], ⟨168, true, (41531/250000)⟩⟩, ⟨.polynomial 29, [8, 82, 78], ⟨25, true, (410173/1000000)⟩⟩, ⟨.polynomial 83, [8, 81, 78], ⟨28, true, (320627/1000000)⟩⟩]
def state39 : List Endpoint := [⟨28, true, (320627/1000000)⟩, ⟨25, true, (410173/1000000)⟩, ⟨168, true, (41531/250000)⟩, ⟨357, true, (189597/1000000)⟩, ⟨479, true, (7761/62500)⟩, ⟨269, true, (265453/1000000)⟩, ⟨267, true, (62347/500000)⟩, ⟨247, true, (8593/40000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 84, [25, 46, 75], ⟨37, true, (74271/200000)⟩⟩, ⟨.polynomial 30, [86, 19, 71], ⟨14, true, (346587/1000000)⟩⟩, ⟨.polynomial 31, [26, 83, 25], ⟨234, true, (98303/250000)⟩⟩, ⟨.polynomial 86, [27, 9, 78], ⟨237, true, (343657/1000000)⟩⟩, ⟨.polynomial 95, [11, 47, 74], ⟨124, true, (576281/1000000)⟩⟩, ⟨.polynomial 96, [84, 10, 61], ⟨689, false, (63099/125000)⟩⟩, ⟨.polynomial 36, [9, 79, 47], ⟨359, true, (25747/62500)⟩⟩, ⟨.polynomial 37, [83, 82, 18], ⟨137, true, (349257/1000000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (349257/1000000)⟩, ⟨359, true, (25747/62500)⟩, ⟨689, false, (63099/125000)⟩, ⟨124, true, (576281/1000000)⟩, ⟨237, true, (343657/1000000)⟩, ⟨234, true, (98303/250000)⟩, ⟨14, true, (346587/1000000)⟩, ⟨37, true, (74271/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [84, 29, 10], ⟨138, true, (179319/500000)⟩⟩, ⟨.polynomial 94, [25, 82, 75], ⟨389, true, (69703/200000)⟩⟩, ⟨.polynomial 41, [25, 55, 21], ⟨156, true, (25327/62500)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (98303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 91, 94, 21, 47, 32, 84], ⟨456, true, (151297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 35, 60, 38, 96, 42, 82], ⟨169, true, (233263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [76, 35, 96, 39, 12, 51, 42], ⟨146, true, (209379/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [76, 19, 27, 100, 15, 47, 53], ⟨278, true, (186183/500000)⟩⟩]
def state41 : List Endpoint := [⟨278, true, (186183/500000)⟩, ⟨146, true, (209379/500000)⟩, ⟨169, true, (233263/1000000)⟩, ⟨456, true, (151297/1000000)⟩, ⟨123, true, (98303/250000)⟩, ⟨156, true, (25327/62500)⟩, ⟨389, true, (69703/200000)⟩, ⟨138, true, (179319/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [77, 20, 28, 101, 98, 58, 42], ⟨678, true, (131889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [77, 83, 29, 30, 52, 89, 88], ⟨457, true, (29111/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 41, 99, 42, 19, 57, 53], ⟨56, true, (390721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 42, 100, 43, 29, 18, 104], ⟨67, true, (16893/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [79, 43, 101, 44, 100, 23, 2], ⟨567, true, (55797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [79, 91, 64, 28, 9, 76], ⟨137, false, (261717/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [79, 37, 65, 102, 103, 9, 7], ⟨467, true, (74723/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [80, 38, 66, 103, 55, 95, 51], ⟨478, true, (160571/1000000)⟩⟩]
def state42 : List Endpoint := [⟨478, true, (160571/1000000)⟩, ⟨467, true, (74723/500000)⟩, ⟨137, false, (261717/500000)⟩, ⟨567, true, (55797/500000)⟩, ⟨67, true, (16893/100000)⟩, ⟨56, true, (390721/1000000)⟩, ⟨457, true, (29111/250000)⟩, ⟨678, true, (131889/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨478, true, (160571/1000000)⟩, ⟨467, true, (74723/500000)⟩, ⟨137, false, (261717/500000)⟩, ⟨567, true, (55797/500000)⟩, ⟨67, true, (16893/100000)⟩, ⟨56, true, (390721/1000000)⟩, ⟨457, true, (29111/250000)⟩, ⟨678, true, (131889/1000000)⟩, ⟨278, true, (186183/500000)⟩, ⟨169, true, (233263/1000000)⟩, ⟨456, true, (151297/1000000)⟩, ⟨123, true, (98303/250000)⟩, ⟨156, true, (25327/62500)⟩, ⟨389, true, (69703/200000)⟩, ⟨138, true, (179319/500000)⟩, ⟨137, true, (349257/1000000)⟩, ⟨359, true, (25747/62500)⟩, ⟨689, false, (63099/125000)⟩, ⟨124, true, (576281/1000000)⟩, ⟨237, true, (343657/1000000)⟩, ⟨14, true, (346587/1000000)⟩, ⟨28, true, (320627/1000000)⟩, ⟨25, true, (410173/1000000)⟩, ⟨168, true, (41531/250000)⟩, ⟨357, true, (189597/1000000)⟩, ⟨269, true, (265453/1000000)⟩, ⟨267, true, (62347/500000)⟩, ⟨247, true, (8593/40000)⟩, ⟨256, true, (163953/1000000)⟩, ⟨167, true, (163257/1000000)⟩, ⟨279, true, (44087/250000)⟩, ⟨157, true, (131753/1000000)⟩, ⟨149, true, (69647/500000)⟩, ⟨13, true, (230367/1000000)⟩, ⟨356, true, (31899/200000)⟩, ⟨569, true, (332577/1000000)⟩, ⟨148, true, (10741/31250)⟩, ⟨135, true, (88759/125000)⟩, ⟨134, true, (186919/250000)⟩, ⟨289, true, (718531/1000000)⟩, ⟨35, true, (88759/125000)⟩, ⟨347, true, (4967/20000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 32, 35, 38, 39, 41, 43, 46, 51, 52, 60, 61, 62, 63, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,9, false⟩, [47, 57, 30, 8, 47], ⟨279, false, (397879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [47, 62, 16, 42, 34, 21], ⟨17, true, (20401/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 63, 17, 43, 13, 20], ⟨127, true, (54491/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [49, 64, 18, 44, 49], ⟨347, false, (43069/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [49, 16, 71, 38, 44, 37], ⟨36, true, (117797/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [7, 34, 71, 72, 16, 24], ⟨236, true, (130921/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 35, 72, 73, 44, 47], ⟨346, true, (88483/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 36, 73, 74, 75, 43, 7], ⟨468, true, (2991/20000)⟩⟩]
def state43 : List Endpoint := [⟨468, true, (2991/20000)⟩, ⟨346, true, (88483/500000)⟩, ⟨236, true, (130921/1000000)⟩, ⟨36, true, (117797/1000000)⟩, ⟨347, false, (43069/100000)⟩, ⟨127, true, (54491/200000)⟩, ⟨17, true, (20401/125000)⟩, ⟨279, false, (397879/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [51, 17, 73, 75, 45, 24], ⟨356, true, (32121/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [52, 18, 74, 76, 23, 22], ⟨368, true, (101221/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [53, 19, 75, 77, 56, 42], ⟨146, false, (603103/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 40, 12, 72, 73, 71, 46], ⟨579, true, (129943/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [54, 41, 15, 43, 81, 50, 5], ⟨347, true, (251753/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [30, 70, 71, 20, 38, 52], ⟨279, true, (181283/1000000)⟩⟩, ⟨.polynomial 46, [80, 17], ⟨35, true, (177861/250000)⟩⟩, ⟨.polynomial 47, [41, 73], ⟨289, true, (11321/15625)⟩⟩]
def state44 : List Endpoint := [⟨289, true, (11321/15625)⟩, ⟨35, true, (177861/250000)⟩, ⟨279, true, (181283/1000000)⟩, ⟨347, true, (251753/1000000)⟩, ⟨579, true, (129943/1000000)⟩, ⟨146, false, (603103/1000000)⟩, ⟨368, true, (101221/1000000)⟩, ⟨356, true, (32121/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 48, [82, 17], ⟨134, true, (46831/62500)⟩⟩, ⟨.polynomial 49, [83, 20], ⟨135, true, (177861/250000)⟩⟩, ⟨.polynomial 51, [13, 22, 84], ⟨37, true, (379727/1000000)⟩⟩, ⟨.polynomial 52, [95, 94, 25], ⟨45, true, (75611/250000)⟩⟩, ⟨.polynomial 53, [96, 18, 81], ⟨14, true, (43651/125000)⟩⟩, ⟨.polynomial 54, [15, 93, 14], ⟨234, true, (400887/1000000)⟩⟩, ⟨.polynomial 88, [16, 50, 13], ⟨235, true, (455479/1000000)⟩⟩, ⟨.polynomial 55, [17, 49, 89], ⟨237, true, (69723/200000)⟩⟩]
def state45 : List Endpoint := [⟨237, true, (69723/200000)⟩, ⟨235, true, (455479/1000000)⟩, ⟨234, true, (400887/1000000)⟩, ⟨14, true, (43651/125000)⟩, ⟨45, true, (75611/250000)⟩, ⟨37, true, (379727/1000000)⟩, ⟨135, true, (177861/250000)⟩, ⟨134, true, (46831/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 97, [51, 21, 85], ⟨124, true, (14507/25000)⟩⟩, ⟨.polynomial 57, [97, 95, 17], ⟨248, true, (6711/20000)⟩⟩, ⟨.polynomial 59, [97, 12, 14], ⟨259, true, (202113/500000)⟩⟩, ⟨.polynomial 61, [51, 91, 15], ⟨359, true, (20627/50000)⟩⟩, ⟨.polynomial 89, [95, 18, 51], ⟨138, true, (72069/200000)⟩⟩, ⟨.polynomial 62, [96, 94, 38], ⟨139, true, (419263/1000000)⟩⟩, ⟨.polynomial 64, [91, 30, 89], ⟨148, true, (346571/1000000)⟩⟩, ⟨.polynomial 65, [34, 19, 89], ⟨569, true, (334537/1000000)⟩⟩]
def state46 : List Endpoint := [⟨569, true, (334537/1000000)⟩, ⟨148, true, (346571/1000000)⟩, ⟨139, true, (419263/1000000)⟩, ⟨138, true, (72069/200000)⟩, ⟨359, true, (20627/50000)⟩, ⟨259, true, (202113/500000)⟩, ⟨248, true, (6711/20000)⟩, ⟨124, true, (14507/25000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨569, true, (334537/1000000)⟩, ⟨148, true, (346571/1000000)⟩, ⟨139, true, (419263/1000000)⟩, ⟨138, true, (72069/200000)⟩, ⟨359, true, (20627/50000)⟩, ⟨259, true, (202113/500000)⟩, ⟨248, true, (6711/20000)⟩, ⟨124, true, (14507/25000)⟩, ⟨237, true, (69723/200000)⟩, ⟨235, true, (455479/1000000)⟩, ⟨234, true, (400887/1000000)⟩, ⟨14, true, (43651/125000)⟩, ⟨45, true, (75611/250000)⟩, ⟨37, true, (379727/1000000)⟩, ⟨135, true, (177861/250000)⟩, ⟨134, true, (46831/62500)⟩, ⟨289, true, (11321/15625)⟩, ⟨35, true, (177861/250000)⟩, ⟨347, true, (251753/1000000)⟩, ⟨356, true, (32121/200000)⟩, ⟨468, true, (2991/20000)⟩, ⟨347, false, (43069/100000)⟩, ⟨279, false, (397879/1000000)⟩, ⟨467, true, (74723/500000)⟩, ⟨137, false, (261717/500000)⟩, ⟨567, true, (55797/500000)⟩, ⟨67, true, (16893/100000)⟩, ⟨56, true, (390721/1000000)⟩, ⟨457, true, (29111/250000)⟩, ⟨678, true, (131889/1000000)⟩, ⟨278, true, (186183/500000)⟩, ⟨456, true, (151297/1000000)⟩, ⟨123, true, (98303/250000)⟩, ⟨389, true, (69703/200000)⟩, ⟨137, true, (349257/1000000)⟩, ⟨689, false, (63099/125000)⟩, ⟨28, true, (320627/1000000)⟩, ⟨25, true, (410173/1000000)⟩, ⟨357, true, (189597/1000000)⟩, ⟨269, true, (265453/1000000)⟩, ⟨247, true, (8593/40000)⟩, ⟨13, true, (230367/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 24, 28, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 49, 53, 54, 56, 57, 59, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [29, 58, 57], ⟨689, true, (317889/1000000)⟩⟩, ⟨.polynomial 67, [18, 68, 42, 20, 46], ⟨36, true, (29559/250000)⟩⟩, ⟨.polynomial 68, [34, 68, 10, 69, 26], ⟨236, true, (65901/500000)⟩⟩, ⟨.polynomial 69, [18, 69, 21, 70, 27], ⟨346, true, (177859/1000000)⟩⟩, ⟨.polynomial 7, [18, 69, 8, 71, 47], ⟨356, true, (80443/500000)⟩⟩, ⟨.polynomial 70, [72, 38, 8, 70, 48], ⟨368, true, (20293/200000)⟩⟩, ⟨.polynomial 90, [43, 75, 18, 15, 60], ⟨245, true, (10891/50000)⟩⟩, ⟨.polynomial 71, [84, 22, 18, 39, 56], ⟨13, true, (236987/1000000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (236987/1000000)⟩, ⟨245, true, (10891/50000)⟩, ⟨368, true, (20293/200000)⟩, ⟨356, true, (80443/500000)⟩, ⟨346, true, (177859/1000000)⟩, ⟨236, true, (65901/500000)⟩, ⟨36, true, (29559/250000)⟩, ⟨689, true, (317889/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 72, [0, 69, 19, 42, 54], ⟨17, true, (82481/500000)⟩⟩, ⟨.polynomial 11, [41, 70, 16, 43, 55], ⟨127, true, (54811/200000)⟩⟩, ⟨.polynomial 91, [18, 67, 40, 74, 32], ⟨378, true, (168521/1000000)⟩⟩, ⟨.polynomial 92, [49, 72, 45, 39, 32], ⟨157, true, (135367/1000000)⟩⟩, ⟨.polynomial 98, [51, 69, 28, 70, 47], ⟨279, true, (182391/1000000)⟩⟩, ⟨.polynomial 73, [14, 26, 16, 89, 81, 4, 59], ⟨78, true, (646/3125)⟩⟩, ⟨.polynomial 93, [74, 27, 16, 89, 18, 5, 59], ⟨79, true, (163161/1000000)⟩⟩, ⟨.polynomial 19, [82, 55, 81, 22, 49, 87, 65], ⟨167, true, (20723/125000)⟩⟩]
def state48 : List Endpoint := [⟨167, true, (20723/125000)⟩, ⟨79, true, (163161/1000000)⟩, ⟨78, true, (646/3125)⟩, ⟨279, true, (182391/1000000)⟩, ⟨157, true, (135367/1000000)⟩, ⟨378, true, (168521/1000000)⟩, ⟨127, true, (54811/200000)⟩, ⟨17, true, (82481/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 74, [53, 50, 87, 8, 91, 48, 61], ⟨27, true, (723/3125)⟩⟩, ⟨.polynomial 75, [87, 9, 90, 49, 53, 84, 61], ⟨26, true, (68857/500000)⟩⟩, ⟨.polynomial 76, [11, 85, 49, 50, 90, 32, 64], ⟨256, true, (3343/20000)⟩⟩, ⟨.polynomial 77, [12, 53, 47, 51, 90, 34, 64], ⟨247, true, (43907/200000)⟩⟩, ⟨.polynomial 78, [92, 54, 43, 52, 0, 87, 66], ⟨267, true, (127913/1000000)⟩⟩, ⟨.polynomial 79, [2, 23, 21, 53, 26, 88, 66], ⟨269, true, (274171/1000000)⟩⟩, ⟨.polynomial 80, [82, 40, 24, 50, 26, 83, 67], ⟨479, true, (3169/25000)⟩⟩, ⟨.polynomial 81, [33, 11, 38, 94, 55, 51, 72], ⟨357, true, (19433/100000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (19433/100000)⟩, ⟨479, true, (3169/25000)⟩, ⟨269, true, (274171/1000000)⟩, ⟨267, true, (127913/1000000)⟩, ⟨247, true, (43907/200000)⟩, ⟨256, true, (3343/20000)⟩, ⟨26, true, (68857/500000)⟩, ⟨27, true, (723/3125)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 82, [39, 97, 35, 18, 16, 44, 79], ⟨168, true, (84803/500000)⟩⟩, ⟨.polynomial 29, [8, 100, 96], ⟨25, true, (5217/12500)⟩⟩, ⟨.polynomial 83, [8, 99, 96], ⟨28, true, (161857/500000)⟩⟩, ⟨.polynomial 84, [25, 53, 93], ⟨37, true, (190083/500000)⟩⟩, ⟨.polynomial 30, [104, 19, 89], ⟨14, true, (175481/500000)⟩⟩, ⟨.polynomial 31, [26, 101, 25], ⟨234, true, (402661/1000000)⟩⟩, ⟨.polynomial 86, [27, 9, 96], ⟨237, true, (70543/200000)⟩⟩, ⟨.polynomial 95, [11, 21, 92], ⟨124, true, (58659/100000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (58659/100000)⟩, ⟨237, true, (70543/200000)⟩, ⟨234, true, (402661/1000000)⟩, ⟨14, true, (175481/500000)⟩, ⟨37, true, (190083/500000)⟩, ⟨28, true, (161857/500000)⟩, ⟨25, true, (5217/12500)⟩, ⟨168, true, (84803/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 96, [102, 10, 79], ⟨689, false, (248037/500000)⟩⟩, ⟨.polynomial 99, [79, 29, 100], ⟨146, false, (75261/125000)⟩⟩, ⟨.polynomial 37, [101, 100, 18], ⟨137, true, (43973/125000)⟩⟩, ⟨.polynomial 38, [102, 29, 10], ⟨138, true, (364071/1000000)⟩⟩, ⟨.polynomial 94, [25, 100, 93], ⟨389, true, (354521/1000000)⟩⟩, ⟨.polynomial 41, [25, 62, 21], ⟨156, true, (82549/200000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (402661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [95, 109, 112, 21, 51, 32, 102], ⟨456, true, (152381/1000000)⟩⟩]
def state51 : List Endpoint := [⟨456, true, (152381/1000000)⟩, ⟨123, true, (402661/1000000)⟩, ⟨156, true, (82549/200000)⟩, ⟨389, true, (354521/1000000)⟩, ⟨138, true, (364071/1000000)⟩, ⟨137, true, (43973/125000)⟩, ⟨146, false, (75261/125000)⟩, ⟨689, false, (248037/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨456, true, (152381/1000000)⟩, ⟨123, true, (402661/1000000)⟩, ⟨156, true, (82549/200000)⟩, ⟨389, true, (354521/1000000)⟩, ⟨138, true, (364071/1000000)⟩, ⟨137, true, (43973/125000)⟩, ⟨146, false, (75261/125000)⟩, ⟨689, false, (248037/500000)⟩, ⟨124, true, (58659/100000)⟩, ⟨237, true, (70543/200000)⟩, ⟨14, true, (175481/500000)⟩, ⟨37, true, (190083/500000)⟩, ⟨28, true, (161857/500000)⟩, ⟨25, true, (5217/12500)⟩, ⟨168, true, (84803/500000)⟩, ⟨357, true, (19433/100000)⟩, ⟨479, true, (3169/25000)⟩, ⟨269, true, (274171/1000000)⟩, ⟨267, true, (127913/1000000)⟩, ⟨247, true, (43907/200000)⟩, ⟨256, true, (3343/20000)⟩, ⟨27, true, (723/3125)⟩, ⟨167, true, (20723/125000)⟩, ⟨79, true, (163161/1000000)⟩, ⟨78, true, (646/3125)⟩, ⟨279, true, (182391/1000000)⟩, ⟨157, true, (135367/1000000)⟩, ⟨127, true, (54811/200000)⟩, ⟨13, true, (236987/1000000)⟩, ⟨368, true, (20293/200000)⟩, ⟨356, true, (80443/500000)⟩, ⟨346, true, (177859/1000000)⟩, ⟨236, true, (65901/500000)⟩, ⟨36, true, (29559/250000)⟩, ⟨689, true, (317889/1000000)⟩, ⟨569, true, (334537/1000000)⟩, ⟨148, true, (346571/1000000)⟩, ⟨139, true, (419263/1000000)⟩, ⟨248, true, (6711/20000)⟩, ⟨45, true, (75611/250000)⟩, ⟨135, true, (177861/250000)⟩, ⟨134, true, (46831/62500)⟩, ⟨289, true, (11321/15625)⟩, ⟨35, true, (177861/250000)⟩, ⟨347, true, (251753/1000000)⟩, ⟨468, true, (2991/20000)⟩, ⟨56, true, (390721/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨89, false, (207679233001/250000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 52, 54, 55, 56, 57, 58, 60, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 30, 46, 33, 79, 37, 65], ⟨169, true, (3736/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 30, 79, 34, 11, 42, 37], ⟨146, true, (52713/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [59, 18, 25, 83, 14, 40, 44], ⟨278, true, (46961/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [60, 19, 26, 84, 81, 48, 37], ⟨678, true, (26591/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [60, 66, 27, 28, 43, 72, 71], ⟨457, true, (116447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 36, 82, 37, 18, 48, 44], ⟨56, true, (196767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 37, 83, 38, 27, 17, 87], ⟨67, true, (34587/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 38, 84, 39, 83, 22, 2], ⟨567, true, (112493/1000000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (112493/1000000)⟩, ⟨67, true, (34587/200000)⟩, ⟨56, true, (196767/500000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨678, true, (26591/200000)⟩, ⟨278, true, (46961/125000)⟩, ⟨146, true, (52713/125000)⟩, ⟨169, true, (3736/15625)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 74, 35, 27, 9, 59], ⟨137, false, (517721/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [62, 35, 36, 85, 86, 9, 7], ⟨467, true, (150549/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [63, 36, 37, 86, 48, 78, 46], ⟨478, true, (40577/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,9, false⟩, [63, 73, 36, 8, 63], ⟨279, false, (394557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [63, 78, 17, 56, 40, 22], ⟨17, true, (166679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [64, 79, 18, 57, 14, 21], ⟨127, true, (69821/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [65, 80, 19, 58, 65], ⟨347, false, (428163/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [65, 17, 87, 45, 58, 43], ⟨36, true, (119531/1000000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (119531/1000000)⟩, ⟨347, false, (428163/1000000)⟩, ⟨127, true, (69821/250000)⟩, ⟨17, true, (166679/1000000)⟩, ⟨279, false, (394557/1000000)⟩, ⟨478, true, (40577/250000)⟩, ⟨467, true, (150549/1000000)⟩, ⟨137, false, (517721/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [7, 38, 87, 88, 17, 25], ⟨236, true, (13569/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 39, 88, 89, 58, 61], ⟨346, true, (179821/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 40, 89, 90, 58, 33], ⟨356, true, (162707/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 41, 90, 91, 92, 55, 8], ⟨468, true, (150999/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [68, 19, 90, 92, 24, 23], ⟨368, true, (51429/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 43, 11, 87, 88, 86, 56], ⟨579, true, (32577/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [69, 44, 14, 48, 96, 63, 4], ⟨347, true, (126947/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [30, 85, 86, 19, 40, 65], ⟨279, true, (187231/1000000)⟩⟩]
def state54 : List Endpoint := [⟨279, true, (187231/1000000)⟩, ⟨347, true, (126947/500000)⟩, ⟨579, true, (32577/250000)⟩, ⟨368, true, (51429/500000)⟩, ⟨468, true, (150999/1000000)⟩, ⟨356, true, (162707/1000000)⟩, ⟨346, true, (179821/1000000)⟩, ⟨236, true, (13569/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨279, true, (187231/1000000)⟩, ⟨347, true, (126947/500000)⟩, ⟨579, true, (32577/250000)⟩, ⟨368, true, (51429/500000)⟩, ⟨468, true, (150999/1000000)⟩, ⟨356, true, (162707/1000000)⟩, ⟨346, true, (179821/1000000)⟩, ⟨236, true, (13569/100000)⟩, ⟨36, true, (119531/1000000)⟩, ⟨347, false, (428163/1000000)⟩, ⟨127, true, (69821/250000)⟩, ⟨17, true, (166679/1000000)⟩, ⟨279, false, (394557/1000000)⟩, ⟨478, true, (40577/250000)⟩, ⟨467, true, (150549/1000000)⟩, ⟨137, false, (517721/1000000)⟩, ⟨567, true, (112493/1000000)⟩, ⟨67, true, (34587/200000)⟩, ⟨56, true, (196767/500000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨678, true, (26591/200000)⟩, ⟨278, true, (46961/125000)⟩, ⟨169, true, (3736/15625)⟩, ⟨456, true, (152381/1000000)⟩, ⟨123, true, (402661/1000000)⟩, ⟨389, true, (354521/1000000)⟩, ⟨137, true, (43973/125000)⟩, ⟨689, false, (248037/500000)⟩, ⟨28, true, (161857/500000)⟩, ⟨25, true, (5217/12500)⟩, ⟨168, true, (84803/500000)⟩, ⟨357, true, (19433/100000)⟩, ⟨269, true, (274171/1000000)⟩, ⟨267, true, (127913/1000000)⟩, ⟨247, true, (43907/200000)⟩, ⟨256, true, (3343/20000)⟩, ⟨13, true, (236987/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 31, 36, 37, 38, 39, 41, 42, 43, 44, 52, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 46, [60, 16], ⟨35, true, (712343/1000000)⟩⟩, ⟨.polynomial 47, [34, 53], ⟨289, true, (727763/1000000)⟩⟩, ⟨.polynomial 48, [62, 16], ⟨134, true, (750399/1000000)⟩⟩, ⟨.polynomial 49, [63, 19], ⟨135, true, (712343/1000000)⟩⟩, ⟨.polynomial 51, [12, 21, 64], ⟨37, true, (192733/500000)⟩⟩, ⟨.polynomial 52, [75, 74, 24], ⟨45, true, (302447/1000000)⟩⟩, ⟨.polynomial 53, [76, 17, 61], ⟨14, true, (352679/1000000)⟩⟩, ⟨.polynomial 54, [14, 73, 13], ⟨234, true, (408511/1000000)⟩⟩]
def state55 : List Endpoint := [⟨234, true, (408511/1000000)⟩, ⟨14, true, (352679/1000000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨37, true, (192733/500000)⟩, ⟨135, true, (712343/1000000)⟩, ⟨134, true, (750399/1000000)⟩, ⟨289, true, (727763/1000000)⟩, ⟨35, true, (712343/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 88, [15, 43, 13], ⟨235, true, (465547/1000000)⟩⟩, ⟨.polynomial 55, [16, 42, 69], ⟨237, true, (356603/1000000)⟩⟩, ⟨.polynomial 97, [44, 20, 65], ⟨124, true, (591819/1000000)⟩⟩, ⟨.polynomial 57, [77, 75, 15], ⟨248, true, (336999/1000000)⟩⟩, ⟨.polynomial 59, [77, 12, 14], ⟨259, true, (410539/1000000)⟩⟩, ⟨.polynomial 61, [44, 71, 15], ⟨359, true, (208819/500000)⟩⟩, ⟨.polynomial 89, [75, 17, 44], ⟨138, true, (45683/125000)⟩⟩, ⟨.polynomial 62, [76, 74, 37], ⟨139, true, (26569/62500)⟩⟩]
def state56 : List Endpoint := [⟨139, true, (26569/62500)⟩, ⟨138, true, (45683/125000)⟩, ⟨359, true, (208819/500000)⟩, ⟨259, true, (410539/1000000)⟩, ⟨248, true, (336999/1000000)⟩, ⟨124, true, (591819/1000000)⟩, ⟨237, true, (356603/1000000)⟩, ⟨235, true, (465547/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 64, [71, 29, 69], ⟨148, true, (87077/250000)⟩⟩, ⟨.polynomial 65, [33, 19, 69], ⟨569, true, (335801/1000000)⟩⟩, ⟨.polynomial 66, [38, 70, 69], ⟨689, true, (63791/200000)⟩⟩, ⟨.polynomial 67, [18, 80, 55, 24, 59], ⟨36, true, (120121/1000000)⟩⟩, ⟨.polynomial 68, [44, 80, 10, 81, 35], ⟨236, true, (136389/1000000)⟩⟩, ⟨.polynomial 69, [18, 81, 22, 82, 36], ⟨346, true, (45101/250000)⟩⟩, ⟨.polynomial 100, [18, 82, 53, 83, 37], ⟨356, true, (40717/250000)⟩⟩, ⟨.polynomial 70, [84, 48, 8, 82, 61], ⟨368, true, (51529/500000)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (51529/500000)⟩, ⟨356, true, (40717/250000)⟩, ⟨346, true, (45101/250000)⟩, ⟨236, true, (136389/1000000)⟩, ⟨36, true, (120121/1000000)⟩, ⟨689, true, (63791/200000)⟩, ⟨569, true, (335801/1000000)⟩, ⟨148, true, (87077/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 90, [53, 87, 18, 15, 72], ⟨245, true, (111181/500000)⟩⟩, ⟨.polynomial 71, [96, 22, 18, 49, 69], ⟨13, true, (121241/500000)⟩⟩, ⟨.polynomial 72, [0, 81, 19, 52, 67], ⟨17, true, (167957/1000000)⟩⟩, ⟨.polynomial 11, [51, 82, 16, 53, 68], ⟨127, true, (281391/1000000)⟩⟩, ⟨.polynomial 91, [18, 79, 49, 86, 40], ⟨378, true, (86303/500000)⟩⟩, ⟨.polynomial 92, [60, 84, 55, 48, 38], ⟨157, true, (34471/250000)⟩⟩, ⟨.polynomial 98, [62, 81, 28, 82, 57], ⟨279, true, (93917/500000)⟩⟩, ⟨.polynomial 93, [85, 26, 15, 100, 17, 4, 71], ⟨79, true, (20849/125000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (20849/125000)⟩, ⟨279, true, (93917/500000)⟩, ⟨157, true, (34471/250000)⟩, ⟨378, true, (86303/500000)⟩, ⟨127, true, (281391/1000000)⟩, ⟨17, true, (167957/1000000)⟩, ⟨13, true, (121241/500000)⟩, ⟨245, true, (111181/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 19, [93, 66, 92, 21, 58, 98, 77], ⟨167, true, (21063/125000)⟩⟩, ⟨.polynomial 74, [62, 59, 98, 7, 102, 57, 73], ⟨27, true, (237039/1000000)⟩⟩, ⟨.polynomial 75, [98, 8, 101, 58, 62, 95, 73], ⟨26, true, (5613/40000)⟩⟩, ⟨.polynomial 76, [10, 96, 58, 59, 101, 31, 76], ⟨256, true, (169867/1000000)⟩⟩, ⟨.polynomial 77, [11, 62, 55, 60, 101, 33, 76], ⟨247, true, (223377/1000000)⟩⟩, ⟨.polynomial 78, [103, 63, 51, 61, 0, 98, 78], ⟨267, true, (65359/500000)⟩⟩, ⟨.polynomial 79, [2, 22, 20, 62, 25, 99, 78], ⟨269, true, (281493/1000000)⟩⟩, ⟨.polynomial 80, [93, 40, 23, 58, 25, 94, 79], ⟨479, true, (128313/1000000)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (128313/1000000)⟩, ⟨269, true, (281493/1000000)⟩, ⟨267, true, (65359/500000)⟩, ⟨247, true, (223377/1000000)⟩, ⟨256, true, (169867/1000000)⟩, ⟨26, true, (5613/40000)⟩, ⟨27, true, (237039/1000000)⟩, ⟨167, true, (21063/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨479, true, (128313/1000000)⟩, ⟨269, true, (281493/1000000)⟩, ⟨267, true, (65359/500000)⟩, ⟨247, true, (223377/1000000)⟩, ⟨256, true, (169867/1000000)⟩, ⟨26, true, (5613/40000)⟩, ⟨27, true, (237039/1000000)⟩, ⟨167, true, (21063/125000)⟩, ⟨79, true, (20849/125000)⟩, ⟨279, true, (93917/500000)⟩, ⟨157, true, (34471/250000)⟩, ⟨378, true, (86303/500000)⟩, ⟨127, true, (281391/1000000)⟩, ⟨17, true, (167957/1000000)⟩, ⟨13, true, (121241/500000)⟩, ⟨245, true, (111181/500000)⟩, ⟨368, true, (51529/500000)⟩, ⟨356, true, (40717/250000)⟩, ⟨346, true, (45101/250000)⟩, ⟨236, true, (136389/1000000)⟩, ⟨36, true, (120121/1000000)⟩, ⟨689, true, (63791/200000)⟩, ⟨569, true, (335801/1000000)⟩, ⟨148, true, (87077/250000)⟩, ⟨139, true, (26569/62500)⟩, ⟨248, true, (336999/1000000)⟩, ⟨234, true, (408511/1000000)⟩, ⟨14, true, (352679/1000000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨135, true, (712343/1000000)⟩, ⟨134, true, (750399/1000000)⟩, ⟨289, true, (727763/1000000)⟩, ⟨35, true, (712343/1000000)⟩, ⟨347, true, (126947/500000)⟩, ⟨468, true, (150999/1000000)⟩, ⟨567, true, (112493/1000000)⟩, ⟨67, true, (34587/200000)⟩, ⟨56, true, (196767/500000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨123, true, (402661/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 32, 33, 34, 36, 37, 38, 39, 41, 44, 56, 57, 58, 59, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 81, [26, 10, 30, 68, 39, 38, 47], ⟨357, true, (198067/1000000)⟩⟩, ⟨.polynomial 82, [31, 71, 28, 17, 15, 35, 53], ⟨168, true, (21531/125000)⟩⟩, ⟨.polynomial 29, [8, 74, 70], ⟨25, true, (423039/1000000)⟩⟩, ⟨.polynomial 83, [8, 73, 70], ⟨28, true, (13053/40000)⟩⟩, ⟨.polynomial 84, [24, 40, 67], ⟨37, true, (48257/125000)⟩⟩, ⟨.polynomial 30, [78, 18, 63], ⟨14, true, (353957/1000000)⟩⟩, ⟨.polynomial 31, [25, 75, 24], ⟨234, true, (409793/1000000)⟩⟩, ⟨.polynomial 86, [26, 9, 70], ⟨237, true, (360107/1000000)⟩⟩]
def state60 : List Endpoint := [⟨237, true, (360107/1000000)⟩, ⟨234, true, (409793/1000000)⟩, ⟨14, true, (353957/1000000)⟩, ⟨37, true, (48257/125000)⟩, ⟨28, true, (13053/40000)⟩, ⟨25, true, (423039/1000000)⟩, ⟨168, true, (21531/125000)⟩, ⟨357, true, (198067/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 95, [11, 20, 66], ⟨124, true, (74721/125000)⟩⟩, ⟨.polynomial 96, [76, 10, 54], ⟨689, false, (30547/62500)⟩⟩, ⟨.polynomial 99, [54, 28, 74], ⟨146, false, (599543/1000000)⟩⟩, ⟨.polynomial 37, [75, 74, 18], ⟨137, true, (44313/125000)⟩⟩, ⟨.polynomial 38, [76, 28, 10], ⟨138, true, (184153/500000)⟩⟩, ⟨.polynomial 94, [24, 74, 67], ⟨389, true, (179303/500000)⟩⟩, ⟨.polynomial 41, [24, 49, 21], ⟨156, true, (418881/1000000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (409793/1000000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (409793/1000000)⟩, ⟨156, true, (418881/1000000)⟩, ⟨389, true, (179303/500000)⟩, ⟨138, true, (184153/500000)⟩, ⟨137, true, (44313/125000)⟩, ⟨146, false, (599543/1000000)⟩, ⟨689, false, (30547/62500)⟩, ⟨124, true, (74721/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 83, 86, 21, 44, 31, 76], ⟨456, true, (38297/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 34, 54, 37, 88, 41, 74], ⟨169, true, (242791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 34, 88, 38, 12, 48, 41], ⟨146, true, (84719/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [68, 19, 27, 92, 15, 44, 50], ⟨278, true, (189087/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [69, 20, 28, 93, 90, 54, 41], ⟨678, true, (133679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 39, 90, 40, 18, 53, 49], ⟨56, true, (197859/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [70, 40, 91, 41, 28, 17, 95], ⟨67, true, (175933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [71, 41, 92, 42, 91, 22, 61], ⟨567, true, (56601/500000)⟩⟩]
def state62 : List Endpoint := [⟨567, true, (56601/500000)⟩, ⟨67, true, (175933/1000000)⟩, ⟨56, true, (197859/500000)⟩, ⟨678, true, (133679/1000000)⟩, ⟨278, true, (189087/500000)⟩, ⟨146, true, (84719/200000)⟩, ⟨169, true, (242791/1000000)⟩, ⟨456, true, (38297/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [71, 82, 36, 27, 8, 68], ⟨137, false, (256561/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [71, 35, 37, 93, 94, 8, 6], ⟨467, true, (151579/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [72, 36, 38, 94, 51, 86, 49], ⟨478, true, (81751/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,9, false⟩, [72, 81, 36, 7, 72], ⟨279, false, (392071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [72, 86, 16, 61, 42, 22], ⟨17, true, (6783/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [73, 87, 17, 62, 13, 20], ⟨127, true, (286411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [74, 88, 18, 63, 74], ⟨347, false, (425443/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [74, 16, 95, 48, 63, 45], ⟨36, true, (121191/1000000)⟩⟩]
def state63 : List Endpoint := [⟨36, true, (121191/1000000)⟩, ⟨347, false, (425443/1000000)⟩, ⟨127, true, (286411/1000000)⟩, ⟨17, true, (6783/40000)⟩, ⟨279, false, (392071/1000000)⟩, ⟨478, true, (81751/500000)⟩, ⟨467, true, (151579/1000000)⟩, ⟨137, false, (256561/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [7, 39, 95, 96, 16, 24], ⟨236, true, (139539/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 40, 96, 97, 63, 66], ⟨346, true, (182021/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 41, 97, 98, 63, 33], ⟨356, true, (33001/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 42, 98, 99, 100, 58, 8], ⟨468, true, (3041/20000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [77, 18, 98, 100, 23, 22], ⟨368, true, (104049/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 44, 11, 95, 96, 94, 59], ⟨579, true, (65331/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [78, 45, 14, 48, 104, 68, 4], ⟨347, true, (15971/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [29, 93, 94, 18, 40, 70], ⟨279, true, (192041/1000000)⟩⟩]
def state64 : List Endpoint := [⟨279, true, (192041/1000000)⟩, ⟨347, true, (15971/62500)⟩, ⟨579, true, (65331/500000)⟩, ⟨368, true, (104049/1000000)⟩, ⟨468, true, (3041/20000)⟩, ⟨356, true, (33001/200000)⟩, ⟨346, true, (182021/1000000)⟩, ⟨236, true, (139539/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨279, true, (192041/1000000)⟩, ⟨347, true, (15971/62500)⟩, ⟨579, true, (65331/500000)⟩, ⟨368, true, (104049/1000000)⟩, ⟨468, true, (3041/20000)⟩, ⟨356, true, (33001/200000)⟩, ⟨346, true, (182021/1000000)⟩, ⟨236, true, (139539/1000000)⟩, ⟨36, true, (121191/1000000)⟩, ⟨347, false, (425443/1000000)⟩, ⟨127, true, (286411/1000000)⟩, ⟨17, true, (6783/40000)⟩, ⟨279, false, (392071/1000000)⟩, ⟨478, true, (81751/500000)⟩, ⟨467, true, (151579/1000000)⟩, ⟨137, false, (256561/500000)⟩, ⟨567, true, (56601/500000)⟩, ⟨67, true, (175933/1000000)⟩, ⟨56, true, (197859/500000)⟩, ⟨678, true, (133679/1000000)⟩, ⟨278, true, (189087/500000)⟩, ⟨169, true, (242791/1000000)⟩, ⟨456, true, (38297/250000)⟩, ⟨123, true, (409793/1000000)⟩, ⟨389, true, (179303/500000)⟩, ⟨137, true, (44313/125000)⟩, ⟨689, false, (30547/62500)⟩, ⟨28, true, (13053/40000)⟩, ⟨25, true, (423039/1000000)⟩, ⟨168, true, (21531/125000)⟩, ⟨357, true, (198067/1000000)⟩, ⟨269, true, (281493/1000000)⟩, ⟨267, true, (65359/500000)⟩, ⟨247, true, (223377/1000000)⟩, ⟨256, true, (169867/1000000)⟩, ⟨13, true, (121241/500000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 30, 36, 37, 38, 39, 41, 42, 43, 44, 54, 68, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [61, 16], ⟨35, true, (178263/250000)⟩⟩, ⟨.polynomial 47, [33, 54], ⟨289, true, (91321/125000)⟩⟩, ⟨.polynomial 48, [63, 16], ⟨134, true, (751429/1000000)⟩⟩, ⟨.polynomial 49, [64, 19], ⟨135, true, (178263/250000)⟩⟩, ⟨.polynomial 51, [12, 21, 65], ⟨37, true, (97531/250000)⟩⟩, ⟨.polynomial 53, [76, 16, 61], ⟨14, true, (14223/40000)⟩⟩, ⟨.polynomial 54, [13, 73, 12], ⟨234, true, (2591/6250)⟩⟩, ⟨.polynomial 88, [14, 41, 12], ⟨235, true, (474411/1000000)⟩⟩]
def state65 : List Endpoint := [⟨235, true, (474411/1000000)⟩, ⟨234, true, (2591/6250)⟩, ⟨14, true, (14223/40000)⟩, ⟨37, true, (97531/250000)⟩, ⟨135, true, (178263/250000)⟩, ⟨134, true, (751429/1000000)⟩, ⟨289, true, (91321/125000)⟩, ⟨35, true, (178263/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 55, [15, 40, 69], ⟨237, true, (363257/1000000)⟩⟩, ⟨.polynomial 97, [42, 19, 65], ⟨124, true, (150697/250000)⟩⟩, ⟨.polynomial 57, [77, 75, 14], ⟨248, true, (6761/20000)⟩⟩, ⟨.polynomial 59, [77, 11, 13], ⟨259, true, (415703/1000000)⟩⟩, ⟨.polynomial 61, [42, 71, 14], ⟨359, true, (421729/1000000)⟩⟩, ⟨.polynomial 89, [75, 16, 42], ⟨138, true, (369297/1000000)⟩⟩, ⟨.polynomial 62, [76, 74, 35], ⟨139, true, (428791/1000000)⟩⟩, ⟨.polynomial 64, [71, 28, 69], ⟨148, true, (174751/500000)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (174751/500000)⟩, ⟨139, true, (428791/1000000)⟩, ⟨138, true, (369297/1000000)⟩, ⟨359, true, (421729/1000000)⟩, ⟨259, true, (415703/1000000)⟩, ⟨248, true, (6761/20000)⟩, ⟨124, true, (150697/250000)⟩, ⟨237, true, (363257/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 65, [32, 18, 69], ⟨569, true, (10527/31250)⟩⟩, ⟨.polynomial 66, [36, 70, 69], ⟨689, true, (319679/1000000)⟩⟩, ⟨.polynomial 67, [17, 80, 53, 23, 59], ⟨36, true, (6093/50000)⟩⟩, ⟨.polynomial 68, [42, 80, 10, 81, 34], ⟨236, true, (14011/100000)⟩⟩, ⟨.polynomial 69, [17, 81, 21, 82, 35], ⟨346, true, (36501/200000)⟩⟩, ⟨.polynomial 100, [17, 82, 51, 83, 36], ⟨356, true, (82567/500000)⟩⟩, ⟨.polynomial 70, [84, 46, 8, 82, 61], ⟨368, true, (104191/1000000)⟩⟩, ⟨.polynomial 90, [51, 87, 59, 15, 72], ⟨245, true, (28283/125000)⟩⟩]
def state67 : List Endpoint := [⟨245, true, (28283/125000)⟩, ⟨368, true, (104191/1000000)⟩, ⟨356, true, (82567/500000)⟩, ⟨346, true, (36501/200000)⟩, ⟨236, true, (14011/100000)⟩, ⟨36, true, (6093/50000)⟩, ⟨689, true, (319679/1000000)⟩, ⟨569, true, (10527/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 71, [96, 21, 18, 47, 69], ⟨13, true, (24683/100000)⟩⟩, ⟨.polynomial 72, [0, 81, 19, 50, 67], ⟨17, true, (34139/200000)⟩⟩, ⟨.polynomial 11, [49, 82, 16, 51, 68], ⟨127, true, (5769/20000)⟩⟩, ⟨.polynomial 91, [18, 79, 47, 86, 39], ⟨378, true, (43967/250000)⟩⟩, ⟨.polynomial 92, [58, 84, 53, 65, 37], ⟨157, true, (140327/1000000)⟩⟩, ⟨.polynomial 98, [60, 81, 27, 82, 55], ⟨279, true, (7703/40000)⟩⟩, ⟨.polynomial 93, [85, 25, 15, 100, 17, 4, 71], ⟨79, true, (169793/1000000)⟩⟩, ⟨.polynomial 19, [93, 64, 92, 21, 56, 98, 77], ⟨167, true, (42761/250000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (42761/250000)⟩, ⟨79, true, (169793/1000000)⟩, ⟨279, true, (7703/40000)⟩, ⟨157, true, (140327/1000000)⟩, ⟨378, true, (43967/250000)⟩, ⟨127, true, (5769/20000)⟩, ⟨17, true, (34139/200000)⟩, ⟨13, true, (24683/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 74, [60, 57, 98, 7, 102, 55, 73], ⟨27, true, (241871/1000000)⟩⟩, ⟨.polynomial 75, [98, 8, 101, 56, 60, 95, 73], ⟨26, true, (71183/500000)⟩⟩, ⟨.polynomial 76, [10, 96, 56, 57, 101, 30, 76], ⟨256, true, (85991/500000)⟩⟩, ⟨.polynomial 77, [11, 60, 72, 58, 101, 32, 76], ⟨247, true, (113359/500000)⟩⟩, ⟨.polynomial 78, [103, 61, 50, 59, 0, 98, 78], ⟨267, true, (133077/1000000)⟩⟩, ⟨.polynomial 79, [2, 22, 20, 60, 25, 99, 78], ⟨269, true, (71761/250000)⟩⟩, ⟨.polynomial 80, [93, 39, 23, 75, 25, 94, 79], ⟨479, true, (16177/125000)⟩⟩, ⟨.polynomial 81, [32, 10, 36, 105, 62, 76, 84], ⟨357, true, (100621/500000)⟩⟩]
def state69 : List Endpoint := [⟨357, true, (100621/500000)⟩, ⟨479, true, (16177/125000)⟩, ⟨269, true, (71761/250000)⟩, ⟨267, true, (133077/1000000)⟩, ⟨247, true, (113359/500000)⟩, ⟨256, true, (85991/500000)⟩, ⟨26, true, (71183/500000)⟩, ⟨27, true, (241871/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨357, true, (100621/500000)⟩, ⟨479, true, (16177/125000)⟩, ⟨269, true, (71761/250000)⟩, ⟨267, true, (133077/1000000)⟩, ⟨247, true, (113359/500000)⟩, ⟨256, true, (85991/500000)⟩, ⟨26, true, (71183/500000)⟩, ⟨27, true, (241871/1000000)⟩, ⟨167, true, (42761/250000)⟩, ⟨79, true, (169793/1000000)⟩, ⟨279, true, (7703/40000)⟩, ⟨157, true, (140327/1000000)⟩, ⟨378, true, (43967/250000)⟩, ⟨127, true, (5769/20000)⟩, ⟨17, true, (34139/200000)⟩, ⟨13, true, (24683/100000)⟩, ⟨245, true, (28283/125000)⟩, ⟨368, true, (104191/1000000)⟩, ⟨356, true, (82567/500000)⟩, ⟨346, true, (36501/200000)⟩, ⟨236, true, (14011/100000)⟩, ⟨36, true, (6093/50000)⟩, ⟨689, true, (319679/1000000)⟩, ⟨569, true, (10527/31250)⟩, ⟨148, true, (174751/500000)⟩, ⟨139, true, (428791/1000000)⟩, ⟨248, true, (6761/20000)⟩, ⟨14, true, (14223/40000)⟩, ⟨135, true, (178263/250000)⟩, ⟨134, true, (751429/1000000)⟩, ⟨289, true, (91321/125000)⟩, ⟨35, true, (178263/250000)⟩, ⟨347, true, (15971/62500)⟩, ⟨468, true, (3041/20000)⟩, ⟨567, true, (56601/500000)⟩, ⟨67, true, (175933/1000000)⟩, ⟨56, true, (197859/500000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 34, 36, 37, 38, 39, 41, 44, 56, 57, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 82, [29, 69, 27, 17, 15, 33, 51], ⟨168, true, (34863/200000)⟩⟩, ⟨.polynomial 29, [8, 72, 68], ⟨25, true, (427871/1000000)⟩⟩, ⟨.polynomial 83, [8, 71, 68], ⟨28, true, (164183/500000)⟩⟩, ⟨.polynomial 84, [24, 38, 65], ⟨37, true, (390793/1000000)⟩⟩, ⟨.polynomial 30, [76, 18, 61], ⟨14, true, (71339/200000)⟩⟩, ⟨.polynomial 31, [25, 73, 24], ⟨234, true, (83123/200000)⟩⟩, ⟨.polynomial 86, [26, 9, 68], ⟨237, true, (366187/1000000)⟩⟩, ⟨.polynomial 95, [11, 20, 64], ⟨124, true, (76021/125000)⟩⟩]
def state70 : List Endpoint := [⟨124, true, (76021/125000)⟩, ⟨237, true, (366187/1000000)⟩, ⟨234, true, (83123/200000)⟩, ⟨14, true, (71339/200000)⟩, ⟨37, true, (390793/1000000)⟩, ⟨28, true, (164183/500000)⟩, ⟨25, true, (427871/1000000)⟩, ⟨168, true, (34863/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 96, [74, 10, 52], ⟨689, false, (483201/1000000)⟩⟩, ⟨.polynomial 99, [52, 28, 72], ⟨146, false, (298721/500000)⟩⟩, ⟨.polynomial 37, [73, 72, 18], ⟨137, true, (89261/250000)⟩⟩, ⟨.polynomial 38, [74, 28, 10], ⟨138, true, (185753/500000)⟩⟩, ⟨.polynomial 94, [24, 72, 65], ⟨389, true, (90467/250000)⟩⟩, ⟨.polynomial 41, [24, 47, 21], ⟨156, true, (424573/1000000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (83123/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 81, 84, 21, 52, 31, 74], ⟨456, true, (153881/1000000)⟩⟩]
def state71 : List Endpoint := [⟨456, true, (153881/1000000)⟩, ⟨123, true, (83123/200000)⟩, ⟨156, true, (424573/1000000)⟩, ⟨389, true, (90467/250000)⟩, ⟨138, true, (185753/500000)⟩, ⟨137, true, (89261/250000)⟩, ⟨146, false, (298721/500000)⟩, ⟨689, false, (483201/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 34, 52, 37, 86, 41, 72], ⟨169, true, (122647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 34, 86, 38, 12, 46, 41], ⟨146, true, (425091/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [66, 19, 27, 90, 15, 44, 48], ⟨278, true, (380129/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [67, 20, 28, 91, 88, 52, 41], ⟨678, true, (33559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 39, 88, 40, 18, 51, 57], ⟨56, true, (397589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 40, 89, 41, 28, 17, 93], ⟨67, true, (35693/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 41, 90, 42, 89, 22, 60], ⟨567, true, (56899/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [69, 80, 36, 27, 8, 66], ⟨137, false, (509163/1000000)⟩⟩]
def state72 : List Endpoint := [⟨137, false, (509163/1000000)⟩, ⟨567, true, (56899/500000)⟩, ⟨67, true, (35693/200000)⟩, ⟨56, true, (397589/1000000)⟩, ⟨678, true, (33559/250000)⟩, ⟨278, true, (380129/1000000)⟩, ⟨146, true, (425091/1000000)⟩, ⟨169, true, (122647/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [69, 35, 37, 91, 92, 8, 6], ⟨467, true, (152517/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [70, 36, 38, 92, 51, 84, 49], ⟨478, true, (20569/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,9, false⟩, [70, 79, 36, 7, 70], ⟨279, false, (97529/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [70, 84, 16, 59, 42, 22], ⟨17, true, (43047/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [71, 85, 17, 60, 13, 20], ⟨127, true, (9157/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [72, 86, 18, 61, 72], ⟨347, false, (422903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [72, 16, 93, 48, 61, 45], ⟨36, true, (122719/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [7, 39, 93, 94, 16, 24], ⟨236, true, (71399/500000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (71399/500000)⟩, ⟨36, true, (122719/1000000)⟩, ⟨347, false, (422903/1000000)⟩, ⟨127, true, (9157/31250)⟩, ⟨17, true, (43047/250000)⟩, ⟨279, false, (97529/250000)⟩, ⟨478, true, (20569/125000)⟩, ⟨467, true, (152517/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 40, 94, 95, 61, 64], ⟨346, true, (45981/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 41, 95, 96, 61, 33], ⟨356, true, (83499/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 42, 96, 97, 98, 58, 8], ⟨468, true, (152919/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [75, 18, 96, 98, 23, 22], ⟨368, true, (52487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 44, 11, 93, 94, 92, 59], ⟨579, true, (1637/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [76, 45, 14, 48, 102, 66, 4], ⟨347, true, (51399/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [29, 91, 92, 18, 40, 68], ⟨279, true, (12241/62500)⟩⟩, ⟨.polynomial 46, [101, 16], ⟨35, true, (44603/62500)⟩⟩]
def state74 : List Endpoint := [⟨35, true, (44603/62500)⟩, ⟨279, true, (12241/62500)⟩, ⟨347, true, (51399/200000)⟩, ⟨579, true, (1637/12500)⟩, ⟨368, true, (52487/500000)⟩, ⟨468, true, (152919/1000000)⟩, ⟨356, true, (83499/500000)⟩, ⟨346, true, (45981/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨35, true, (44603/62500)⟩, ⟨279, true, (12241/62500)⟩, ⟨347, true, (51399/200000)⟩, ⟨579, true, (1637/12500)⟩, ⟨368, true, (52487/500000)⟩, ⟨468, true, (152919/1000000)⟩, ⟨356, true, (83499/500000)⟩, ⟨346, true, (45981/250000)⟩, ⟨236, true, (71399/500000)⟩, ⟨36, true, (122719/1000000)⟩, ⟨347, false, (422903/1000000)⟩, ⟨127, true, (9157/31250)⟩, ⟨17, true, (43047/250000)⟩, ⟨279, false, (97529/250000)⟩, ⟨478, true, (20569/125000)⟩, ⟨467, true, (152517/1000000)⟩, ⟨137, false, (509163/1000000)⟩, ⟨567, true, (56899/500000)⟩, ⟨67, true, (35693/200000)⟩, ⟨56, true, (397589/1000000)⟩, ⟨678, true, (33559/250000)⟩, ⟨278, true, (380129/1000000)⟩, ⟨169, true, (122647/500000)⟩, ⟨456, true, (153881/1000000)⟩, ⟨123, true, (83123/200000)⟩, ⟨389, true, (90467/250000)⟩, ⟨137, true, (89261/250000)⟩, ⟨689, false, (483201/1000000)⟩, ⟨28, true, (164183/500000)⟩, ⟨25, true, (427871/1000000)⟩, ⟨168, true, (34863/200000)⟩, ⟨357, true, (100621/500000)⟩, ⟨269, true, (71761/250000)⟩, ⟨267, true, (133077/1000000)⟩, ⟨247, true, (113359/500000)⟩, ⟨256, true, (85991/500000)⟩, ⟨13, true, (24683/100000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 31, 37, 38, 39, 40, 42, 43, 44, 45, 55, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 47, [33, 53], ⟨289, true, (732927/1000000)⟩⟩, ⟨.polynomial 48, [62, 16], ⟨134, true, (752367/1000000)⟩⟩, ⟨.polynomial 49, [63, 19], ⟨135, true, (44603/62500)⟩⟩, ⟨.polynomial 51, [12, 21, 64], ⟨37, true, (49273/125000)⟩⟩, ⟨.polynomial 53, [75, 16, 60], ⟨14, true, (89547/250000)⟩⟩, ⟨.polynomial 54, [13, 72, 12], ⟨234, true, (209861/500000)⟩⟩, ⟨.polynomial 88, [14, 41, 12], ⟨235, true, (240889/500000)⟩⟩, ⟨.polynomial 55, [15, 40, 68], ⟨237, true, (2951/8000)⟩⟩]
def state75 : List Endpoint := [⟨237, true, (2951/8000)⟩, ⟨235, true, (240889/500000)⟩, ⟨234, true, (209861/500000)⟩, ⟨14, true, (89547/250000)⟩, ⟨37, true, (49273/125000)⟩, ⟨135, true, (44603/62500)⟩, ⟨134, true, (752367/1000000)⟩, ⟨289, true, (732927/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 97, [42, 19, 64], ⟨124, true, (306371/500000)⟩⟩, ⟨.polynomial 57, [76, 74, 14], ⟨248, true, (338919/1000000)⟩⟩, ⟨.polynomial 59, [76, 11, 13], ⟨259, true, (52477/125000)⟩⟩, ⟨.polynomial 61, [42, 70, 14], ⟨359, true, (212601/500000)⟩⟩, ⟨.polynomial 89, [74, 16, 42], ⟨138, true, (372289/1000000)⟩⟩, ⟨.polynomial 62, [75, 73, 35], ⟨139, true, (215647/500000)⟩⟩, ⟨.polynomial 64, [70, 28, 68], ⟨148, true, (43819/125000)⟩⟩, ⟨.polynomial 65, [32, 18, 68], ⟨569, true, (168879/500000)⟩⟩]
def state76 : List Endpoint := [⟨569, true, (168879/500000)⟩, ⟨148, true, (43819/125000)⟩, ⟨139, true, (215647/500000)⟩, ⟨138, true, (372289/1000000)⟩, ⟨359, true, (212601/500000)⟩, ⟨259, true, (52477/125000)⟩, ⟨248, true, (338919/1000000)⟩, ⟨124, true, (306371/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 66, [36, 69, 68], ⟨689, true, (80059/250000)⟩⟩, ⟨.polynomial 67, [17, 79, 53, 23, 58], ⟨36, true, (12331/100000)⟩⟩, ⟨.polynomial 68, [42, 79, 10, 80, 34], ⟨236, true, (143289/1000000)⟩⟩, ⟨.polynomial 69, [17, 80, 21, 81, 35], ⟨346, true, (92181/500000)⟩⟩, ⟨.polynomial 100, [17, 81, 51, 82, 36], ⟨356, true, (167107/1000000)⟩⟩, ⟨.polynomial 70, [83, 46, 8, 81, 60], ⟨368, true, (52543/500000)⟩⟩, ⟨.polynomial 90, [51, 86, 59, 15, 71], ⟨245, true, (57381/250000)⟩⟩, ⟨.polynomial 71, [95, 21, 18, 47, 68], ⟨13, true, (250543/1000000)⟩⟩]
def state77 : List Endpoint := [⟨13, true, (250543/1000000)⟩, ⟨245, true, (57381/250000)⟩, ⟨368, true, (52543/500000)⟩, ⟨356, true, (167107/1000000)⟩, ⟨346, true, (92181/500000)⟩, ⟨236, true, (143289/1000000)⟩, ⟨36, true, (12331/100000)⟩, ⟨689, true, (80059/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 72, [0, 80, 19, 50, 66], ⟨17, true, (86597/500000)⟩⟩, ⟨.polynomial 11, [49, 81, 16, 51, 67], ⟨127, true, (58979/200000)⟩⟩, ⟨.polynomial 91, [18, 78, 47, 85, 39], ⟨378, true, (35711/200000)⟩⟩, ⟨.polynomial 92, [58, 83, 53, 65, 37], ⟨157, true, (142567/1000000)⟩⟩, ⟨.polynomial 98, [60, 80, 27, 81, 55], ⟨279, true, (19631/100000)⟩⟩, ⟨.polynomial 93, [84, 25, 15, 99, 17, 4, 70], ⟨79, true, (17239/100000)⟩⟩, ⟨.polynomial 19, [92, 64, 91, 21, 56, 97, 76], ⟨167, true, (86669/500000)⟩⟩, ⟨.polynomial 74, [60, 57, 97, 7, 101, 55, 72], ⟨27, true, (15381/62500)⟩⟩]
def state78 : List Endpoint := [⟨27, true, (15381/62500)⟩, ⟨167, true, (86669/500000)⟩, ⟨79, true, (17239/100000)⟩, ⟨279, true, (19631/100000)⟩, ⟨157, true, (142567/1000000)⟩, ⟨378, true, (35711/200000)⟩, ⟨127, true, (58979/200000)⟩, ⟨17, true, (86597/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨27, true, (15381/62500)⟩, ⟨167, true, (86669/500000)⟩, ⟨79, true, (17239/100000)⟩, ⟨279, true, (19631/100000)⟩, ⟨157, true, (142567/1000000)⟩, ⟨378, true, (35711/200000)⟩, ⟨127, true, (58979/200000)⟩, ⟨17, true, (86597/500000)⟩, ⟨13, true, (250543/1000000)⟩, ⟨245, true, (57381/250000)⟩, ⟨368, true, (52543/500000)⟩, ⟨356, true, (167107/1000000)⟩, ⟨346, true, (92181/500000)⟩, ⟨236, true, (143289/1000000)⟩, ⟨36, true, (12331/100000)⟩, ⟨689, true, (80059/250000)⟩, ⟨569, true, (168879/500000)⟩, ⟨148, true, (43819/125000)⟩, ⟨139, true, (215647/500000)⟩, ⟨359, true, (212601/500000)⟩, ⟨259, true, (52477/125000)⟩, ⟨248, true, (338919/1000000)⟩, ⟨234, true, (209861/500000)⟩, ⟨14, true, (89547/250000)⟩, ⟨135, true, (44603/62500)⟩, ⟨134, true, (752367/1000000)⟩, ⟨289, true, (732927/1000000)⟩, ⟨35, true, (44603/62500)⟩, ⟨347, true, (51399/200000)⟩, ⟨468, true, (152919/1000000)⟩, ⟨567, true, (56899/500000)⟩, ⟨67, true, (35693/200000)⟩, ⟨56, true, (397589/1000000)⟩, ⟨456, true, (153881/1000000)⟩, ⟨123, true, (83123/200000)⟩, ⟨137, true, (89261/250000)⟩, ⟨28, true, (164183/500000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 27, 29, 30, 31, 32, 34, 37, 49, 50, 51, 55, 56, 58, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 75, [65, 8, 68, 34, 36, 62, 40], ⟨26, true, (144043/1000000)⟩⟩, ⟨.polynomial 76, [10, 63, 34, 35, 68, 25, 43], ⟨256, true, (34749/200000)⟩⟩, ⟨.polynomial 77, [11, 37, 40, 36, 68, 27, 43], ⟨247, true, (229587/1000000)⟩⟩, ⟨.polynomial 101, [1, 38, 33, 37, 69, 65, 44], ⟨267, true, (67609/500000)⟩⟩, ⟨.polynomial 79, [2, 22, 20, 38, 24, 66, 45], ⟨269, true, (291521/1000000)⟩⟩, ⟨.polynomial 80, [60, 33, 23, 43, 24, 61, 46], ⟨479, true, (32569/250000)⟩⟩, ⟨.polynomial 81, [28, 10, 31, 72, 40, 44, 51], ⟨357, true, (25503/125000)⟩⟩, ⟨.polynomial 82, [32, 75, 30, 17, 15, 36, 57], ⟨168, true, (2201/12500)⟩⟩]
def state79 : List Endpoint := [⟨168, true, (2201/12500)⟩, ⟨357, true, (25503/125000)⟩, ⟨479, true, (32569/250000)⟩, ⟨269, true, (291521/1000000)⟩, ⟨267, true, (67609/500000)⟩, ⟨247, true, (229587/1000000)⟩, ⟨256, true, (34749/200000)⟩, ⟨26, true, (144043/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 29, [8, 78, 74], ⟨25, true, (13503/31250)⟩⟩, ⟨.polynomial 83, [8, 77, 74], ⟨28, true, (330043/1000000)⟩⟩, ⟨.polynomial 84, [24, 41, 71], ⟨37, true, (15791/40000)⟩⟩, ⟨.polynomial 30, [82, 18, 67], ⟨14, true, (179597/500000)⟩⟩, ⟨.polynomial 31, [25, 79, 24], ⟨234, true, (420651/1000000)⟩⟩, ⟨.polynomial 86, [26, 9, 74], ⟨237, true, (371507/1000000)⟩⟩, ⟨.polynomial 95, [11, 20, 70], ⟨124, true, (308741/500000)⟩⟩, ⟨.polynomial 96, [80, 10, 58], ⟨689, false, (119681/250000)⟩⟩]
def state80 : List Endpoint := [⟨689, false, (119681/250000)⟩, ⟨124, true, (308741/500000)⟩, ⟨237, true, (371507/1000000)⟩, ⟨234, true, (420651/1000000)⟩, ⟨14, true, (179597/500000)⟩, ⟨37, true, (15791/40000)⟩, ⟨28, true, (330043/1000000)⟩, ⟨25, true, (13503/31250)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 99, [58, 28, 78], ⟨146, false, (119117/200000)⟩⟩, ⟨.polynomial 37, [79, 78, 18], ⟨137, true, (179669/500000)⟩⟩, ⟨.polynomial 38, [80, 28, 10], ⟨138, true, (187083/500000)⟩⟩, ⟨.polynomial 94, [24, 78, 71], ⟨389, true, (72911/200000)⟩⟩, ⟨.polynomial 41, [24, 50, 21], ⟨156, true, (429703/1000000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (420651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 87, 90, 21, 59, 31, 80], ⟨456, true, (7723/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 34, 55, 37, 92, 41, 78], ⟨169, true, (49431/200000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (49431/200000)⟩, ⟨456, true, (7723/50000)⟩, ⟨123, true, (420651/1000000)⟩, ⟨156, true, (429703/1000000)⟩, ⟨389, true, (72911/200000)⟩, ⟨138, true, (187083/500000)⟩, ⟨137, true, (179669/500000)⟩, ⟨146, false, (119117/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 34, 92, 38, 12, 49, 41], ⟨146, true, (85287/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [72, 19, 27, 96, 15, 46, 51], ⟨278, true, (381739/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [73, 20, 28, 97, 94, 55, 41], ⟨678, true, (67353/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 39, 94, 40, 18, 54, 64], ⟨56, true, (399251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [74, 40, 95, 41, 28, 17, 99], ⟨67, true, (36137/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 41, 96, 42, 95, 22, 67], ⟨567, true, (114317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [75, 86, 36, 27, 8, 72], ⟨137, false, (505759/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [75, 35, 37, 97, 98, 8, 6], ⟨467, true, (153363/1000000)⟩⟩]
def state82 : List Endpoint := [⟨467, true, (153363/1000000)⟩, ⟨137, false, (505759/1000000)⟩, ⟨567, true, (114317/1000000)⟩, ⟨67, true, (36137/200000)⟩, ⟨56, true, (399251/1000000)⟩, ⟨678, true, (67353/500000)⟩, ⟨278, true, (381739/1000000)⟩, ⟨146, true, (85287/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [76, 36, 38, 98, 53, 90, 49], ⟨478, true, (165499/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,9, false⟩, [76, 85, 36, 7, 76], ⟨279, false, (194253/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [76, 90, 16, 62, 42, 22], ⟨17, true, (174549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [77, 91, 17, 63, 13, 20], ⟨127, true, (298993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [78, 92, 18, 64, 78], ⟨347, false, (420609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [78, 16, 99, 48, 64, 45], ⟨36, true, (31013/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [79, 42, 20, 31, 79], ⟨157, false, (309147/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [8, 40, 100, 101, 17, 25], ⟨236, true, (145663/1000000)⟩⟩]
def state83 : List Endpoint := [⟨236, true, (145663/1000000)⟩, ⟨157, false, (309147/1000000)⟩, ⟨36, true, (31013/250000)⟩, ⟨347, false, (420609/1000000)⟩, ⟨127, true, (298993/1000000)⟩, ⟨17, true, (174549/1000000)⟩, ⟨279, false, (194253/500000)⟩, ⟨478, true, (165499/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨236, true, (145663/1000000)⟩, ⟨157, false, (309147/1000000)⟩, ⟨36, true, (31013/250000)⟩, ⟨347, false, (420609/1000000)⟩, ⟨127, true, (298993/1000000)⟩, ⟨17, true, (174549/1000000)⟩, ⟨279, false, (194253/500000)⟩, ⟨478, true, (165499/1000000)⟩, ⟨467, true, (153363/1000000)⟩, ⟨137, false, (505759/1000000)⟩, ⟨567, true, (114317/1000000)⟩, ⟨67, true, (36137/200000)⟩, ⟨56, true, (399251/1000000)⟩, ⟨678, true, (67353/500000)⟩, ⟨278, true, (381739/1000000)⟩, ⟨169, true, (49431/200000)⟩, ⟨456, true, (7723/50000)⟩, ⟨123, true, (420651/1000000)⟩, ⟨389, true, (72911/200000)⟩, ⟨138, true, (187083/500000)⟩, ⟨137, true, (179669/500000)⟩, ⟨146, false, (119117/200000)⟩, ⟨689, false, (119681/250000)⟩, ⟨28, true, (330043/1000000)⟩, ⟨25, true, (13503/31250)⟩, ⟨168, true, (2201/12500)⟩, ⟨357, true, (25503/125000)⟩, ⟨269, true, (291521/1000000)⟩, ⟨267, true, (67609/500000)⟩, ⟨247, true, (229587/1000000)⟩, ⟨256, true, (34749/200000)⟩, ⟨167, true, (86669/500000)⟩, ⟨157, true, (142567/1000000)⟩, ⟨13, true, (250543/1000000)⟩, ⟨569, true, (168879/500000)⟩, ⟨148, true, (43819/125000)⟩, ⟨135, true, (44603/62500)⟩, ⟨134, true, (752367/1000000)⟩, ⟨289, true, (732927/1000000)⟩, ⟨347, true, (51399/200000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 30, 31, 32, 33, 35, 36, 37, 38, 41, 44, 48, 56, 57, 64, 65, 66, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 31, 64, 65, 37, 39], ⟨346, true, (185603/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 32, 65, 66, 37, 27], ⟨356, true, (168743/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 33, 66, 67, 68, 37, 9], ⟨468, true, (15369/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [12, 34, 67, 68, 47, 4], ⟨156, false, (608479/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [46, 19, 67, 69, 23, 22], ⟨368, true, (105739/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 36, 13, 64, 65, 63, 39], ⟨579, true, (65609/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 37, 16, 38, 73, 43, 5], ⟨347, true, (32313/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [29, 62, 63, 20, 34, 45], ⟨279, true, (39803/200000)⟩⟩]
def state84 : List Endpoint := [⟨279, true, (39803/200000)⟩, ⟨347, true, (32313/125000)⟩, ⟨579, true, (65609/500000)⟩, ⟨368, true, (105739/1000000)⟩, ⟨156, false, (608479/1000000)⟩, ⟨468, true, (15369/100000)⟩, ⟨356, true, (168743/1000000)⟩, ⟨346, true, (185603/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 46, [72, 18], ⟨35, true, (714167/1000000)⟩⟩, ⟨.polynomial 47, [37, 65], ⟨289, true, (183767/250000)⟩⟩, ⟨.polynomial 48, [74, 18], ⟨134, true, (753213/1000000)⟩⟩, ⟨.polynomial 49, [75, 21], ⟨135, true, (714167/1000000)⟩⟩, ⟨.polynomial 51, [14, 23, 76], ⟨37, true, (397737/1000000)⟩⟩, ⟨.polynomial 53, [87, 18, 72], ⟨14, true, (360549/1000000)⟩⟩, ⟨.polynomial 54, [14, 84, 13], ⟨234, true, (212133/500000)⟩⟩, ⟨.polynomial 88, [15, 45, 13], ⟨235, true, (488151/1000000)⟩⟩]
def state85 : List Endpoint := [⟨235, true, (488151/1000000)⟩, ⟨234, true, (212133/500000)⟩, ⟨14, true, (360549/1000000)⟩, ⟨37, true, (397737/1000000)⟩, ⟨135, true, (714167/1000000)⟩, ⟨134, true, (753213/1000000)⟩, ⟨289, true, (183767/250000)⟩, ⟨35, true, (714167/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 55, [16, 44, 80], ⟨237, true, (373881/1000000)⟩⟩, ⟨.polynomial 97, [46, 21, 76], ⟨124, true, (31079/50000)⟩⟩, ⟨.polynomial 57, [88, 86, 15], ⟨248, true, (33969/100000)⟩⟩, ⟨.polynomial 59, [88, 11, 13], ⟨259, true, (423233/1000000)⟩⟩, ⟨.polynomial 61, [46, 82, 14], ⟨359, true, (214121/500000)⟩⟩, ⟨.polynomial 89, [86, 16, 46], ⟨138, true, (374819/1000000)⟩⟩, ⟨.polynomial 62, [87, 85, 37], ⟨139, true, (86631/200000)⟩⟩, ⟨.polynomial 64, [82, 30, 80], ⟨148, true, (351499/1000000)⟩⟩]
def state86 : List Endpoint := [⟨148, true, (351499/1000000)⟩, ⟨139, true, (86631/200000)⟩, ⟨138, true, (374819/1000000)⟩, ⟨359, true, (214121/500000)⟩, ⟨259, true, (423233/1000000)⟩, ⟨248, true, (33969/100000)⟩, ⟨124, true, (31079/50000)⟩, ⟨237, true, (373881/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 65, [34, 18, 80], ⟨569, true, (67707/200000)⟩⟩, ⟨.polynomial 66, [38, 81, 80], ⟨689, true, (160353/500000)⟩⟩, ⟨.polynomial 67, [17, 91, 59, 24, 70], ⟨36, true, (124577/1000000)⟩⟩, ⟨.polynomial 68, [44, 91, 10, 92, 36], ⟨236, true, (1461/10000)⟩⟩, ⟨.polynomial 69, [17, 92, 21, 93, 37], ⟨346, true, (46509/250000)⟩⟩, ⟨.polynomial 100, [17, 93, 55, 94, 38], ⟨356, true, (84419/500000)⟩⟩, ⟨.polynomial 70, [95, 48, 8, 93, 72], ⟨368, true, (105833/1000000)⟩⟩, ⟨.polynomial 90, [55, 98, 71, 15, 83], ⟨245, true, (4647/20000)⟩⟩]
def state87 : List Endpoint := [⟨245, true, (4647/20000)⟩, ⟨368, true, (105833/1000000)⟩, ⟨356, true, (84419/500000)⟩, ⟨346, true, (46509/250000)⟩, ⟨236, true, (1461/10000)⟩, ⟨36, true, (124577/1000000)⟩, ⟨689, true, (160353/500000)⟩, ⟨569, true, (67707/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨245, true, (4647/20000)⟩, ⟨368, true, (105833/1000000)⟩, ⟨356, true, (84419/500000)⟩, ⟨346, true, (46509/250000)⟩, ⟨236, true, (1461/10000)⟩, ⟨36, true, (124577/1000000)⟩, ⟨689, true, (160353/500000)⟩, ⟨569, true, (67707/200000)⟩, ⟨148, true, (351499/1000000)⟩, ⟨139, true, (86631/200000)⟩, ⟨359, true, (214121/500000)⟩, ⟨259, true, (423233/1000000)⟩, ⟨248, true, (33969/100000)⟩, ⟨124, true, (31079/50000)⟩, ⟨237, true, (373881/1000000)⟩, ⟨234, true, (212133/500000)⟩, ⟨14, true, (360549/1000000)⟩, ⟨37, true, (397737/1000000)⟩, ⟨135, true, (714167/1000000)⟩, ⟨134, true, (753213/1000000)⟩, ⟨289, true, (183767/250000)⟩, ⟨35, true, (714167/1000000)⟩, ⟨347, true, (32313/125000)⟩, ⟨156, false, (608479/1000000)⟩, ⟨468, true, (15369/100000)⟩, ⟨347, false, (420609/1000000)⟩, ⟨279, false, (194253/500000)⟩, ⟨567, true, (114317/1000000)⟩, ⟨67, true, (36137/200000)⟩, ⟨56, true, (399251/1000000)⟩, ⟨278, true, (381739/1000000)⟩, ⟨456, true, (7723/50000)⟩, ⟨123, true, (420651/1000000)⟩, ⟨137, true, (179669/500000)⟩, ⟨28, true, (330043/1000000)⟩, ⟨25, true, (13503/31250)⟩, ⟨357, true, (25503/125000)⟩, ⟨247, true, (229587/1000000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 35, 38, 42, 43, 44, 46, 48, 49, 52, 55, 56, 58, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 71, [72, 19, 16, 32, 46], ⟨13, true, (50767/200000)⟩⟩, ⟨.polynomial 72, [0, 57, 17, 34, 44], ⟨17, true, (87729/500000)⟩⟩, ⟨.polynomial 11, [34, 58, 15, 35, 45], ⟨127, true, (7517/25000)⟩⟩, ⟨.polynomial 91, [17, 56, 33, 62, 29], ⟨378, true, (180879/1000000)⟩⟩, ⟨.polynomial 92, [40, 60, 37, 43, 29], ⟨157, true, (28919/200000)⟩⟩, ⟨.polynomial 93, [60, 22, 14, 75, 15, 3, 47], ⟨79, true, (174681/1000000)⟩⟩, ⟨.polynomial 19, [68, 43, 67, 19, 39, 73, 53], ⟨167, true, (87683/500000)⟩⟩, ⟨.polynomial 74, [42, 40, 73, 6, 77, 39, 49], ⟨27, true, (249849/1000000)⟩⟩]
def state88 : List Endpoint := [⟨27, true, (249849/1000000)⟩, ⟨167, true, (87683/500000)⟩, ⟨79, true, (174681/1000000)⟩, ⟨157, true, (28919/200000)⟩, ⟨378, true, (180879/1000000)⟩, ⟨127, true, (7517/25000)⟩, ⟨17, true, (87729/500000)⟩, ⟨13, true, (50767/200000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 75, [73, 7, 76, 40, 42, 70, 49], ⟨26, true, (36373/250000)⟩⟩, ⟨.polynomial 76, [9, 71, 40, 41, 76, 27, 52], ⟨256, true, (43817/250000)⟩⟩, ⟨.polynomial 77, [10, 43, 49, 42, 76, 29, 52], ⟨247, true, (232117/1000000)⟩⟩, ⟨.polynomial 101, [1, 44, 38, 43, 77, 73, 53], ⟨267, true, (13721/100000)⟩⟩, ⟨.polynomial 79, [2, 21, 19, 44, 23, 74, 54], ⟨269, true, (36917/125000)⟩⟩, ⟨.polynomial 80, [68, 35, 22, 52, 23, 69, 55], ⟨479, true, (131009/1000000)⟩⟩, ⟨.polynomial 102, [33, 41, 70, 16, 47, 45, 37], ⟨347, true, (25853/100000)⟩⟩, ⟨.polynomial 81, [30, 10, 34, 81, 47, 54, 61], ⟨357, true, (12907/62500)⟩⟩]
def state89 : List Endpoint := [⟨357, true, (12907/62500)⟩, ⟨347, true, (25853/100000)⟩, ⟨479, true, (131009/1000000)⟩, ⟨269, true, (36917/125000)⟩, ⟨267, true, (13721/100000)⟩, ⟨247, true, (232117/1000000)⟩, ⟨256, true, (43817/250000)⟩, ⟨26, true, (36373/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 82, [35, 84, 32, 17, 15, 40, 67], ⟨168, true, (177643/1000000)⟩⟩, ⟨.polynomial 29, [9, 87, 83], ⟨25, true, (435849/1000000)⟩⟩, ⟨.polynomial 83, [9, 86, 83], ⟨28, true, (82873/250000)⟩⟩, ⟨.polynomial 84, [24, 47, 80], ⟨37, true, (199131/500000)⟩⟩, ⟨.polynomial 30, [91, 18, 76], ⟨14, true, (180729/500000)⟩⟩, ⟨.polynomial 31, [25, 88, 24], ⟨234, true, (26571/62500)⟩⟩, ⟨.polynomial 86, [26, 10, 83], ⟨237, true, (37631/100000)⟩⟩, ⟨.polynomial 95, [12, 20, 79], ⟨124, true, (625797/1000000)⟩⟩]
def state90 : List Endpoint := [⟨124, true, (625797/1000000)⟩, ⟨237, true, (37631/100000)⟩, ⟨234, true, (26571/62500)⟩, ⟨14, true, (180729/500000)⟩, ⟨37, true, (199131/500000)⟩, ⟨28, true, (82873/250000)⟩, ⟨25, true, (435849/1000000)⟩, ⟨168, true, (177643/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 96, [89, 11, 68], ⟨689, false, (474909/1000000)⟩⟩, ⟨.polynomial 99, [68, 28, 87], ⟨146, false, (593911/1000000)⟩⟩, ⟨.polynomial 37, [88, 87, 19], ⟨137, true, (180683/500000)⟩⟩, ⟨.polynomial 38, [89, 28, 10], ⟨138, true, (94119/250000)⟩⟩, ⟨.polynomial 94, [24, 87, 81], ⟨389, true, (366879/1000000)⟩⟩, ⟨.polynomial 41, [24, 56, 22], ⟨156, true, (217139/500000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (26571/62500)⟩⟩, ⟨.polynomial 103, [50], ⟨145, false, (246787/1000000)⟩⟩]
def state91 : List Endpoint := [⟨145, false, (246787/1000000)⟩, ⟨123, true, (26571/62500)⟩, ⟨156, true, (217139/500000)⟩, ⟨389, true, (366879/1000000)⟩, ⟨138, true, (94119/250000)⟩, ⟨137, true, (180683/500000)⟩, ⟨146, false, (593911/1000000)⟩, ⟨689, false, (474909/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 104, [50], ⟨345, false, (285833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 98, 101, 24, 71, 33, 91], ⟨456, true, (77481/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 36, 63, 39, 103, 43, 89], ⟨169, true, (248651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [84, 36, 103, 40, 14, 54, 43], ⟨146, true, (106913/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [84, 22, 30, 107, 104, 60, 42], ⟨678, true, (1081/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [84, 40, 104, 41, 29, 17, 108], ⟨67, true, (182677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [85, 41, 105, 42, 104, 22, 77], ⟨567, true, (5739/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [85, 95, 36, 28, 8, 82], ⟨137, false, (502753/1000000)⟩⟩]
def state92 : List Endpoint := [⟨137, false, (502753/1000000)⟩, ⟨567, true, (5739/50000)⟩, ⟨67, true, (182677/1000000)⟩, ⟨678, true, (1081/8000)⟩, ⟨146, true, (106913/250000)⟩, ⟨169, true, (248651/1000000)⟩, ⟨456, true, (77481/500000)⟩, ⟨345, false, (285833/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨137, false, (502753/1000000)⟩, ⟨567, true, (5739/50000)⟩, ⟨67, true, (182677/1000000)⟩, ⟨678, true, (1081/8000)⟩, ⟨146, true, (106913/250000)⟩, ⟨169, true, (248651/1000000)⟩, ⟨456, true, (77481/500000)⟩, ⟨345, false, (285833/1000000)⟩, ⟨145, false, (246787/1000000)⟩, ⟨123, true, (26571/62500)⟩, ⟨156, true, (217139/500000)⟩, ⟨389, true, (366879/1000000)⟩, ⟨138, true, (94119/250000)⟩, ⟨137, true, (180683/500000)⟩, ⟨146, false, (593911/1000000)⟩, ⟨689, false, (474909/1000000)⟩, ⟨124, true, (625797/1000000)⟩, ⟨237, true, (37631/100000)⟩, ⟨234, true, (26571/62500)⟩, ⟨14, true, (180729/500000)⟩, ⟨28, true, (82873/250000)⟩, ⟨25, true, (435849/1000000)⟩, ⟨168, true, (177643/1000000)⟩, ⟨357, true, (12907/62500)⟩, ⟨347, true, (25853/100000)⟩, ⟨269, true, (36917/125000)⟩, ⟨267, true, (13721/100000)⟩, ⟨247, true, (232117/1000000)⟩, ⟨256, true, (43817/250000)⟩, ⟨167, true, (87683/500000)⟩, ⟨157, true, (28919/200000)⟩, ⟨127, true, (7517/25000)⟩, ⟨13, true, (50767/200000)⟩, ⟨356, true, (84419/500000)⟩, ⟨569, true, (67707/200000)⟩, ⟨148, true, (351499/1000000)⟩, ⟨248, true, (33969/100000)⟩, ⟨135, true, (714167/1000000)⟩, ⟨134, true, (753213/1000000)⟩, ⟨289, true, (183767/250000)⟩, ⟨35, true, (714167/1000000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 35, 37, 39, 42, 47, 48, 52, 58, 59, 60, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 30, 31, 66, 67, 6, 4], ⟨467, true, (38531/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [49, 31, 32, 67, 37, 59, 36], ⟨478, true, (166357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [48, 58, 15, 26, 34, 21], ⟨17, true, (5521/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [49, 59, 16, 27, 21, 52], ⟨247, false, (93383/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [50, 60, 17, 28, 13, 20], ⟨127, true, (304347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [51, 61, 18, 29, 51], ⟨347, false, (418581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [52, 62, 19, 30, 13, 14], ⟨457, false, (77973/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 17, 69, 40, 47, 39], ⟨36, true, (125241/1000000)⟩⟩]
def state93 : List Endpoint := [⟨36, true, (125241/1000000)⟩, ⟨457, false, (77973/500000)⟩, ⟨347, false, (418581/1000000)⟩, ⟨127, true, (304347/1000000)⟩, ⟨247, false, (93383/250000)⟩, ⟨17, true, (5521/31250)⟩, ⟨478, true, (166357/1000000)⟩, ⟨467, true, (38531/250000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [53, 38, 21, 31, 53], ⟨157, false, (304631/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 38, 70, 71, 18, 26], ⟨236, true, (37063/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 39, 71, 72, 48, 34], ⟨346, true, (187153/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 40, 72, 73, 48, 34], ⟨356, true, (42577/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 41, 73, 74, 75, 47, 10], ⟨468, true, (154387/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [13, 42, 74, 75, 58, 4], ⟨156, false, (121213/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [57, 19, 74, 76, 26, 25], ⟨368, true, (106403/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [29, 44, 14, 71, 72, 70, 49], ⟨579, true, (16431/125000)⟩⟩]
def state94 : List Endpoint := [⟨579, true, (16431/125000)⟩, ⟨368, true, (106403/1000000)⟩, ⟨156, false, (121213/200000)⟩, ⟨468, true, (154387/1000000)⟩, ⟨356, true, (42577/250000)⟩, ⟨346, true, (187153/1000000)⟩, ⟨236, true, (37063/250000)⟩, ⟨157, false, (304631/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 45, 17, 46, 80, 54, 5], ⟨347, true, (260227/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [32, 70, 71, 20, 42, 56], ⟨279, true, (10089/50000)⟩⟩, ⟨.polynomial 46, [79, 19], ⟨35, true, (71463/100000)⟩⟩, ⟨.polynomial 47, [45, 73], ⟨289, true, (36853/50000)⟩⟩, ⟨.polynomial 48, [81, 19], ⟨134, true, (376987/500000)⟩⟩, ⟨.polynomial 49, [82, 22], ⟨135, true, (71463/100000)⟩⟩, ⟨.polynomial 51, [14, 24, 83], ⟨37, true, (200459/500000)⟩⟩, ⟨.polynomial 53, [94, 20, 79], ⟨14, true, (22667/62500)⟩⟩]
def state95 : List Endpoint := [⟨14, true, (22667/62500)⟩, ⟨37, true, (200459/500000)⟩, ⟨135, true, (71463/100000)⟩, ⟨134, true, (376987/500000)⟩, ⟨289, true, (36853/50000)⟩, ⟨35, true, (71463/100000)⟩, ⟨279, true, (10089/50000)⟩, ⟨347, true, (260227/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 54, [14, 91, 13], ⟨234, true, (85681/200000)⟩⟩, ⟨.polynomial 88, [15, 53, 13], ⟨235, true, (123457/250000)⟩⟩, ⟨.polynomial 55, [16, 52, 87], ⟨237, true, (189231/500000)⟩⟩, ⟨.polynomial 97, [54, 22, 83], ⟨124, true, (78683/125000)⟩⟩, ⟨.polynomial 57, [95, 93, 15], ⟨248, true, (340387/1000000)⟩⟩, ⟨.polynomial 59, [95, 11, 13], ⟨259, true, (106557/250000)⟩⟩, ⟨.polynomial 61, [53, 89, 14], ⟨359, true, (5387/12500)⟩⟩, ⟨.polynomial 89, [93, 16, 53], ⟨138, true, (188523/500000)⟩⟩]
def state96 : List Endpoint := [⟨138, true, (188523/500000)⟩, ⟨359, true, (5387/12500)⟩, ⟨259, true, (106557/250000)⟩, ⟨248, true, (340387/1000000)⟩, ⟨124, true, (78683/125000)⟩, ⟨237, true, (189231/500000)⟩, ⟨235, true, (123457/250000)⟩, ⟨234, true, (85681/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨138, true, (188523/500000)⟩, ⟨359, true, (5387/12500)⟩, ⟨259, true, (106557/250000)⟩, ⟨248, true, (340387/1000000)⟩, ⟨124, true, (78683/125000)⟩, ⟨237, true, (189231/500000)⟩, ⟨235, true, (123457/250000)⟩, ⟨234, true, (85681/200000)⟩, ⟨14, true, (22667/62500)⟩, ⟨37, true, (200459/500000)⟩, ⟨135, true, (71463/100000)⟩, ⟨134, true, (376987/500000)⟩, ⟨289, true, (36853/50000)⟩, ⟨35, true, (71463/100000)⟩, ⟨347, true, (260227/1000000)⟩, ⟨579, true, (16431/125000)⟩, ⟨156, false, (121213/200000)⟩, ⟨468, true, (154387/1000000)⟩, ⟨356, true, (42577/250000)⟩, ⟨457, false, (77973/500000)⟩, ⟨347, false, (418581/1000000)⟩, ⟨247, false, (93383/250000)⟩, ⟨137, false, (502753/1000000)⟩, ⟨567, true, (5739/50000)⟩, ⟨678, true, (1081/8000)⟩, ⟨169, true, (248651/1000000)⟩, ⟨456, true, (77481/500000)⟩, ⟨123, true, (26571/62500)⟩, ⟨389, true, (366879/1000000)⟩, ⟨137, true, (180683/500000)⟩, ⟨689, false, (474909/1000000)⟩, ⟨28, true, (82873/250000)⟩, ⟨25, true, (435849/1000000)⟩, ⟨357, true, (12907/62500)⟩, ⟨269, true, (36917/125000)⟩, ⟨247, true, (232117/1000000)⟩, ⟨13, true, (50767/200000)⟩, ⟨45, true, (302447/1000000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 25, 26, 28, 32, 33, 35, 37, 38, 41, 43, 45, 47, 52, 53, 55, 57, 59, 64, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 62, [55, 53, 25], ⟨139, true, (434651/1000000)⟩⟩, ⟨.polynomial 65, [24, 16, 50], ⟨569, true, (84807/250000)⟩⟩, ⟨.polynomial 66, [26, 51, 50], ⟨689, true, (2569/8000)⟩⟩, ⟨.polynomial 67, [16, 58, 39, 21, 44], ⟨36, true, (62859/500000)⟩⟩, ⟨.polynomial 68, [31, 58, 9, 59, 26], ⟨236, true, (2973/20000)⟩⟩, ⟨.polynomial 69, [16, 59, 19, 60, 27], ⟨346, true, (23451/125000)⟩⟩, ⟨.polynomial 100, [16, 60, 39, 61, 28], ⟨356, true, (85197/500000)⟩⟩, ⟨.polynomial 70, [62, 35, 7, 60, 46], ⟨368, true, (26621/250000)⟩⟩]
def state97 : List Endpoint := [⟨368, true, (26621/250000)⟩, ⟨356, true, (85197/500000)⟩, ⟨346, true, (23451/125000)⟩, ⟨236, true, (2973/20000)⟩, ⟨36, true, (62859/500000)⟩, ⟨689, true, (2569/8000)⟩, ⟨569, true, (84807/250000)⟩, ⟨139, true, (434651/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 90, [40, 65, 45, 14, 55], ⟨245, true, (234867/1000000)⟩⟩, ⟨.polynomial 71, [74, 20, 17, 36, 53], ⟨13, true, (256801/1000000)⟩⟩, ⟨.polynomial 72, [0, 61, 18, 39, 52], ⟨17, true, (17749/100000)⟩⟩, ⟨.polynomial 11, [38, 62, 15, 40, 53], ⟨127, true, (61173/200000)⟩⟩, ⟨.polynomial 92, [45, 63, 41, 50, 32], ⟨157, true, (36603/250000)⟩⟩, ⟨.polynomial 98, [47, 61, 25, 62, 43], ⟨279, true, (202171/1000000)⟩⟩, ⟨.polynomial 93, [64, 23, 13, 77, 15, 3, 55], ⟨79, true, (17673/100000)⟩⟩, ⟨.polynomial 19, [70, 50, 69, 19, 44, 75, 60], ⟨167, true, (177169/1000000)⟩⟩]
def state98 : List Endpoint := [⟨167, true, (177169/1000000)⟩, ⟨79, true, (17673/100000)⟩, ⟨279, true, (202171/1000000)⟩, ⟨157, true, (36603/250000)⟩, ⟨127, true, (61173/200000)⟩, ⟨17, true, (17749/100000)⟩, ⟨13, true, (256801/1000000)⟩, ⟨245, true, (234867/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 75, [74, 6, 77, 43, 47, 71, 56], ⟨26, true, (146781/1000000)⟩⟩, ⟨.polynomial 76, [8, 72, 43, 44, 77, 27, 59], ⟨256, true, (176623/1000000)⟩⟩, ⟨.polynomial 77, [9, 47, 56, 45, 77, 29, 59], ⟨247, true, (234379/1000000)⟩⟩, ⟨.polynomial 101, [1, 48, 42, 46, 78, 74, 60], ⟨267, true, (138991/1000000)⟩⟩, ⟨.polynomial 79, [2, 19, 18, 47, 22, 75, 61], ⟨269, true, (298709/1000000)⟩⟩, ⟨.polynomial 80, [71, 35, 20, 59, 22, 72, 62], ⟨479, true, (65841/500000)⟩⟩, ⟨.polynomial 102, [33, 45, 73, 15, 51, 48, 38], ⟨347, true, (130667/500000)⟩⟩, ⟨.polynomial 81, [30, 10, 34, 82, 50, 61, 67], ⟨357, true, (208767/1000000)⟩⟩]
def state99 : List Endpoint := [⟨357, true, (208767/1000000)⟩, ⟨347, true, (130667/500000)⟩, ⟨479, true, (65841/500000)⟩, ⟨269, true, (298709/1000000)⟩, ⟨267, true, (138991/1000000)⟩, ⟨247, true, (234379/1000000)⟩, ⟨256, true, (176623/1000000)⟩, ⟨26, true, (146781/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨357, true, (208767/1000000)⟩, ⟨347, true, (130667/500000)⟩, ⟨479, true, (65841/500000)⟩, ⟨269, true, (298709/1000000)⟩, ⟨267, true, (138991/1000000)⟩, ⟨247, true, (234379/1000000)⟩, ⟨256, true, (176623/1000000)⟩, ⟨26, true, (146781/1000000)⟩, ⟨167, true, (177169/1000000)⟩, ⟨79, true, (17673/100000)⟩, ⟨279, true, (202171/1000000)⟩, ⟨157, true, (36603/250000)⟩, ⟨127, true, (61173/200000)⟩, ⟨17, true, (17749/100000)⟩, ⟨368, true, (26621/250000)⟩, ⟨356, true, (85197/500000)⟩, ⟨346, true, (23451/125000)⟩, ⟨236, true, (2973/20000)⟩, ⟨36, true, (62859/500000)⟩, ⟨689, true, (2569/8000)⟩, ⟨569, true, (84807/250000)⟩, ⟨139, true, (434651/1000000)⟩, ⟨248, true, (340387/1000000)⟩, ⟨134, true, (376987/500000)⟩, ⟨289, true, (36853/50000)⟩, ⟨579, true, (16431/125000)⟩, ⟨468, true, (154387/1000000)⟩, ⟨457, false, (77973/500000)⟩, ⟨247, false, (93383/250000)⟩, ⟨137, true, (180683/500000)⟩, ⟨457, true, (116447/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨289, false, (172649/200000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨49, false, (30174859297/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 27, 35, 36, 39, 41, 43, 45, 53, 62, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 83, [7, 48, 45], ⟨28, true, (332781/1000000)⟩⟩, ⟨.polynomial 85, [19, 49, 15], ⟨38, true, (162601/500000)⟩⟩, ⟨.polynomial 30, [52, 15, 41], ⟨14, true, (36349/100000)⟩⟩, ⟨.polynomial 31, [20, 50, 19], ⟨234, true, (214629/500000)⟩⟩, ⟨.polynomial 32, [21, 10, 19], ⟨235, true, (495667/1000000)⟩⟩, ⟨.polynomial 86, [22, 9, 47], ⟨237, true, (380641/1000000)⟩⟩, ⟨.polynomial 33, [23, 9, 47], ⟨239, true, (540359/1000000)⟩⟩, ⟨.polynomial 105, [35, 53, 34], ⟨245, false, (218239/500000)⟩⟩]
def state100 : List Endpoint := [⟨245, false, (218239/500000)⟩, ⟨239, true, (540359/1000000)⟩, ⟨237, true, (380641/1000000)⟩, ⟨235, true, (495667/1000000)⟩, ⟨234, true, (214629/500000)⟩, ⟨14, true, (36349/100000)⟩, ⟨38, true, (162601/500000)⟩, ⟨28, true, (332781/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 95, [13, 20, 47], ⟨124, true, (158311/250000)⟩⟩, ⟨.polynomial 106, [55, 19, 34], ⟨259, true, (426619/1000000)⟩⟩, ⟨.polynomial 96, [55, 13, 42], ⟨689, false, (29471/62500)⟩⟩, ⟨.polynomial 107, [11, 40, 22], ⟨135, true, (143309/200000)⟩⟩, ⟨.polynomial 36, [12, 52, 37], ⟨359, true, (86643/200000)⟩⟩, ⟨.polynomial 37, [56, 55, 21], ⟨137, true, (363169/1000000)⟩⟩, ⟨.polynomial 44, [10], ⟨123, true, (214629/500000)⟩⟩, ⟨.polynomial 104, [3], ⟨345, false, (56691/200000)⟩⟩]
def state101 : List Endpoint := [⟨345, false, (56691/200000)⟩, ⟨123, true, (214629/500000)⟩, ⟨137, true, (363169/1000000)⟩, ⟨359, true, (86643/200000)⟩, ⟨135, true, (143309/200000)⟩, ⟨689, false, (29471/62500)⟩, ⟨259, true, (426619/1000000)⟩, ⟨124, true, (158311/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [51, 18, 25, 66, 64, 42, 35], ⟨678, true, (8469/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 33, 64, 34, 63, 17, 47], ⟨567, true, (72/625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [51, 57, 30, 23, 3, 49], ⟨137, false, (250027/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [50, 58, 5, 20, 4, 10], ⟨127, true, (309177/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [1, 28, 62, 63, 5, 14], ⟨236, true, (4707/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 29, 63, 64, 44, 22], ⟨346, true, (94413/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [11, 58, 59, 5, 25, 46], ⟨279, true, (102141/500000)⟩⟩]
def state102 : List Endpoint := [⟨279, true, (102141/500000)⟩, ⟨346, true, (94413/500000)⟩, ⟨236, true, (4707/31250)⟩, ⟨127, true, (309177/1000000)⟩, ⟨137, false, (250027/500000)⟩, ⟨567, true, (72/625)⟩, ⟨678, true, (8469/62500)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-332781/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-162601/500000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-36349/100000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-214629/500000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-495667/1000000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-540359/1000000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-214629/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-340387/1000000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-36853/50000),[])]
def factor11 : Polynomial := [((-281761/500000),[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-426619/1000000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [((-143309/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor15 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-376987/500000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-86643/200000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-4707/31250),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-94413/500000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-380641/1000000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-363169/1000000),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-72/625),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-208767/1000000),[])]
def factor25 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-298709/1000000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-102141/500000),[])]
def factor27 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-309177/1000000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (3,7,9,1) [6] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[2, 9]), ((-449/1000),[])]
namespace CoordinateRelation43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor44 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-434651/1000000),[])]
def factor45 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor46 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-84807/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (332781/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((332781/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (162601/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((162601/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (36349/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((36349/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨234, true, (214629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((214629/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (495667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((495667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (540359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((540359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (214629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((214629/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (340387/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((340387/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (36853/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((36853/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, false, (218239/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,5)) ≤ (((218239/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (426619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((426619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (56691/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((56691/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (376987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((376987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (86643/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((86643/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (4707/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((4707/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (94413/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((94413/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (380641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((380641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (363169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((363169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (72/625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((72/625):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (208767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((208767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (298709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((298709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (102141/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((102141/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (309177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((309177/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,7,9,1) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation43.terms (by simpa [CoordinateRelation43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨139, true, (434651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((434651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (84807/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((84807/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((135473/500000),(239409/500000)), ((81743/500000),(268557/1000000)), ((2867/4000),(210731/250000)), ((2867/4000),(839799/1000000)), ((2867/4000),(210731/250000)), ((2867/4000),(839799/1000000)), ((493143/1000000),(40903/62500)), ((110649/500000),(5703/15625)), ((44251/100000),(303713/500000)), ((143969/250000),(374323/500000)), ((184581/200000),1), ((124209/500000),(217873/500000)), ((52481/200000),(409791/1000000)), ((907917/1000000),1)]

def box0 : Box := [((225229/1000000),(255057/500000)), ((28687/200000),(23783/62500)), ((79427/125000),(872509/1000000)), ((287161/500000),(872509/1000000)), ((287161/500000),(872509/1000000)), ((588719/1000000),(218401/250000)), ((402659/1000000),(713897/1000000)), ((6447/40000),(419597/1000000)), ((30873/100000),(169537/250000)), ((466291/1000000),(390223/500000)), ((386261/500000),1), ((189407/1000000),(487959/1000000)), ((28687/200000),(484587/1000000)), ((4669/6250),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(225229/1000000)⟩, ⟨1,1,true,(28687/200000)⟩, ⟨2,11,true,(189407/1000000)⟩, ⟨3,0,false,(255057/500000)⟩, ⟨3,5,true,(588719/1000000)⟩, ⟨4,12,true,(28687/200000)⟩, ⟨5,1,false,(23783/62500)⟩, ⟨5,2,true,(79427/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((225229/1000000),(255057/500000)), ((28687/200000),(6643/20000)), ((341897/500000),(872509/1000000)), ((588771/1000000),(872509/1000000)), ((287161/500000),(872509/1000000)), ((588771/1000000),(218401/250000)), ((402659/1000000),(713897/1000000)), ((6447/40000),(419597/1000000)), ((30873/100000),(169537/250000)), ((466291/1000000),(390223/500000)), ((176099/200000),1), ((189407/1000000),(475123/1000000)), ((28687/200000),(484587/1000000)), ((4669/6250),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(588771/1000000)⟩, ⟨6,1,false,(188421/500000)⟩, ⟨6,2,true,(319551/500000)⟩, ⟨7,1,false,(6643/20000)⟩, ⟨7,2,true,(341897/500000)⟩, ⟨8,5,true,(588771/1000000)⟩, ⟨9,11,false,(475123/1000000)⟩, ⟨10,10,true,(176099/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((225229/1000000),(255057/500000)), ((28687/200000),(6643/20000)), ((341897/500000),(863857/1000000)), ((698653/1000000),(872509/1000000)), ((306827/500000),(872509/1000000)), ((588771/1000000),(872441/1000000)), ((402659/1000000),(713897/1000000)), ((6447/40000),(419597/1000000)), ((30873/100000),(169537/250000)), ((466291/1000000),(390223/500000)), ((176099/200000),1), ((189407/1000000),(475123/1000000)), ((28687/200000),(219647/500000)), ((860483/1000000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(860483/1000000)⟩, ⟨11,4,true,(59733/100000)⟩, ⟨12,12,false,(44589/100000)⟩, ⟨13,2,false,(863857/1000000)⟩, ⟨14,4,true,(306827/500000)⟩, ⟨15,3,true,(698653/1000000)⟩, ⟨16,12,false,(219647/500000)⟩, ⟨17,5,false,(872441/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((225229/1000000),(255057/500000)), ((28687/200000),(6643/20000)), ((341897/500000),(863857/1000000)), ((698653/1000000),(872509/1000000)), ((306827/500000),(872509/1000000)), ((588771/1000000),(872441/1000000)), ((402659/1000000),(21717/31250)), ((209077/1000000),(419597/1000000)), ((83899/250000),(661843/1000000)), ((53597/100000),(390223/500000)), ((176099/200000),1), ((189407/1000000),(475123/1000000)), ((28687/200000),(219647/500000)), ((860483/1000000),1)]
def cutGroup3 : List Cut := [⟨18,7,true,(209077/1000000)⟩, ⟨19,6,false,(712913/1000000)⟩, ⟨20,9,true,(264179/500000)⟩, ⟨21,8,true,(83899/250000)⟩, ⟨21,9,true,(53597/100000)⟩, ⟨22,6,false,(21717/31250)⟩, ⟨23,8,false,(338783/500000)⟩, ⟨24,8,false,(661843/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((225229/1000000),(255057/500000)), ((28687/200000),(6643/20000)), ((341897/500000),(863857/1000000)), ((698653/1000000),(872509/1000000)), ((306827/500000),(872509/1000000)), ((588771/1000000),(872441/1000000)), ((5691/12500),(682091/1000000)), ((209077/1000000),(401643/1000000)), ((369663/1000000),(660353/1000000)), ((53597/100000),(779487/1000000)), ((176099/200000),1), ((189407/1000000),(475123/1000000)), ((28687/200000),(219647/500000)), ((860483/1000000),1)]
def cutGroup4 : List Cut := [⟨25,6,true,(13817/31250)⟩, ⟨26,8,true,(347717/1000000)⟩, ⟨27,9,false,(779487/1000000)⟩, ⟨28,7,false,(401643/1000000)⟩, ⟨29,6,true,(5691/12500)⟩, ⟨30,8,false,(660353/1000000)⟩, ⟨31,6,false,(682091/1000000)⟩, ⟨32,8,true,(369663/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((225229/1000000),(255057/500000)), ((28687/200000),(6643/20000)), ((341897/500000),(863843/1000000)), ((698653/1000000),(870907/1000000)), ((306827/500000),(863843/1000000)), ((698653/1000000),(870907/1000000)), ((5691/12500),(682091/1000000)), ((209077/1000000),(401643/1000000)), ((369663/1000000),(660353/1000000)), ((53597/100000),(779487/1000000)), ((176099/200000),1), ((189407/1000000),(475123/1000000)), ((72017/500000),(219647/500000)), ((860483/1000000),1)]
def cutGroup5 : List Cut := [⟨33,3,false,(872441/1000000)⟩, ⟨33,5,true,(698653/1000000)⟩, ⟨34,4,false,(863857/1000000)⟩, ⟨35,2,false,(863843/1000000)⟩, ⟨36,4,false,(863843/1000000)⟩, ⟨37,3,false,(870907/1000000)⟩, ⟨38,5,false,(870907/1000000)⟩, ⟨39,12,true,(72017/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((65497/250000),(255057/500000)), ((152729/1000000),(6643/20000)), ((698653/1000000),(863843/1000000)), ((698653/1000000),(863843/1000000)), ((698653/1000000),(863843/1000000)), ((698653/1000000),(870907/1000000)), ((5691/12500),(682091/1000000)), ((209077/1000000),(401643/1000000)), ((195407/500000),(660353/1000000)), ((53597/100000),(779487/1000000)), ((176099/200000),1), ((61361/250000),(475123/1000000)), ((72017/500000),(219647/500000)), ((860483/1000000),1)]
def cutGroup6 : List Cut := [⟨40,1,true,(72017/500000)⟩, ⟨41,3,false,(863843/1000000)⟩, ⟨41,4,true,(698653/1000000)⟩, ⟨42,8,true,(195407/500000)⟩, ⟨43,2,true,(698653/1000000)⟩, ⟨0,0,true,(65497/250000)⟩, ⟨1,1,true,(152729/1000000)⟩, ⟨2,11,true,(61361/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((65497/250000),(507417/1000000)), ((152729/1000000),(80871/250000)), ((698653/1000000),(212403/250000)), ((698653/1000000),(863843/1000000)), ((698653/1000000),(863843/1000000)), ((698653/1000000),(870907/1000000)), ((5691/12500),(682091/1000000)), ((209077/1000000),(401643/1000000)), ((195407/500000),(660353/1000000)), ((53597/100000),(779487/1000000)), ((889789/1000000),1), ((61361/250000),(231049/500000)), ((152729/1000000),(54653/125000)), ((434961/500000),1)]
def cutGroup7 : List Cut := [⟨3,0,false,(507417/1000000)⟩, ⟨4,12,true,(152729/1000000)⟩, ⟨7,1,false,(80871/250000)⟩, ⟨9,11,false,(231049/500000)⟩, ⟨10,10,true,(889789/1000000)⟩, ⟨10,13,true,(434961/500000)⟩, ⟨12,12,false,(54653/125000)⟩, ⟨13,2,false,(212403/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((65497/250000),(507417/1000000)), ((152729/1000000),(80871/250000)), ((698653/1000000),(212403/250000)), ((703537/1000000),(863843/1000000)), ((698653/1000000),(863843/1000000)), ((698653/1000000),(211771/250000)), ((5691/12500),(682091/1000000)), ((216139/1000000),(401643/1000000)), ((195407/500000),(660353/1000000)), ((109241/200000),(779487/1000000)), ((891933/1000000),1), ((61361/250000),(231049/500000)), ((255667/1000000),(107657/250000)), ((895499/1000000),1)]
def cutGroup8 : List Cut := [⟨13,10,true,(891933/1000000)⟩, ⟨15,3,true,(703537/1000000)⟩, ⟨16,12,false,(107657/250000)⟩, ⟨44,12,true,(255667/1000000)⟩, ⟨17,5,false,(211771/250000)⟩, ⟨17,13,true,(895499/1000000)⟩, ⟨18,7,true,(216139/1000000)⟩, ⟨20,9,true,(109241/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((65497/250000),(507417/1000000)), ((152729/1000000),(80871/250000)), ((698653/1000000),(212403/250000)), ((703537/1000000),(863843/1000000)), ((698653/1000000),(863843/1000000)), ((698653/1000000),(211771/250000)), ((236843/500000),(27113/40000)), ((216139/1000000),(392951/1000000)), ((426647/1000000),(325969/500000)), ((558113/1000000),(76501/100000)), ((891933/1000000),1), ((61361/250000),(231049/500000)), ((255667/1000000),(107657/250000)), ((895499/1000000),1)]
def cutGroup9 : List Cut := [⟨21,8,true,(421513/1000000)⟩, ⟨21,9,true,(558113/1000000)⟩, ⟨22,6,false,(27113/40000)⟩, ⟨45,8,true,(426647/1000000)⟩, ⟨24,8,false,(325969/500000)⟩, ⟨25,6,true,(236843/500000)⟩, ⟨27,9,false,(76501/100000)⟩, ⟨28,7,false,(392951/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((65497/250000),(507417/1000000)), ((152729/1000000),(80871/250000)), ((698653/1000000),(845423/1000000)), ((703537/1000000),(210577/250000)), ((698653/1000000),(845423/1000000)), ((703537/1000000),(211771/250000)), ((236843/500000),(333027/500000)), ((216139/1000000),(392951/1000000)), ((426647/1000000),(128773/200000)), ((558113/1000000),(76501/100000)), ((891933/1000000),1), ((61361/250000),(231049/500000)), ((255667/1000000),(107657/250000)), ((895499/1000000),1)]
def cutGroup10 : List Cut := [⟨30,8,false,(128773/200000)⟩, ⟨31,6,false,(333027/500000)⟩, ⟨33,3,false,(211771/250000)⟩, ⟨33,5,true,(703537/1000000)⟩, ⟨34,4,false,(212403/250000)⟩, ⟨35,2,false,(845423/1000000)⟩, ⟨36,4,false,(845423/1000000)⟩, ⟨37,3,false,(210577/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((135473/500000),(239409/500000)), ((10173/62500),(80871/250000)), ((703537/1000000),(845423/1000000)), ((703537/1000000),(210577/250000)), ((703537/1000000),(845423/1000000)), ((703537/1000000),(210577/250000)), ((236843/500000),(333027/500000)), ((216139/1000000),(392951/1000000)), ((426647/1000000),(128773/200000)), ((558113/1000000),(76501/100000)), ((891933/1000000),1), ((124209/500000),(231049/500000)), ((255667/1000000),(107657/250000)), ((895499/1000000),1)]
def cutGroup11 : List Cut := [⟨38,5,false,(210577/250000)⟩, ⟨40,1,true,(2504/15625)⟩, ⟨41,4,true,(703537/1000000)⟩, ⟨43,2,true,(703537/1000000)⟩, ⟨0,0,true,(135473/500000)⟩, ⟨1,1,true,(10173/62500)⟩, ⟨2,11,true,(124209/500000)⟩, ⟨3,0,false,(239409/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((135473/500000),(239409/500000)), ((10173/62500),(268557/1000000)), ((703537/1000000),(421703/500000)), ((2867/4000),(210577/250000)), ((703537/1000000),(845423/1000000)), ((703537/1000000),(210577/250000)), ((236843/500000),(333027/500000)), ((216139/1000000),(392951/1000000)), ((426647/1000000),(128773/200000)), ((558113/1000000),(76501/100000)), ((184581/200000),1), ((124209/500000),(217873/500000)), ((255667/1000000),(104701/250000)), ((907917/1000000),1)]
def cutGroup12 : List Cut := [⟨7,1,false,(38133/125000)⟩, ⟨9,11,false,(217873/500000)⟩, ⟨10,1,false,(268557/1000000)⟩, ⟨10,10,true,(184581/200000)⟩, ⟨10,13,true,(907917/1000000)⟩, ⟨12,12,false,(104701/250000)⟩, ⟨13,2,false,(421703/500000)⟩, ⟨15,3,true,(2867/4000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((135473/500000),(239409/500000)), ((10173/62500),(268557/1000000)), ((703537/1000000),(421703/500000)), ((2867/4000),(210577/250000)), ((703537/1000000),(845423/1000000)), ((703537/1000000),(420243/500000)), ((236843/500000),(333027/500000)), ((110649/500000),(392951/1000000)), ((44251/100000),(128773/200000)), ((143969/250000),(76501/100000)), ((184581/200000),1), ((124209/500000),(217873/500000)), ((52481/200000),(409791/1000000)), ((907917/1000000),1)]
def cutGroup13 : List Cut := [⟨16,12,false,(25763/62500)⟩, ⟨44,12,true,(52481/200000)⟩, ⟨17,5,false,(420243/500000)⟩, ⟨18,7,true,(110649/500000)⟩, ⟨46,12,false,(409791/1000000)⟩, ⟨20,9,true,(559241/1000000)⟩, ⟨21,8,true,(44251/100000)⟩, ⟨21,9,true,(143969/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((135473/500000),(239409/500000)), ((10173/62500),(268557/1000000)), ((703537/1000000),(421703/500000)), ((2867/4000),(210577/250000)), ((703537/1000000),(845423/1000000)), ((703537/1000000),(420243/500000)), ((493143/1000000),(664117/1000000)), ((110649/500000),(5703/15625)), ((44251/100000),(303713/500000)), ((143969/250000),(374323/500000)), ((184581/200000),1), ((124209/500000),(217873/500000)), ((52481/200000),(409791/1000000)), ((907917/1000000),1)]
def cutGroup14 : List Cut := [⟨22,6,false,(664117/1000000)⟩, ⟨23,8,false,(160693/250000)⟩, ⟨24,8,false,(636183/1000000)⟩, ⟨25,6,true,(241763/500000)⟩, ⟨27,9,false,(374323/500000)⟩, ⟨28,7,false,(5703/15625)⟩, ⟨29,6,true,(493143/1000000)⟩, ⟨30,8,false,(303713/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((135473/500000),(239409/500000)), ((10173/62500),(268557/1000000)), ((703537/1000000),(210731/250000)), ((2867/4000),(839799/1000000)), ((703537/1000000),(210731/250000)), ((2867/4000),(839799/1000000)), ((493143/1000000),(40903/62500)), ((110649/500000),(5703/15625)), ((44251/100000),(303713/500000)), ((143969/250000),(374323/500000)), ((184581/200000),1), ((124209/500000),(217873/500000)), ((52481/200000),(409791/1000000)), ((907917/1000000),1)]
def cutGroup15 : List Cut := [⟨31,6,false,(40903/62500)⟩, ⟨33,3,false,(420243/500000)⟩, ⟨33,5,true,(2867/4000)⟩, ⟨34,4,false,(421703/500000)⟩, ⟨35,2,false,(210731/250000)⟩, ⟨36,4,false,(210731/250000)⟩, ⟨37,3,false,(839799/1000000)⟩, ⟨38,5,false,(839799/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def cutGroup16 : List Cut := [⟨40,1,true,(81743/500000)⟩, ⟨41,4,true,(2867/4000)⟩, ⟨43,2,true,(2867/4000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck16
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS hQRS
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  exact coordinate_bounds p hbox hs hstate102


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-9527978247/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7036201867/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-241475679687/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-10863510421/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-39653756271/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27226992051/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-233541249/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-110201571243/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-139668171841/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-114581248787/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-136834438303/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-25760431869/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-19642113969/125000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-56752194083/500000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-9070138127/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((8512550697/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-100049996043/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((339719/500000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (3,9,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨189, false, (118792059653/250000000000)⟩, ⟨159, false, (657728027/4000000000)⟩, ⟨389, false, (48122901637/100000000000)⟩, ⟨139, false, (2129903689/4000000000)⟩, ⟨138, false, (2200776049/4000000000)⟩, ⟨359, false, (580519/1000000)⟩, ⟨135, false, (210731/250000)⟩, ⟨349, false, (132961695331/200000000000)⟩, ⟨134, false, (839799/1000000)⟩, ⟨345, false, (1133/4000)⟩, ⟨289, false, (405970369929/500000000000)⟩, ⟨259, false, (580519/1000000)⟩, ⟨125, false, (750909832233/1000000000000)⟩, ⟨249, false, (3062455227/4000000000)⟩, ⟨124, false, (839799/1000000)⟩, ⟨239, false, (339719/500000)⟩, ⟨238, false, (74015597687/250000000000)⟩, ⟨234, false, (285295676481/500000000000)⟩, ⟨89, false, (5767857591/7812500000)⟩, ⟨49, false, (30603640069/50000000000)⟩, ⟨45, false, (409523983/1000000000)⟩, ⟨35, false, (210731/250000)⟩, ⟨34, false, (195774387111/250000000000)⟩, ⟨28, false, (1842876293/3906250000)⟩, ⟨25, false, (271787129103/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (158183645709/1000000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (313444241/800000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (32484640071/250000000000)⟩, ⟨145, true, (160201/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (2614027013/25000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2867/4000)⟩, ⟨349, true, (226530024221/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2867/4000)⟩, ⟨345, true, (39269/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (139668171841/500000000000)⟩, ⟨258, true, (202034938609/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (109096272453/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2867/4000)⟩, ⟨245, true, (249090167767/1000000000000)⟩, ⟨239, true, (406922043981/1000000000000)⟩, ⟨238, true, (55669604337/500000000000)⟩, ⟨123, true, (1284969331/4000000000)⟩, ⟨235, true, (448193/1000000)⟩, ⟨89, true, (81463984151/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (2632182233/25000000000)⟩, ⟨58, true, (51187332971/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (21660047277/50000000000)⟩, ⟨13, true, (170537761/1000000000)⟩, ⟨35, true, (2867/4000)⟩, ⟨34, true, (590476017/1000000000)⟩, ⟨29, true, (43808356509/250000000000)⟩, ⟨27, true, (4243702511/25000000000)⟩, ⟨26, true, (60140902671/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (60718050289/500000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (118792059653/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((118792059653/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (657728027/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((657728027/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (48122901637/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((48122901637/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (2129903689/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((2129903689/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (2200776049/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((2200776049/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (580519/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((580519/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (210731/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((210731/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (132961695331/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((132961695331/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (839799/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((839799/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1133/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1133/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (405970369929/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((405970369929/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (580519/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((580519/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (750909832233/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((750909832233/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (3062455227/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((3062455227/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (839799/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((839799/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (339719/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((339719/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (74015597687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((74015597687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (285295676481/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((285295676481/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (5767857591/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((5767857591/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (30603640069/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((30603640069/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (409523983/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((409523983/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (210731/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((210731/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (195774387111/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((195774387111/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1842876293/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1842876293/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (271787129103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((271787129103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (158183645709/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-158183645709/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (313444241/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-313444241/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (32484640071/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-32484640071/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (160201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-160201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,7,8) false (2614027013/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-2614027013/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (2867/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-2867/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (226530024221/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-226530024221/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (2867/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2867/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (39269/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-39269/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (139668171841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-139668171841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (202034938609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-202034938609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (109096272453/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-109096272453/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2867/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2867/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (249090167767/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-249090167767/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (406922043981/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-406922043981/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,8) true (55669604337/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 false
              [(-1,[2, 11]), (1,[1, 11])] ((-55669604337/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,1) true (1284969331/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-1284969331/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (448193/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-448193/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (81463984151/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-81463984151/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (2632182233/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-2632182233/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (51187332971/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-51187332971/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (21660047277/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-21660047277/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (170537761/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-170537761/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (2867/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2867/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (590476017/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-590476017/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (43808356509/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-43808356509/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (4243702511/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-4243702511/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (60140902671/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-60140902671/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,3) true (60718050289/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 false
              [(1,[0, 1]), (-1,[0, 2])] ((-60718050289/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(-1,[13, 369]), (1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (1,[236, 139]), (-1,[239, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 4 7 8
def clause : Clause := [[(-1,[47, 289]), (-1,[478, 29]), (1,[78, 249]), (-1,[48, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 4 0 5 6 8
def clause : Clause := [[(-1,[56, 348]), (1,[568, 34]), (-1,[68, 345]), (-1,[58, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(1,[26, 138]), (-1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 8 0 2 5 7
def clause : Clause := [[(1,[25, 478]), (-1,[257, 48]), (-1,[57, 248]), (-1,[27, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,7,4,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(-1,[237, 457]), (1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (-1,[147, 567]), (1,[467, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [[(1,[245, 78]), (-1,[458, 27]), (-1,[258, 47]), (-1,[248, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (1,[267]), (-1,[247]), (1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,6,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 69, 55], ⟨25, true, (88937/250000)⟩⟩, ⟨.polynomial 1, [79, 67, 53], ⟨28, true, (306281/1000000)⟩⟩, ⟨.polynomial 1, [25, 68, 54], ⟨26, false, (285777/1000000)⟩⟩, ⟨.polynomial 2, [73, 70, 37], ⟨14, true, (291287/1000000)⟩⟩, ⟨.polynomial 3, [49, 46, 33], ⟨139, true, (344183/1000000)⟩⟩, ⟨.polynomial 3, [8, 50, 47], ⟨169, false, (86619/250000)⟩⟩, ⟨.polynomial 4, [47, 46, 31], ⟨389, true, (290561/1000000)⟩⟩, ⟨.polynomial 4, [9, 47, 32], ⟨378, false, (29523/100000)⟩⟩]
def state0 : List Endpoint := [⟨378, false, (29523/100000)⟩, ⟨389, true, (290561/1000000)⟩, ⟨169, false, (86619/250000)⟩, ⟨139, true, (344183/1000000)⟩, ⟨14, true, (291287/1000000)⟩, ⟨26, false, (285777/1000000)⟩, ⟨28, true, (306281/1000000)⟩, ⟨25, true, (88937/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 5, [68, 61, 67, 63, 20], ⟨247, true, (18143/100000)⟩⟩, ⟨.polynomial 6, [82, 51, 81, 54, 12], ⟨36, true, (52723/500000)⟩⟩, ⟨.polynomial 7, [73, 52, 71, 55, 13], ⟨236, true, (63589/500000)⟩⟩, ⟨.polynomial 8, [60, 53, 58, 56, 14], ⟨346, true, (102157/500000)⟩⟩, ⟨.polynomial 9, [87, 48, 83, 60, 21], ⟨48, true, (71369/250000)⟩⟩, ⟨.polynomial 10, [62, 49, 61, 52, 22], ⟨148, true, (28793/100000)⟩⟩, ⟨.polynomial 11, [62, 49, 61, 50, 23], ⟨489, true, (22411/125000)⟩⟩, ⟨.polynomial 12, [89, 70, 84, 79, 39], ⟨357, true, (199309/1000000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (199309/1000000)⟩, ⟨489, true, (22411/125000)⟩, ⟨148, true, (28793/100000)⟩, ⟨48, true, (71369/250000)⟩, ⟨346, true, (102157/500000)⟩, ⟨236, true, (63589/500000)⟩, ⟨36, true, (52723/500000)⟩, ⟨247, true, (18143/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [85, 70, 84, 71, 40], ⟨578, true, (39177/250000)⟩⟩, ⟨.polynomial 14, [96, 66, 13, 80, 31], ⟨13, true, (190797/1000000)⟩⟩, ⟨.polynomial 15, [63, 48, 60, 51, 12], ⟨356, true, (36011/200000)⟩⟩, ⟨.polynomial 16, [3, 44, 59, 2, 11], ⟨579, true, (28037/250000)⟩⟩, ⟨.polynomial 17, [92, 45, 85, 60, 22], ⟨79, true, (32487/200000)⟩⟩, ⟨.polynomial 18, [82, 46, 72, 61, 23], ⟨279, true, (106379/500000)⟩⟩, ⟨.polynomial 19, [69, 47, 62, 7, 24], ⟨479, true, (30551/250000)⟩⟩, ⟨.polynomial 20, [83, 13, 61, 103, 81, 97, 45], ⟨256, true, (13881/100000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (13881/100000)⟩, ⟨479, true, (30551/250000)⟩, ⟨279, true, (106379/500000)⟩, ⟨79, true, (32487/200000)⟩, ⟨579, true, (28037/250000)⟩, ⟨356, true, (36011/200000)⟩, ⟨13, true, (190797/1000000)⟩, ⟨578, true, (39177/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [12, 23, 82, 98, 13, 95, 41], ⟨56, true, (38299/125000)⟩⟩, ⟨.polynomial 22, [70, 16, 68, 84, 69, 83, 42], ⟨167, true, (191867/1000000)⟩⟩, ⟨.polynomial 23, [71, 82, 68, 85, 21, 84, 43], ⟨169, true, (261827/1000000)⟩⟩, ⟨.polynomial 23, [72, 83, 69, 86, 22, 85, 21], ⟨234, true, (107797/250000)⟩⟩, ⟨.polynomial 24, [53, 92, 21, 83, 68, 82, 39], ⟨378, true, (91541/500000)⟩⟩, ⟨.polynomial 25, [63, 83, 57, 89, 15, 84, 41], ⟨478, true, (116553/1000000)⟩⟩, ⟨.polynomial 26, [55, 6, 56, 85, 57, 84, 41], ⟨678, true, (65833/500000)⟩⟩, ⟨.polynomial 27, [101, 82, 1, 107, 18, 9, 44], ⟨78, true, (190309/1000000)⟩⟩]
def state3 : List Endpoint := [⟨78, true, (190309/1000000)⟩, ⟨678, true, (65833/500000)⟩, ⟨478, true, (116553/1000000)⟩, ⟨378, true, (91541/500000)⟩, ⟨234, true, (107797/250000)⟩, ⟨169, true, (261827/1000000)⟩, ⟨167, true, (191867/1000000)⟩, ⟨56, true, (38299/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [7, 80, 98, 82, 100, 20, 54], ⟨568, true, (188591/1000000)⟩⟩, ⟨.polynomial 29, [85, 15, 99, 96, 31, 78, 37], ⟨26, true, (138321/1000000)⟩⟩, ⟨.polynomial 30, [94, 79, 72, 97, 92, 80, 42], ⟨256, true, (78331/500000)⟩⟩, ⟨.polynomial 31, [95, 79, 72, 98, 90, 84, 41], ⟨247, true, (24621/125000)⟩⟩, ⟨.polynomial 32, [35, 76, 91, 108, 105, 97, 41], ⟨27, true, (9579/50000)⟩⟩, ⟨.polynomial 33, [33, 77, 71, 109, 107, 32, 44], ⟨17, true, (18687/125000)⟩⟩, ⟨.polynomial 34, [96, 31, 90, 85, 95, 80, 53], ⟨468, true, (69987/500000)⟩⟩, ⟨.polynomial 35, [94, 26, 108, 96, 2, 75, 63], ⟨478, true, (129353/1000000)⟩⟩]
def state4 : List Endpoint := [⟨478, true, (129353/1000000)⟩, ⟨468, true, (69987/500000)⟩, ⟨17, true, (18687/125000)⟩, ⟨27, true, (9579/50000)⟩, ⟨247, true, (24621/125000)⟩, ⟨256, true, (78331/500000)⟩, ⟨26, true, (138321/1000000)⟩, ⟨568, true, (188591/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨478, true, (129353/1000000)⟩, ⟨468, true, (69987/500000)⟩, ⟨17, true, (18687/125000)⟩, ⟨27, true, (9579/50000)⟩, ⟨247, true, (24621/125000)⟩, ⟨256, true, (78331/500000)⟩, ⟨26, true, (138321/1000000)⟩, ⟨568, true, (188591/1000000)⟩, ⟨78, true, (190309/1000000)⟩, ⟨678, true, (65833/500000)⟩, ⟨378, true, (91541/500000)⟩, ⟨234, true, (107797/250000)⟩, ⟨169, true, (261827/1000000)⟩, ⟨167, true, (191867/1000000)⟩, ⟨479, true, (30551/250000)⟩, ⟨279, true, (106379/500000)⟩, ⟨79, true, (32487/200000)⟩, ⟨579, true, (28037/250000)⟩, ⟨356, true, (36011/200000)⟩, ⟨48, true, (71369/250000)⟩, ⟨346, true, (102157/500000)⟩, ⟨236, true, (63589/500000)⟩, ⟨36, true, (52723/500000)⟩, ⟨26, false, (285777/1000000)⟩, ⟨189, false, (118792059653/250000000000)⟩, ⟨159, false, (657728027/4000000000)⟩, ⟨389, false, (48122901637/100000000000)⟩, ⟨139, false, (2129903689/4000000000)⟩, ⟨138, false, (2200776049/4000000000)⟩, ⟨359, false, (580519/1000000)⟩, ⟨135, false, (210731/250000)⟩, ⟨134, false, (839799/1000000)⟩, ⟨289, false, (405970369929/500000000000)⟩, ⟨259, false, (580519/1000000)⟩, ⟨249, false, (3062455227/4000000000)⟩, ⟨124, false, (839799/1000000)⟩, ⟨239, false, (339719/500000)⟩, ⟨238, false, (74015597687/250000000000)⟩, ⟨234, false, (285295676481/500000000000)⟩, ⟨89, false, (5767857591/7812500000)⟩, ⟨49, false, (30603640069/50000000000)⟩, ⟨45, false, (409523983/1000000000)⟩, ⟨35, false, (210731/250000)⟩, ⟨34, false, (195774387111/250000000000)⟩, ⟨28, false, (1842876293/3906250000)⟩, ⟨25, false, (271787129103/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (160201/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2867/4000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2867/4000)⟩, ⟨345, true, (39269/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (139668171841/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2867/4000)⟩, ⟨245, true, (249090167767/1000000000000)⟩, ⟨238, true, (55669604337/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (51187332971/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (2867/4000)⟩, ⟨34, true, (590476017/1000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (60718050289/500000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 27, 28, 29, 30, 37, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 71, 72, 74, 75, 76, 79, 80, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 95, 98, 99, 100, 102, 106, 108, 109, 110, 111, 114, 115, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [62, 13, 54, 57, 61, 49, 30], ⟨467, true, (132507/1000000)⟩⟩, ⟨.polynomial 37, [4, 74, 67], ⟨25, true, (18879/50000)⟩⟩, ⟨.polynomial 38, [8, 73, 66], ⟨28, true, (324321/1000000)⟩⟩, ⟨.polynomial 39, [77, 5, 54], ⟨14, true, (41937/125000)⟩⟩, ⟨.polynomial 40, [25, 9, 22], ⟨235, true, (92779/200000)⟩⟩, ⟨.polynomial 41, [72, 69, 6], ⟨248, true, (162987/500000)⟩⟩, ⟨.polynomial 42, [11, 70, 13], ⟨258, true, (438253/1000000)⟩⟩, ⟨.polynomial 43, [73, 22, 24], ⟨259, true, (208953/500000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (208953/500000)⟩, ⟨258, true, (438253/1000000)⟩, ⟨248, true, (162987/500000)⟩, ⟨235, true, (92779/200000)⟩, ⟨14, true, (41937/125000)⟩, ⟨28, true, (324321/1000000)⟩, ⟨25, true, (18879/50000)⟩, ⟨467, true, (132507/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [66, 65, 21], ⟨137, true, (377867/1000000)⟩⟩, ⟨.polynomial 45, [19, 64, 55], ⟨389, true, (184541/500000)⟩⟩, ⟨.polynomial 46, [61, 9, 23], ⟨146, true, (208687/500000)⟩⟩, ⟨.polynomial 47, [62, 11, 59], ⟨148, true, (315353/1000000)⟩⟩, ⟨.polynomial 48, [11, 26, 59], ⟨469, true, (347711/1000000)⟩⟩, ⟨.polynomial 49, [62, 30, 60], ⟨569, true, (74537/250000)⟩⟩, ⟨.polynomial 50, [23, 61, 60], ⟨689, true, (158833/500000)⟩⟩, ⟨.polynomial 51, [18, 38], ⟨67, true, (138061/1000000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (138061/1000000)⟩, ⟨689, true, (158833/500000)⟩, ⟨569, true, (74537/250000)⟩, ⟨469, true, (347711/1000000)⟩, ⟨148, true, (315353/1000000)⟩, ⟨146, true, (208687/500000)⟩, ⟨389, true, (184541/500000)⟩, ⟨137, true, (377867/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [12, 57], ⟨15, true, (201191/1000000)⟩⟩, ⟨.polynomial 53, [7, 46], ⟨358, true, (3991/25000)⟩⟩, ⟨.polynomial 54, [29], ⟨123, true, (107797/250000)⟩⟩, ⟨.polynomial 55, [2], ⟨13, true, (201191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [65, 86, 93, 23, 99, 62], ⟨37, false, (533717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [66, 87, 94, 24, 98, 32, 83], ⟨347, true, (69531/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 88, 95, 25, 98, 17], ⟨357, true, (50499/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 89, 96, 26, 42, 17, 76], ⟨478, true, (16579/100000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (16579/100000)⟩, ⟨357, true, (50499/250000)⟩, ⟨347, true, (69531/250000)⟩, ⟨37, false, (533717/1000000)⟩, ⟨13, true, (201191/1000000)⟩, ⟨123, true, (107797/250000)⟩, ⟨358, true, (3991/25000)⟩, ⟨15, true, (201191/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 90, 97, 27, 96, 17], ⟨578, true, (40639/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 89, 96, 31, 100, 94, 78], ⟨456, true, (32087/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 83, 10, 48, 98, 8, 1], ⟨568, true, (27699/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [67, 41, 43, 101, 24, 21, 90], ⟨278, true, (380929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 74, 44, 36, 103, 81, 80], ⟨457, true, (116429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 49, 96, 50, 27, 105, 104], ⟨56, true, (385647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 50, 97, 51, 108, 10, 26], ⟨16, true, (164683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 51, 98, 52, 97, 8, 2], ⟨567, true, (115987/1000000)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (115987/1000000)⟩, ⟨16, true, (164683/1000000)⟩, ⟨56, true, (385647/1000000)⟩, ⟨457, true, (116429/1000000)⟩, ⟨278, true, (380929/1000000)⟩, ⟨568, true, (27699/125000)⟩, ⟨456, true, (32087/200000)⟩, ⟨578, true, (40639/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨567, true, (115987/1000000)⟩, ⟨16, true, (164683/1000000)⟩, ⟨56, true, (385647/1000000)⟩, ⟨457, true, (116429/1000000)⟩, ⟨278, true, (380929/1000000)⟩, ⟨568, true, (27699/125000)⟩, ⟨456, true, (32087/200000)⟩, ⟨478, true, (16579/100000)⟩, ⟨357, true, (50499/250000)⟩, ⟨347, true, (69531/250000)⟩, ⟨13, true, (201191/1000000)⟩, ⟨123, true, (107797/250000)⟩, ⟨689, true, (158833/500000)⟩, ⟨569, true, (74537/250000)⟩, ⟨469, true, (347711/1000000)⟩, ⟨148, true, (315353/1000000)⟩, ⟨146, true, (208687/500000)⟩, ⟨389, true, (184541/500000)⟩, ⟨137, true, (377867/1000000)⟩, ⟨259, true, (208953/500000)⟩, ⟨248, true, (162987/500000)⟩, ⟨14, true, (41937/125000)⟩, ⟨25, true, (18879/50000)⟩, ⟨247, true, (24621/125000)⟩, ⟨256, true, (78331/500000)⟩, ⟨234, true, (107797/250000)⟩, ⟨169, true, (261827/1000000)⟩, ⟨167, true, (191867/1000000)⟩, ⟨279, true, (106379/500000)⟩, ⟨346, true, (102157/500000)⟩, ⟨189, false, (118792059653/250000000000)⟩, ⟨159, false, (657728027/4000000000)⟩, ⟨389, false, (48122901637/100000000000)⟩, ⟨139, false, (2129903689/4000000000)⟩, ⟨138, false, (2200776049/4000000000)⟩, ⟨359, false, (580519/1000000)⟩, ⟨135, false, (210731/250000)⟩, ⟨134, false, (839799/1000000)⟩, ⟨289, false, (405970369929/500000000000)⟩, ⟨259, false, (580519/1000000)⟩, ⟨249, false, (3062455227/4000000000)⟩, ⟨124, false, (839799/1000000)⟩, ⟨239, false, (339719/500000)⟩, ⟨238, false, (74015597687/250000000000)⟩, ⟨89, false, (5767857591/7812500000)⟩, ⟨35, false, (210731/250000)⟩, ⟨34, false, (195774387111/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (160201/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2867/4000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2867/4000)⟩, ⟨345, true, (39269/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (139668171841/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2867/4000)⟩, ⟨238, true, (55669604337/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2867/4000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (60718050289/500000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 36, 37, 43, 44, 45, 47, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 74, 75, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 105, 106, 108, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 51, 64, 23, 19, 52, 50], ⟨579, true, (6449/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [40, 0, 29, 66, 67, 7, 15], ⟨467, true, (158519/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,1, false⟩, [40, 49, 30, 6, 13, 36, 35], ⟨137, false, (214737/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,8, false⟩, [41, 50, 31, 7, 71, 20], ⟨378, true, (18591/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [41, 20, 62, 33, 15, 71], ⟨126, true, (29367/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [42, 56, 23, 14, 15, 26], ⟨17, true, (43309/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [43, 57, 24, 15, 31, 17], ⟨237, true, (336813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [44, 58, 25, 16, 44], ⟨347, false, (92233/250000)⟩⟩]
def state9 : List Endpoint := [⟨347, false, (92233/250000)⟩, ⟨237, true, (336813/1000000)⟩, ⟨17, true, (43309/250000)⟩, ⟨126, true, (29367/100000)⟩, ⟨378, true, (18591/100000)⟩, ⟨137, false, (214737/500000)⟩, ⟨467, true, (158519/1000000)⟩, ⟨579, true, (6449/50000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [45, 59, 26, 17, 70, 44], ⟨357, false, (299629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [46, 60, 27, 18, 46], ⟨147, false, (2872/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [47, 61, 28, 19, 69, 64], ⟨157, true, (30291/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [47, 0, 29, 19, 85, 33, 84], ⟨27, true, (225681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [48, 1, 30, 20, 84, 22], ⟨37, true, (184759/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [10, 40, 70, 71, 23, 0], ⟨36, true, (123583/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [11, 41, 71, 72, 60, 35, 85], ⟨46, false, (8779/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [12, 42, 72, 73, 26, 8], ⟨236, true, (33261/200000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (33261/200000)⟩, ⟨46, false, (8779/25000)⟩, ⟨36, true, (123583/1000000)⟩, ⟨37, true, (184759/500000)⟩, ⟨27, true, (225681/1000000)⟩, ⟨157, true, (30291/200000)⟩, ⟨147, false, (2872/15625)⟩, ⟨357, false, (299629/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 43, 73, 74, 77, 25], ⟨346, true, (215433/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [14, 44, 74, 75, 76, 25], ⟨356, true, (49737/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 45, 75, 76, 55, 8], ⟨146, false, (103179/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [16, 46, 76, 77, 11, 70], ⟨467, false, (94507/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [17, 47, 77, 78, 80, 35, 27], ⟨468, true, (156911/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [18, 48, 78, 79, 18], ⟨167, false, (121737/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [19, 49, 79, 80, 56, 71], ⟨168, false, (145887/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [56, 49, 79, 81, 59, 73], ⟨156, false, (266119/500000)⟩⟩]
def state11 : List Endpoint := [⟨156, false, (266119/500000)⟩, ⟨168, false, (145887/500000)⟩, ⟨167, false, (121737/500000)⟩, ⟨468, true, (156911/1000000)⟩, ⟨467, false, (94507/500000)⟩, ⟨146, false, (103179/200000)⟩, ⟨356, true, (49737/250000)⟩, ⟨346, true, (215433/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨156, false, (266119/500000)⟩, ⟨168, false, (145887/500000)⟩, ⟨167, false, (121737/500000)⟩, ⟨468, true, (156911/1000000)⟩, ⟨467, false, (94507/500000)⟩, ⟨146, false, (103179/200000)⟩, ⟨356, true, (49737/250000)⟩, ⟨346, true, (215433/1000000)⟩, ⟨236, true, (33261/200000)⟩, ⟨46, false, (8779/25000)⟩, ⟨36, true, (123583/1000000)⟩, ⟨27, true, (225681/1000000)⟩, ⟨157, true, (30291/200000)⟩, ⟨357, false, (299629/1000000)⟩, ⟨347, false, (92233/250000)⟩, ⟨17, true, (43309/250000)⟩, ⟨126, true, (29367/100000)⟩, ⟨378, true, (18591/100000)⟩, ⟨137, false, (214737/500000)⟩, ⟨467, true, (158519/1000000)⟩, ⟨567, true, (115987/1000000)⟩, ⟨16, true, (164683/1000000)⟩, ⟨56, true, (385647/1000000)⟩, ⟨457, true, (116429/1000000)⟩, ⟨568, true, (27699/125000)⟩, ⟨123, true, (107797/250000)⟩, ⟨689, true, (158833/500000)⟩, ⟨569, true, (74537/250000)⟩, ⟨137, true, (377867/1000000)⟩, ⟨248, true, (162987/500000)⟩, ⟨256, true, (78331/500000)⟩, ⟨169, true, (261827/1000000)⟩, ⟨167, true, (191867/1000000)⟩, ⟨189, false, (118792059653/250000000000)⟩, ⟨159, false, (657728027/4000000000)⟩, ⟨389, false, (48122901637/100000000000)⟩, ⟨139, false, (2129903689/4000000000)⟩, ⟨359, false, (580519/1000000)⟩, ⟨135, false, (210731/250000)⟩, ⟨134, false, (839799/1000000)⟩, ⟨249, false, (3062455227/4000000000)⟩, ⟨124, false, (839799/1000000)⟩, ⟨239, false, (339719/500000)⟩, ⟨238, false, (74015597687/250000000000)⟩, ⟨89, false, (5767857591/7812500000)⟩, ⟨35, false, (210731/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (2867/4000)⟩, ⟨345, true, (39269/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2867/4000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 35, 36, 37, 42, 44, 48, 50, 51, 54, 55, 56, 57, 59, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 85, 86, 87, 89, 90, 91, 93, 94, 95, 97] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [36, 31, 53, 55, 37, 34], ⟨569, false, (50807/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 8,9, true⟩, [37, 32, 54, 56, 36, 34], ⟨689, false, (198061/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,3, true⟩, [37, 48, 54, 19, 45, 44], ⟨237, false, (118511/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [8, 35, 22, 52, 63, 19], ⟨267, true, (124823/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 36, 23, 53, 54, 52, 31], ⟨579, true, (129981/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,6, false⟩, [5, 37, 25, 17, 27, 26], ⟨67, true, (17491/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 38, 26, 18, 63, 62, 13], ⟨347, true, (9239/31250)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 6,8, false⟩, [6, 54, 2, 27, 31, 33], ⟨678, true, (141351/1000000)⟩⟩]
def state12 : List Endpoint := [⟨678, true, (141351/1000000)⟩, ⟨347, true, (9239/31250)⟩, ⟨67, true, (17491/100000)⟩, ⟨579, true, (129981/1000000)⟩, ⟨267, true, (124823/1000000)⟩, ⟨237, false, (118511/250000)⟩, ⟨689, false, (198061/500000)⟩, ⟨569, false, (50807/125000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [6, 54, 55, 0, 70, 52], ⟨78, false, (92447/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [7, 55, 56, 1, 69, 38, 49], ⟨247, false, (307753/1000000)⟩⟩, ⟨.polynomial 0, [21, 73, 69], ⟨25, true, (411681/1000000)⟩⟩, ⟨.polynomial 56, [21, 5, 65], ⟨37, true, (391493/1000000)⟩⟩, ⟨.polynomial 57, [76, 75, 35], ⟨45, true, (302429/1000000)⟩⟩, ⟨.polynomial 2, [77, 28, 62], ⟨14, true, (89809/250000)⟩⟩, ⟨.polynomial 58, [22, 44, 20], ⟨235, true, (104383/200000)⟩⟩, ⟨.polynomial 59, [23, 11, 69], ⟨237, true, (6002/15625)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (6002/15625)⟩, ⟨235, true, (104383/200000)⟩, ⟨14, true, (89809/250000)⟩, ⟨45, true, (302429/1000000)⟩, ⟨37, true, (391493/1000000)⟩, ⟨25, true, (411681/1000000)⟩, ⟨247, false, (307753/1000000)⟩, ⟨78, false, (92447/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨237, true, (6002/15625)⟩, ⟨235, true, (104383/200000)⟩, ⟨14, true, (89809/250000)⟩, ⟨45, true, (302429/1000000)⟩, ⟨37, true, (391493/1000000)⟩, ⟨25, true, (411681/1000000)⟩, ⟨247, false, (307753/1000000)⟩, ⟨78, false, (92447/250000)⟩, ⟨347, true, (9239/31250)⟩, ⟨237, false, (118511/250000)⟩, ⟨168, false, (145887/500000)⟩, ⟨167, false, (121737/500000)⟩, ⟨468, true, (156911/1000000)⟩, ⟨467, false, (94507/500000)⟩, ⟨46, false, (8779/25000)⟩, ⟨357, false, (299629/1000000)⟩, ⟨347, false, (92233/250000)⟩, ⟨137, false, (214737/500000)⟩, ⟨467, true, (158519/1000000)⟩, ⟨567, true, (115987/1000000)⟩, ⟨56, true, (385647/1000000)⟩, ⟨457, true, (116429/1000000)⟩, ⟨123, true, (107797/250000)⟩, ⟨137, true, (377867/1000000)⟩, ⟨167, true, (191867/1000000)⟩, ⟨135, false, (210731/250000)⟩, ⟨134, false, (839799/1000000)⟩, ⟨124, false, (839799/1000000)⟩, ⟨35, false, (210731/250000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (39269/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2867/4000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 17, 18, 19, 20, 25, 29, 30, 34, 35, 36, 38, 39, 41, 44, 48, 54, 55, 57, 61, 65, 67, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 60, [36, 34, 12], ⟨248, true, (342911/1000000)⟩⟩, ⟨.polynomial 61, [9, 24, 30], ⟨134, true, (153303/200000)⟩⟩, ⟨.polynomial 62, [31, 20, 26], ⟨146, true, (221693/500000)⟩⟩, ⟨.polynomial 63, [25, 34, 3, 35, 20], ⟨236, true, (176551/1000000)⟩⟩, ⟨.polynomial 64, [9, 37, 7, 5, 32], ⟨245, true, (26397/100000)⟩⟩, ⟨.polynomial 14, [46, 3, 7, 27, 32], ⟨13, true, (269331/1000000)⟩⟩, ⟨.polynomial 65, [0, 3, 8, 38, 32], ⟨16, true, (181979/1000000)⟩⟩, ⟨.polynomial 66, [29, 4, 44, 39, 33], ⟨126, true, (153513/500000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (153513/500000)⟩, ⟨16, true, (181979/1000000)⟩, ⟨13, true, (269331/1000000)⟩, ⟨245, true, (26397/100000)⟩, ⟨236, true, (176551/1000000)⟩, ⟨146, true, (221693/500000)⟩, ⟨134, true, (153303/200000)⟩, ⟨248, true, (342911/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 67, [1, 42, 46, 0, 18], ⟨26, true, (31173/200000)⟩⟩, ⟨.polynomial 68, [13, 44, 48, 9, 24], ⟨27, true, (12037/50000)⟩⟩, ⟨.polynomial 69, [10, 31, 45, 18, 25], ⟨247, true, (241027/1000000)⟩⟩, ⟨.polynomial 69, [11, 32, 46, 19, 17], ⟨357, true, (46933/200000)⟩⟩, ⟨.polynomial 70, [0, 41, 35, 33, 28], ⟨157, true, (89201/500000)⟩⟩, ⟨.polynomial 71, [36, 32, 44, 0, 28], ⟨167, true, (100823/500000)⟩⟩, ⟨.polynomial 72, [35, 0, 43, 33, 27], ⟨157, true, (90639/500000)⟩⟩, ⟨.polynomial 73, [10, 53, 45, 6, 14, 35, 29], ⟨258, true, (19511/40000)⟩⟩]
def state15 : List Endpoint := [⟨258, true, (19511/40000)⟩, ⟨157, true, (90639/500000)⟩, ⟨167, true, (100823/500000)⟩, ⟨157, true, (89201/500000)⟩, ⟨357, true, (46933/200000)⟩, ⟨247, true, (241027/1000000)⟩, ⟨27, true, (12037/50000)⟩, ⟨26, true, (31173/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨258, true, (19511/40000)⟩, ⟨157, true, (90639/500000)⟩, ⟨247, true, (241027/1000000)⟩, ⟨27, true, (12037/50000)⟩, ⟨236, true, (176551/1000000)⟩, ⟨134, true, (153303/200000)⟩, ⟨248, true, (342911/1000000)⟩, ⟨78, false, (92447/250000)⟩, ⟨237, false, (118511/250000)⟩, ⟨167, false, (121737/500000)⟩, ⟨467, false, (94507/500000)⟩, ⟨457, true, (116429/1000000)⟩, ⟨123, true, (107797/250000)⟩, ⟨137, true, (377867/1000000)⟩, ⟨135, false, (210731/250000)⟩, ⟨124, false, (839799/1000000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2867/4000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 5, 6, 12, 14, 15, 23, 25, 27, 29, 37, 38, 39, 41, 43, 46, 47, 48, 51, 52, 53, 55, 56] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [16, 3, 0, 23, 6, 22, 7], ⟨245, true, (134729/500000)⟩⟩, ⟨.polynomial 22, [19, 3, 18, 22, 14, 21, 10], ⟨234, true, (510177/1000000)⟩⟩, ⟨.polynomial 31, [1, 15, 13, 14, 21, 7, 16], ⟨247, true, (6623/25000)⟩⟩, ⟨.polynomial 75, [1, 4, 8, 22, 15, 14, 18], ⟨357, true, (25479/100000)⟩⟩, ⟨.polynomial 76, [24, 1, 14], ⟨267, true, (84453/500000)⟩⟩, ⟨.polynomial 77, [19, 1, 6], ⟨137, false, (50857/125000)⟩⟩, ⟨.polynomial 54, [4], ⟨123, true, (510177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [15, 24, 2, 11, 0, 1], ⟨136, false, (81983/1000000)⟩⟩]
def state16 : List Endpoint := [⟨136, false, (81983/1000000)⟩, ⟨123, true, (510177/1000000)⟩, ⟨137, false, (50857/125000)⟩, ⟨267, true, (84453/500000)⟩, ⟨357, true, (25479/100000)⟩, ⟨247, true, (6623/25000)⟩, ⟨234, true, (510177/1000000)⟩, ⟨245, true, (134729/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS hQRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  exact false_of_endpoints (index := areaIndex (3,1,6))
    (l := 26) (u := 0) (low := (93/1000)) (high := (81983/1000000))
    hstate16 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmppmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS hQRS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppmpmmp
