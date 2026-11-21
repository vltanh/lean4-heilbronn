module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for SE_HA/rmmmmmp-0 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmpStage0.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (3 : Fin 7)
local notation "V'" => (6 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsSEHA ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) true]

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (0,4,7) false) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds0) :
    SFact.Holds W (Bracket.fact (0,4,7) false) := by
  exact S.region_deduction hc hs (Bracket.fact (0,4,7) false) (by decide +kernel)

def holds2 : List SFact := (Bracket.fact (1,4,7) false) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (1,4,7) false) := by
  exact S.region_deduction hc hs (Bracket.fact (1,4,7) false) (by decide +kernel)

def holds3 : List SFact := (Bracket.fact (0,4,8) false) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (0,4,8) false) := by
  exact S.region_deduction hc hs (Bracket.fact (0,4,8) false) (by decide +kernel)

def holds4 : List SFact := (Bracket.fact (1,3,8) true) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (1,3,8) true) := by
  exact S.region_deduction hc hs (Bracket.fact (1,3,8) true) (by decide +kernel)

def holds5 : List SFact := (Bracket.fact (1,4,8) false) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (1,4,8) false) := by
  apply box_sign S hbox (1,4,8) false [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (-40149/500000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds6 : List SFact := (Bracket.fact (8,4,9) false) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (8,4,9) false) := by
  have hOut : ¬ InTriangle (W 9) (W 4) (W 5) (W 8) :=
    S.vertex_not_in_triangle 3 4 5 8 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 4) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,4,9) false
  change sarea (W 8) (W 4) (W 9) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (4,5,9)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (5,8,9)) (sg := true) (by decide +kernel)), hp⟩

def holds7 : List SFact := (Bracket.fact (4,9,7) true) :: holds6

theorem infer7 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (4,9,7) true) := by
  have hOut : ¬ InTriangle (W 7) (W 2) (W 9) (W 4) :=
    by
      intro hi
      have hp : ∀ j ∈ ([8, 7] : List ℕ), InsideTriangle (W j) (W 2) (W 9) (W 4) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (2,9,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (9,4,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (4,2,8)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 2) (b := 9) (c := 4)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (2,4,9) false false
          [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (541881847/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (2,4,9) false hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 9) (b := 4) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (9,4,7) false
  change sarea (W 9) (W 4) (W 7) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (2,9,7)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (4,2,7)) (sg := true) (by decide +kernel))⟩

def holds8 : List SFact := (Bracket.fact (5,9,7) true) :: holds7

theorem infer8 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds7) :
    SFact.Holds W (Bracket.fact (5,9,7) true) := by
  have hOut : ¬ InTriangle (W 7) (W 2) (W 9) (W 5) :=
    by
      intro hi
      have hp : ∀ j ∈ ([8, 7] : List ℕ), InsideTriangle (W j) (W 2) (W 9) (W 5) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (2,9,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (9,5,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (5,2,8)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 2) (b := 9) (c := 5)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (2,5,9) false false
          [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (269610027899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (2,5,9) false hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 9) (b := 5) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (9,5,7) false
  change sarea (W 9) (W 5) (W 7) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (2,9,7)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (5,2,7)) (sg := true) (by decide +kernel))⟩

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (hbox : box.Holds (physical a h b c e f X)) (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S hc ht0) ht0
  have ht2 := add_fact (infer2 S hc ht1) ht1
  have ht3 := add_fact (infer3 S hc ht2) ht2
  have ht4 := add_fact (infer4 S hc ht3) ht3
  have ht5 := add_fact (infer5 S hbox ht4) ht4
  have ht6 := add_fact (infer6 S ht5) ht5
  have ht7 := add_fact (infer7 S hbox ht6) ht6
  have ht8 := add_fact (infer8 S hbox ht7) ht7
  have hall : facts.all (holds8.contains) = true := by decide +kernel
  intro f hf
  exact ht8 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmpStage0.Signs
