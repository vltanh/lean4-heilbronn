module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((29401/40000),(881577/1000000)), ((368283/500000),(907/1000)), ((146161/1000000),(78551/200000)), ((204947/250000),(1)), ((67947/500000),(146089/250000)), ((9119/62500),(3711/6250)), ((729143/1000000),(433097/500000)), ((352397/1000000),(83413/125000)), ((215087/1000000),(118111/200000)), ((50759/125000),(193809/250000)), ((436289/500000),(1)), ((119863/1000000),(451079/1000000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(399493623/500000000)⟩, ⟨areaIndex (3,4,9),false,(683938514943/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(23861173679/40000000000)⟩,
   ⟨areaIndex (2,3,5),false,(37265707/40000000)⟩, ⟨areaIndex (2,3,4),false,(99884331/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(285487/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(373210699453/500000000000)⟩,
   ⟨areaIndex (2,3,4),true,(119618166313/250000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(17358567651/125000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(78710214339/100000000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(7014720969/25000000000)⟩,
   ⟨areaIndex (0,5,9),true,(38625974037/100000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(2602958733/8000000000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (399493623/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (683938514943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (23861173679/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37265707/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (99884331/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (285487/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (373210699453/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119618166313/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (17358567651/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (78710214339/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (7014720969/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (38625974037/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82953031773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (2602958733/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 1 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 2 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 4 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 2 3 6 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,6,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,5,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (2,3,6) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (5,6,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 30, 25],⟨areaIndex (3,5,7),false,(559643/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 27, 32, 29, 4],⟨areaIndex (2,4,6),true,(26263/200000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 25, 31, 30, 5],⟨areaIndex (2,4,9),true,(171139/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 33, 55, 43, 10],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 24, 52, 33, 8],⟨areaIndex (0,3,9),true,(58117/200000)⟩⟩, .regular ⟨.polynomial 5,[47, 35, 45, 38, 12],⟨areaIndex (3,4,7),true,(36373/250000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 36, 46, 38, 13],⟨areaIndex (3,5,7),true,(411/2000)⟩⟩, .regular ⟨.polynomial 7,[35, 27, 4, 28, 11],⟨areaIndex (4,5,9),true,(117331/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 18, 53, 32, 10],⟨areaIndex (0,5,8),true,(3467/31250)⟩⟩, .regular ⟨.polynomial 9,[53, 19, 44, 33, 11],⟨areaIndex (1,5,8),true,(7597/50000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 3, 46, 31, 15],⟨areaIndex (4,5,7),true,(94003/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 21, 35, 30, 13],⟨areaIndex (3,5,8),true,(40219/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(40219/250000)⟩, ⟨areaIndex (4,5,7),true,(94003/1000000)⟩, ⟨areaIndex (1,5,8),true,(7597/50000)⟩,
   ⟨areaIndex (0,5,8),true,(3467/31250)⟩, ⟨areaIndex (4,5,9),true,(117331/1000000)⟩, ⟨areaIndex (3,5,7),true,(411/2000)⟩,
   ⟨areaIndex (3,4,7),true,(36373/250000)⟩, ⟨areaIndex (0,3,9),true,(58117/200000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(171139/1000000)⟩, ⟨areaIndex (2,4,6),true,(26263/200000)⟩, ⟨areaIndex (3,5,7),false,(559643/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 37, 48, 42, 11],⟨areaIndex (1,2,7),true,(16169/100000)⟩⟩, .regular ⟨.polynomial 13,[6, 68, 38, 67, 43, 66, 16],⟨areaIndex (0,1,7),true,(113349/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 9, 24, 66, 37, 60, 22],⟨areaIndex (2,8,9),true,(133517/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 44, 30, 47, 7, 45, 19],⟨areaIndex (5,7,9),true,(111467/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 0, 34, 39, 46, 28, 16],⟨areaIndex (2,6,7),true,(103873/1000000)⟩⟩, .regular ⟨.polynomial 17,[69, 32, 65, 39, 68, 34, 21],⟨areaIndex (0,7,9),true,(104907/500000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 40, 46, 35, 50, 33, 22],⟨areaIndex (5,7,9),true,(130167/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 1, 36],⟨areaIndex (0,3,9),true,(433201/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 3, 38],⟨areaIndex (2,3,6),true,(289873/1000000)⟩⟩, .regular ⟨.polynomial 21,[45, 6, 31],⟨areaIndex (2,5,9),true,(319517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 39, 37],⟨areaIndex (3,4,9),true,(82873/250000)⟩⟩, .regular ⟨.polynomial 23,[16, 40, 4],⟨areaIndex (3,5,9),true,(428667/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(428667/1000000)⟩, ⟨areaIndex (3,4,9),true,(82873/250000)⟩, ⟨areaIndex (2,5,9),true,(319517/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(289873/1000000)⟩, ⟨areaIndex (0,3,9),true,(433201/1000000)⟩, ⟨areaIndex (5,7,9),true,(130167/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(104907/500000)⟩, ⟨areaIndex (2,6,7),true,(103873/1000000)⟩, ⟨areaIndex (5,7,9),true,(111467/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(133517/1000000)⟩, ⟨areaIndex (0,1,7),true,(113349/1000000)⟩, ⟨areaIndex (1,2,7),true,(16169/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[53],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[34, 14, 17, 72, 12, 66, 62],⟨areaIndex (1,7,8),true,(5007/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[34, 57, 67, 14, 33, 32],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[0, 42, 62, 65, 71, 6, 50],⟨areaIndex (2,6,9),true,(59209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[1, 40, 2, 19, 72, 7, 51],⟨areaIndex (2,8,9),true,(17099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[32, 40, 0, 54, 63, 51, 7],⟨areaIndex (3,4,8),true,(190277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[33, 41, 1, 55, 63, 7],⟨areaIndex (3,5,8),true,(91599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[33, 47, 49, 26, 11, 30, 3],⟨areaIndex (2,6,7),true,(28697/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[34, 48, 50, 27, 1, 49, 43],⟨areaIndex (5,7,8),true,(6579/62500)⟩⟩,
   .regular ⟨.polynomial 26,[64, 1, 52],⟨areaIndex (2,3,6),true,(65897/200000)⟩⟩, .regular ⟨.polynomial 27,[59, 5, 45],⟨areaIndex (2,5,9),true,(40349/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(40349/125000)⟩, ⟨areaIndex (2,3,6),true,(65897/200000)⟩, ⟨areaIndex (5,7,8),true,(6579/62500)⟩,
   ⟨areaIndex (2,6,7),true,(28697/200000)⟩, ⟨areaIndex (3,5,8),true,(91599/500000)⟩, ⟨areaIndex (3,4,8),true,(190277/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(17099/125000)⟩, ⟨areaIndex (2,6,9),true,(59209/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (1,7,8),true,(5007/31250)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 28,[49, 2, 45],⟨areaIndex (5,6,7),true,(4551/15625)⟩⟩, .regular ⟨.polynomial 1,[70, 63, 2, 65, 12],⟨areaIndex (2,4,6),true,(37603/250000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 18, 48, 90, 2, 84, 46],⟨areaIndex (2,8,9),true,(76607/500000)⟩⟩, .regular ⟨.polynomial 17,[91, 54, 87, 61, 90, 56, 13],⟨areaIndex (0,7,9),true,(116267/500000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 62, 68, 57, 72, 55, 14],⟨areaIndex (5,7,9),true,(72131/500000)⟩⟩, .regular ⟨.polynomial 19,[37, 1, 58],⟨areaIndex (0,3,9),true,(455921/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 3, 52],⟨areaIndex (2,5,9),true,(169607/500000)⟩⟩, .regular ⟨.polynomial 23,[36, 60, 2],⟨areaIndex (3,5,9),true,(221381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[16, 7, 78, 81, 87, 1, 66],⟨areaIndex (2,6,9),true,(30157/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[47, 55, 6, 69, 77, 1],⟨areaIndex (3,5,8),true,(37079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[47, 61, 63, 40, 11, 8, 1],⟨areaIndex (2,6,7),true,(153077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[48, 62, 64, 41, 1, 63, 57],⟨areaIndex (5,7,8),true,(105563/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105563/1000000)⟩, ⟨areaIndex (2,6,7),true,(153077/1000000)⟩, ⟨areaIndex (3,5,8),true,(37079/200000)⟩,
   ⟨areaIndex (2,6,9),true,(30157/250000)⟩, ⟨areaIndex (3,5,9),true,(221381/500000)⟩, ⟨areaIndex (2,5,9),true,(169607/500000)⟩,
   ⟨areaIndex (0,3,9),true,(455921/1000000)⟩, ⟨areaIndex (5,7,9),true,(72131/500000)⟩, ⟨areaIndex (0,7,9),true,(116267/500000)⟩,
   ⟨areaIndex (2,8,9),true,(76607/500000)⟩, ⟨areaIndex (2,4,6),true,(37603/250000)⟩, ⟨areaIndex (5,6,7),true,(4551/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[78, 1, 66],⟨areaIndex (2,3,6),true,(339077/1000000)⟩⟩, .regular ⟨.polynomial 28,[62, 1, 58],⟨areaIndex (5,6,7),true,(291563/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[83, 76, 1, 78, 25],⟨areaIndex (2,4,6),true,(153363/1000000)⟩⟩, .regular ⟨.polynomial 14,[75, 9, 61, 103, 8, 97, 59],⟨areaIndex (2,8,9),true,(157349/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[76, 0, 62],⟨areaIndex (2,5,9),true,(343349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[25, 3, 87, 90, 96, 0, 75],⟨areaIndex (2,6,9),true,(30273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[55, 69, 71, 48, 5, 3, 0],⟨areaIndex (2,6,7),true,(155121/1000000)⟩⟩, .regular ⟨.polynomial 26,[85, 0, 73],⟨areaIndex (2,3,6),true,(341121/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[89, 82, 0, 84, 31],⟨areaIndex (2,4,6),true,(153991/1000000)⟩⟩, .regular ⟨.polynomial 14,[81, 15, 67, 109, 4, 103, 65],⟨areaIndex (2,8,9),true,(78893/500000)⟩⟩,
   .regular ⟨.polynomial 21,[82, 0, 68],⟨areaIndex (2,5,9),true,(171893/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[31, 9, 93, 96, 102, 0, 81],⟨areaIndex (2,6,9),true,(121141/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(121141/1000000)⟩, ⟨areaIndex (2,5,9),true,(171893/500000)⟩, ⟨areaIndex (2,8,9),true,(78893/500000)⟩,
   ⟨areaIndex (2,4,6),true,(153991/1000000)⟩, ⟨areaIndex (2,3,6),true,(341121/1000000)⟩, ⟨areaIndex (2,6,7),true,(155121/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(30273/250000)⟩, ⟨areaIndex (2,5,9),true,(343349/1000000)⟩, ⟨areaIndex (2,8,9),true,(157349/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(153363/1000000)⟩, ⟨areaIndex (5,6,7),true,(291563/1000000)⟩, ⟨areaIndex (2,3,6),true,(339077/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[61, 75, 77, 54, 4, 3, 0],⟨areaIndex (2,6,7),true,(486/3125)⟩⟩, .regular ⟨.polynomial 26,[91, 0, 79],⟨areaIndex (2,3,6),true,(4269/12500)⟩⟩,
   .regular ⟨.polynomial 1,[95, 88, 0, 90, 37],⟨areaIndex (2,4,6),true,(77057/500000)⟩⟩, .regular ⟨.polynomial 14,[87, 21, 73, 115, 4, 109, 71],⟨areaIndex (2,8,9),true,(157833/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 0, 74],⟨areaIndex (2,5,9),true,(343833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[37, 15, 99, 102, 108, 0, 87],⟨areaIndex (2,6,9),true,(121147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[67, 81, 83, 60, 4, 3, 0],⟨areaIndex (2,6,7),true,(31119/200000)⟩⟩, .regular ⟨.polynomial 26,[97, 0, 85],⟨areaIndex (2,3,6),true,(68319/200000)⟩⟩,
   .regular ⟨.polynomial 1,[101, 94, 0, 96, 43],⟨areaIndex (2,4,6),true,(154137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[70, 84, 86, 63, 1, 0, 3],⟨areaIndex (2,6,7),true,(19451/125000)⟩⟩,
   .regular ⟨.polynomial 26,[100, 0, 88],⟨areaIndex (2,3,6),true,(42701/125000)⟩⟩, .regular ⟨.polynomial 1,[104, 97, 0, 99, 46],⟨areaIndex (2,4,6),true,(154141/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(154141/1000000)⟩, ⟨areaIndex (2,3,6),true,(42701/125000)⟩, ⟨areaIndex (2,6,7),true,(19451/125000)⟩,
   ⟨areaIndex (2,4,6),true,(154137/1000000)⟩, ⟨areaIndex (2,3,6),true,(68319/200000)⟩, ⟨areaIndex (2,6,7),true,(31119/200000)⟩,
   ⟨areaIndex (2,6,9),true,(121147/1000000)⟩, ⟨areaIndex (2,5,9),true,(343833/1000000)⟩, ⟨areaIndex (2,8,9),true,(157833/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(77057/500000)⟩, ⟨areaIndex (2,3,6),true,(4269/12500)⟩, ⟨areaIndex (2,6,7),true,(486/3125)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[73, 87, 89, 66, 1, 0, 6],⟨areaIndex (2,6,7),true,(155611/1000000)⟩⟩, .regular ⟨.polynomial 26,[103, 0, 91],⟨areaIndex (2,3,6),true,(341611/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(341611/1000000)⟩, ⟨areaIndex (2,6,7),true,(155611/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (2,3,6),true,(341611/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(190277/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage1
