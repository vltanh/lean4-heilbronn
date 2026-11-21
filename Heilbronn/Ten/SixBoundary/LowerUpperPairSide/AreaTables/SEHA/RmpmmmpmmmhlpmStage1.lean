module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHLpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60001/500000),(197453/1000000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(176131/200000)), ((383281/500000),(899243/1000000)), ((25139/62500),(667149/1000000)), ((922549/1000000),(1)), ((118367/1000000),(47439/125000)), ((415523/1000000),(759993/1000000)), ((394319/500000),(86473/100000)), ((432249/1000000),(131847/200000)), ((342201/1000000),(150731/250000)), ((86851/200000),(378809/500000)), ((199201/250000),(1)), ((60001/500000),(3527/15625))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (3,6,8) false, Bracket.fact (0,6,8) false,
   Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(12235943887/25000000000)⟩, ⟨areaIndex (5,6,7),false,(93015893091/200000000000)⟩, ⟨areaIndex (3,5,9),false,(199928604843/250000000000)⟩,
   ⟨areaIndex (3,5,6),false,(572550696181/1000000000000)⟩, ⟨areaIndex (3,4,6),false,(207824666759/500000000000)⟩, ⟨areaIndex (1,5,7),false,(33148513733/40000000000)⟩,
   ⟨areaIndex (1,4,5),false,(667149/1000000)⟩, ⟨areaIndex (1,3,5),false,(197870097777/200000000000)⟩, ⟨areaIndex (1,3,4),false,(333498568351/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(9687/12500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(539233/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(38048033527/50000000000)⟩, ⟨areaIndex (0,4,5),false,(293544892851/500000000000)⟩, ⟨areaIndex (0,3,5),false,(439999/500000)⟩,
   ⟨areaIndex (0,3,4),false,(968650079/1562500000)⟩, ⟨areaIndex (0,2,3),false,(16309757449/20000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(25139/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(157035653703/200000000000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(379257532421/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(866220690417/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(9092166807/25000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(55068016621/500000000000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(620609021813/1000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(81210415367/250000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(90637/125000)⟩,
   ⟨areaIndex (0,3,4),true,(33434850329/100000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(290155655537/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(581945572633/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(3280337183/6250000000)⟩, ⟨areaIndex (0,1,7),true,(127641083941/1000000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(70639536529/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(235425199/1250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (12235943887/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,6,7) true false
      [((1),[6, 9]), ((-1),[5, 6]), ((-1),[7, 8]), ((1),[5, 8])] (93015893091/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (199928604843/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (572550696181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (207824666759/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (33148513733/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (667149/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197870097777/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (333498568351/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (9687/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (539233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (38048033527/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (293544892851/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (439999/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (968650079/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (16309757449/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (157035653703/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (379257532421/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (866220690417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (9092166807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (55068016621/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (620609021813/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (81210415367/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (90637/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (33434850329/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (290155655537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (581945572633/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3280337183/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (127641083941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (70639536529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (235425199/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,7)]), ((1),[(0,6,8)]), ((-1),[(6,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 7 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,6,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,3,4,6,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 1 3 4 6 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 3 5 6 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 5 0 3 4 6

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 5 0 4 6 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 8 0 3 4 6

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 3 0 5 6 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 0 1 4 6

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 5 2 4 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 6 2 5 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 8 1 4 5 6

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 7 0 1 3 6

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 7 0 1 4 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 7 0 1 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 0 3 6 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 7 1 3 6 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 7 3 4 6 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 6 8 0 1 3 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 6 8 0 2 3 4

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 6 8 0 3 5 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,5,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,5,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,5,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,5,6)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,5,6,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (3,4,6,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,6,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (4,6,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (5,6,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[(0,1,3),(1,3,8)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 6) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,7)]), ((1),[(1,6,8)]), ((-1),[(6,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 7 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,3,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,4,7) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (0,5,7) 6

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,5,7) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,5,8) 6

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (1,5,8) 6

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (3,4,6) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (3,5,6) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (5,6,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨0,1,3,4,6⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨0,4,5,6,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,5,6,7,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨6,0,1,3,4⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨6,0,1,5,7⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨6,0,3,5,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨6,0,5,7,8⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,4,6⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,0,3,5,6⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 3 1 4 6 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 3 1 5 7 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 3 4 5 7 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 4 1 3 5 6

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 0 4 1 3 5 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 0 4 1 5 6 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 4 3 5 6 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 0 5 1 4 7 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 6 1 4 5 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 6 3 5 7 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 0 7 3 5 6 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,3,5,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 53],⟨areaIndex (6,7,8),false,(161111/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 46, 39],⟨areaIndex (1,2,5),true,(37017/125000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 48, 35],⟨areaIndex (1,3,8),false,(240499/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 28, 21],⟨areaIndex (3,5,7),false,(85543/200000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 59, 63, 62, 17],⟨areaIndex (0,3,6),true,(10489/62500)⟩⟩, .regular ⟨.polynomial 5,[3, 45, 56, 47, 15],⟨areaIndex (2,5,9),true,(72451/500000)⟩⟩,
   .regular ⟨.polynomial 6,[75, 37, 1, 55, 20],⟨areaIndex (1,3,6),true,(224909/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 48, 55, 49, 17],⟨areaIndex (3,5,7),true,(13831/62500)⟩⟩,
   .regular ⟨.polynomial 8,[57, 35, 1, 38, 11],⟨areaIndex (1,3,8),true,(177233/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 41, 49, 45, 11],⟨areaIndex (2,3,4),true,(284743/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 45, 68, 60, 25],⟨areaIndex (1,4,6),true,(5907/50000)⟩⟩, .regular ⟨.polynomial 11,[78, 31, 65, 56, 16],⟨areaIndex (0,5,6),true,(13649/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(13649/125000)⟩, ⟨areaIndex (1,4,6),true,(5907/50000)⟩, ⟨areaIndex (2,3,4),true,(284743/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(177233/1000000)⟩, ⟨areaIndex (3,5,7),true,(13831/62500)⟩, ⟨areaIndex (1,3,6),true,(224909/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(72451/500000)⟩, ⟨areaIndex (0,3,6),true,(10489/62500)⟩, ⟨areaIndex (3,5,7),false,(85543/200000)⟩,
   ⟨areaIndex (1,3,8),false,(240499/500000)⟩, ⟨areaIndex (1,2,5),true,(37017/125000)⟩, ⟨areaIndex (6,7,8),false,(161111/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 4, 56, 48, 19],⟨areaIndex (4,5,7),true,(37517/250000)⟩⟩, .regular ⟨.polynomial 13,[62, 33, 58, 5, 18],⟨areaIndex (3,5,6),true,(316461/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 33, 57, 6, 19],⟨areaIndex (3,5,8),true,(2683/15625)⟩⟩, .regular ⟨.polynomial 15,[57, 33, 9, 7, 17],⟨areaIndex (2,5,7),true,(12561/40000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 33, 10, 1, 18],⟨areaIndex (2,5,8),true,(61211/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 34, 46, 36, 17],⟨areaIndex (3,5,8),true,(173919/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[83, 10, 72, 66, 23],⟨areaIndex (0,3,7),true,(55983/500000)⟩⟩, .regular ⟨.polynomial 19,[67, 3, 63, 60, 15],⟨areaIndex (1,2,7),true,(219179/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 42, 46, 43, 19],⟨areaIndex (3,4,8),true,(53683/500000)⟩⟩, .regular ⟨.polynomial 21,[82, 42, 77, 58, 32],⟨areaIndex (2,4,9),true,(61537/500000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 91, 49, 90, 1, 88, 26],⟨areaIndex (0,1,8),true,(97773/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 69, 50, 70, 5, 12, 31],⟨areaIndex (5,6,8),true,(127809/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(127809/1000000)⟩, ⟨areaIndex (0,1,8),true,(97773/1000000)⟩, ⟨areaIndex (2,4,9),true,(61537/500000)⟩,
   ⟨areaIndex (3,4,8),true,(53683/500000)⟩, ⟨areaIndex (1,2,7),true,(219179/1000000)⟩, ⟨areaIndex (0,3,7),true,(55983/500000)⟩,
   ⟨areaIndex (3,5,8),true,(173919/1000000)⟩, ⟨areaIndex (2,5,8),true,(61211/500000)⟩, ⟨areaIndex (2,5,7),true,(12561/40000)⟩,
   ⟨areaIndex (3,5,8),true,(2683/15625)⟩, ⟨areaIndex (3,5,6),true,(316461/1000000)⟩, ⟨areaIndex (4,5,7),true,(37517/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[84, 69, 59, 91, 82, 73, 30],⟨areaIndex (0,3,6),true,(33/160)⟩⟩, .regular ⟨.polynomial 25,[83, 69, 49, 92, 82, 70, 31],⟨areaIndex (0,6,7),true,(90459/500000)⟩⟩,
   .regular ⟨.polynomial 26,[61, 3, 84, 17, 1, 72, 41],⟨areaIndex (1,6,8),true,(10153/100000)⟩⟩, .regular ⟨.polynomial 27,[15, 68, 47, 91, 1, 69, 39],⟨areaIndex (2,3,6),true,(392453/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 14, 86, 77, 94, 64, 42],⟨areaIndex (1,4,6),true,(76089/500000)⟩⟩, .regular ⟨.polynomial 29,[50, 71, 66, 65, 7, 21, 31],⟨areaIndex (2,4,7),true,(136181/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 57, 49, 2, 13, 58, 33],⟨areaIndex (2,7,8),true,(134639/1000000)⟩⟩, .regular ⟨.polynomial 31,[78, 58, 76, 10, 2, 13, 28],⟨areaIndex (4,5,6),true,(18639/125000)⟩⟩,
   .regular ⟨.polynomial 32,[101, 52, 7, 76, 98, 24, 44],⟨areaIndex (1,3,6),true,(284199/1000000)⟩⟩, .regular ⟨.polynomial 33,[101, 53, 91, 77, 99, 20, 45],⟨areaIndex (1,4,6),true,(30991/200000)⟩⟩,
   .regular ⟨.polynomial 34,[102, 53, 80, 88, 11, 21, 39],⟨areaIndex (0,4,8),true,(55721/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 54, 62, 89, 88, 27, 36],⟨areaIndex (0,3,8),true,(22427/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(22427/100000)⟩, ⟨areaIndex (0,4,8),true,(55721/500000)⟩, ⟨areaIndex (1,4,6),true,(30991/200000)⟩,
   ⟨areaIndex (1,3,6),true,(284199/1000000)⟩, ⟨areaIndex (4,5,6),true,(18639/125000)⟩, ⟨areaIndex (2,7,8),true,(134639/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(136181/1000000)⟩, ⟨areaIndex (1,4,6),true,(76089/500000)⟩, ⟨areaIndex (2,3,6),true,(392453/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(10153/100000)⟩, ⟨areaIndex (0,6,7),true,(90459/500000)⟩, ⟨areaIndex (0,3,6),true,(33/160)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[3, 55, 63, 80, 9, 28, 37],⟨areaIndex (1,3,8),true,(60979/250000)⟩⟩, .regular ⟨.polynomial 37,[72, 56, 60, 29, 64, 24, 38],⟨areaIndex (3,4,8),true,(2601/20000)⟩⟩,
   .regular ⟨.polynomial 38,[107, 14, 87, 91, 105, 65, 52],⟨areaIndex (1,6,8),true,(64363/500000)⟩⟩, .regular ⟨.polynomial 39,[103, 62, 29, 92, 102, 66, 54],⟨areaIndex (2,6,8),true,(13047/62500)⟩⟩,
   .regular ⟨.polynomial 40,[32, 93, 94, 67, 21, 16, 54],⟨areaIndex (6,7,8),true,(3531/31250)⟩⟩, .regular ⟨.polynomial 41,[5, 6, 3],⟨areaIndex (0,3,4),true,(232881/500000)⟩⟩,
   .regular ⟨.polynomial 42,[100, 30, 10],⟨areaIndex (0,4,5),true,(43913/125000)⟩⟩, .regular ⟨.polynomial 43,[31, 96, 19],⟨areaIndex (0,5,8),true,(330001/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[56, 0, 63],⟨areaIndex (0,7,8),false,(8449/25000)⟩⟩, .regular ⟨.polynomial 45,[8, 91, 7],⟨areaIndex (1,3,4),true,(233483/500000)⟩⟩,
   .regular ⟨.polynomial 45,[54, 92, 8],⟨areaIndex (1,3,8),false,(110987/250000)⟩⟩, .regular ⟨.polynomial 46,[13, 92, 15],⟨areaIndex (1,4,5),true,(397067/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(397067/1000000)⟩, ⟨areaIndex (1,3,8),false,(110987/250000)⟩, ⟨areaIndex (1,3,4),true,(233483/500000)⟩,
   ⟨areaIndex (0,7,8),false,(8449/25000)⟩, ⟨areaIndex (0,5,8),true,(330001/1000000)⟩, ⟨areaIndex (0,4,5),true,(43913/125000)⟩,
   ⟨areaIndex (0,3,4),true,(232881/500000)⟩, ⟨areaIndex (6,7,8),true,(3531/31250)⟩, ⟨areaIndex (2,6,8),true,(13047/62500)⟩,
   ⟨areaIndex (1,6,8),true,(64363/500000)⟩, ⟨areaIndex (3,4,8),true,(2601/20000)⟩, ⟨areaIndex (1,3,8),true,(60979/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[93, 9, 24],⟨areaIndex (1,5,8),true,(69907/200000)⟩⟩, .regular ⟨.polynomial 48,[90, 19, 83],⟨areaIndex (2,3,4),true,(322181/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 19, 69],⟨areaIndex (2,5,7),true,(350061/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 78, 74],⟨areaIndex (3,4,6),true,(6321/20000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 79, 28],⟨areaIndex (3,5,6),true,(49341/125000)⟩⟩, .regular ⟨.polynomial 52,[76, 75, 12],⟨areaIndex (4,6,7),true,(18687/62500)⟩⟩,
   .regular ⟨.polynomial 53,[30, 73, 13],⟨areaIndex (5,6,7),true,(333801/1000000)⟩⟩, .support 54 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [124, 8] ⟨areaIndex (0,1,8),true,(53303/500000)⟩,
   .regular ⟨.polynomial 55,[92],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[73, 98, 38, 119, 15, 7],⟨areaIndex (3,4,7),true,(97351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,4,5, false⟩,[72, 5, 46, 33, 15, 94],⟨areaIndex (4,5,6),true,(84559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[73, 41, 15, 23, 40, 113],⟨areaIndex (0,7,8),true,(43771/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(43771/200000)⟩, ⟨areaIndex (4,5,6),true,(84559/500000)⟩, ⟨areaIndex (3,4,7),true,(97351/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,8),true,(53303/500000)⟩, ⟨areaIndex (5,6,7),true,(333801/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(18687/62500)⟩, ⟨areaIndex (3,5,6),true,(49341/125000)⟩, ⟨areaIndex (3,4,6),true,(6321/20000)⟩,
   ⟨areaIndex (2,5,7),true,(350061/1000000)⟩, ⟨areaIndex (2,3,4),true,(322181/1000000)⟩, ⟨areaIndex (1,5,8),true,(69907/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[74, 42, 16, 24, 129, 109],⟨areaIndex (1,3,8),true,(257981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[75, 43, 17, 25, 126, 109, 105],⟨areaIndex (1,7,8),true,(63253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[75, 3, 50, 120, 131, 16, 111],⟨areaIndex (1,3,6),true,(347543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[76, 4, 51, 121, 7, 109, 14],⟨areaIndex (1,6,8),true,(34389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[76, 83, 4, 20, 76],⟨areaIndex (0,5,8),false,(224553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[77, 84, 5, 21, 23, 101, 7],⟨areaIndex (3,4,8),true,(140443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,7, false⟩,[1, 42, 119, 54, 120, 6],⟨areaIndex (0,6,7),true,(98461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[2, 43, 120, 55, 132, 111, 5],⟨areaIndex (1,6,7),true,(275403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[78, 109, 116, 48, 77, 75],⟨areaIndex (1,5,7),false,(828043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[79, 110, 117, 49, 23, 19],⟨areaIndex (3,4,7),true,(423/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[80, 111, 118, 50, 22, 109, 106],⟨areaIndex (4,5,7),true,(10949/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[81, 112, 119, 51, 7, 31, 98],⟨areaIndex (6,7,8),true,(57241/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(57241/500000)⟩, ⟨areaIndex (4,5,7),true,(10949/62500)⟩, ⟨areaIndex (3,4,7),true,(423/4000)⟩,
   ⟨areaIndex (1,5,7),false,(828043/1000000)⟩, ⟨areaIndex (1,6,7),true,(275403/1000000)⟩, ⟨areaIndex (0,6,7),true,(98461/500000)⟩,
   ⟨areaIndex (3,4,8),true,(140443/1000000)⟩, ⟨areaIndex (0,5,8),false,(224553/500000)⟩, ⟨areaIndex (1,6,8),true,(34389/250000)⟩,
   ⟨areaIndex (1,3,6),true,(347543/1000000)⟩, ⟨areaIndex (1,7,8),true,(63253/250000)⟩, ⟨areaIndex (1,3,8),true,(257981/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[80, 6, 118, 11, 138, 47, 130],⟨areaIndex (0,6,8),true,(10879/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,3,5, true⟩,[80, 20, 118, 10, 80],⟨areaIndex (3,5,6),false,(68601/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,5,7, false⟩,[81, 21, 119, 11, 5, 66],⟨areaIndex (5,6,7),false,(219263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[6, 20, 7, 120, 144, 89, 56],⟨areaIndex (0,3,6),false,(337919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[7, 21, 8, 121, 143, 130],⟨areaIndex (0,5,6),true,(23087/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,3, true⟩,[8, 22, 9, 122, 84, 125],⟨areaIndex (1,3,6),false,(234481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[9, 23, 10, 123, 9],⟨areaIndex (1,6,7),false,(200621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[10, 24, 11, 124, 31, 8],⟨areaIndex (4,5,6),true,(179741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[11, 99, 18, 31, 129, 72],⟨areaIndex (3,5,8),true,(190701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[24, 73, 30, 122, 151, 150, 148],⟨areaIndex (0,1,7),true,(32449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,1, false⟩,[86, 105, 109, 16, 151, 150, 148],⟨areaIndex (0,1,8),true,(62567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,5,6, false⟩,[87, 106, 110, 17, 30, 3],⟨areaIndex (5,6,8),true,(25707/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(25707/200000)⟩, ⟨areaIndex (0,1,8),true,(62567/500000)⟩, ⟨areaIndex (0,1,7),true,(32449/250000)⟩,
   ⟨areaIndex (3,5,8),true,(190701/1000000)⟩, ⟨areaIndex (4,5,6),true,(179741/1000000)⟩, ⟨areaIndex (1,6,7),false,(200621/500000)⟩,
   ⟨areaIndex (1,3,6),false,(234481/500000)⟩, ⟨areaIndex (0,5,6),true,(23087/200000)⟩, ⟨areaIndex (0,3,6),false,(337919/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(219263/500000)⟩, ⟨areaIndex (3,5,6),false,(68601/125000)⟩, ⟨areaIndex (0,6,8),true,(10879/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,0,7, false⟩,[10, 0, 111, 3, 65, 138, 17],⟨areaIndex (0,7,8),true,(240117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,1,6, false⟩,[10, 13, 104, 1, 130, 6],⟨areaIndex (1,6,8),false,(93561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[11, 14, 105, 2, 122, 34, 16],⟨areaIndex (3,4,8),true,(3601/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,4,7, true⟩,[12, 15, 106, 3, 16, 33],⟨areaIndex (4,7,8),true,(54571/500000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 16],⟨areaIndex (0,5,7),true,(365061/500000)⟩⟩, .regular ⟨.polynomial 56,[25, 17],⟨areaIndex (1,5,7),true,(94861/125000)⟩⟩,
   .regular ⟨.polynomial 57,[54, 55, 3],⟨areaIndex (0,3,4),true,(59969/125000)⟩⟩, .regular ⟨.polynomial 58,[55, 47, 10],⟨areaIndex (0,3,5),true,(186243/250000)⟩⟩,
   .regular ⟨.polynomial 59,[57, 7, 4],⟨areaIndex (0,4,7),true,(460701/1000000)⟩⟩, .regular ⟨.polynomial 60,[105, 16, 38],⟨areaIndex (0,6,7),false,(12469/40000)⟩⟩,
   .regular ⟨.polynomial 61,[106, 9, 113],⟨areaIndex (0,5,8),false,(106961/250000)⟩⟩, .regular ⟨.polynomial 62,[18, 22, 11],⟨areaIndex (0,5,8),true,(8819/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8819/25000)⟩, ⟨areaIndex (0,5,8),false,(106961/250000)⟩, ⟨areaIndex (0,6,7),false,(12469/40000)⟩,
   ⟨areaIndex (0,4,7),true,(460701/1000000)⟩, ⟨areaIndex (0,3,5),true,(186243/250000)⟩, ⟨areaIndex (0,3,4),true,(59969/125000)⟩,
   ⟨areaIndex (1,5,7),true,(94861/125000)⟩, ⟨areaIndex (0,5,7),true,(365061/500000)⟩, ⟨areaIndex (4,7,8),true,(54571/500000)⟩,
   ⟨areaIndex (3,4,8),true,(3601/25000)⟩, ⟨areaIndex (1,6,8),false,(93561/500000)⟩, ⟨areaIndex (0,7,8),true,(240117/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[1, 19, 23],⟨areaIndex (5,6,8),false,(203619/1000000)⟩⟩, .regular ⟨.polynomial 63,[142, 33, 13],⟨areaIndex (1,5,8),true,(359091/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 125, 121],⟨areaIndex (3,4,6),true,(8251/25000)⟩⟩, .regular ⟨.polynomial 65,[18, 126, 15],⟨areaIndex (3,5,6),true,(103059/250000)⟩⟩,
   .regular ⟨.polynomial 66,[16, 119, 28],⟨areaIndex (5,6,7),true,(336017/1000000)⟩⟩, .regular ⟨.polynomial 67,[170, 159, 167, 10, 25],⟨areaIndex (0,1,4),true,(45967/250000)⟩⟩,
   .regular ⟨.polynomial 68,[160, 13, 9, 25, 8],⟨areaIndex (0,4,5),true,(194213/500000)⟩⟩, .regular ⟨.polynomial 69,[26, 18, 14, 30, 8],⟨areaIndex (0,6,7),true,(62609/250000)⟩⟩,
   .regular ⟨.polynomial 70,[12, 123, 8, 96, 116],⟨areaIndex (3,5,8),true,(6051/31250)⟩⟩, .regular ⟨.polynomial 71,[2, 124, 9, 34, 117],⟨areaIndex (4,5,8),true,(128681/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[172, 7, 164, 43, 30],⟨areaIndex (1,4,6),true,(2331/12500)⟩⟩, .regular ⟨.polynomial 73,[173, 6, 3, 152, 28],⟨areaIndex (0,5,6),true,(16991/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(16991/125000)⟩, ⟨areaIndex (1,4,6),true,(2331/12500)⟩, ⟨areaIndex (4,5,8),true,(128681/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6051/31250)⟩, ⟨areaIndex (0,6,7),true,(62609/250000)⟩, ⟨areaIndex (0,4,5),true,(194213/500000)⟩,
   ⟨areaIndex (0,1,4),true,(45967/250000)⟩, ⟨areaIndex (5,6,7),true,(336017/1000000)⟩, ⟨areaIndex (3,5,6),true,(103059/250000)⟩,
   ⟨areaIndex (3,4,6),true,(8251/25000)⟩, ⟨areaIndex (1,5,8),true,(359091/1000000)⟩, ⟨areaIndex (5,6,8),false,(203619/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 74,[0, 135, 35, 8, 11],⟨areaIndex (0,3,6),true,(282333/1000000)⟩⟩, .regular ⟨.polynomial 75,[1, 37, 36, 8, 12],⟨areaIndex (0,6,7),true,(255951/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 102, 21, 158, 41],⟨areaIndex (0,3,7),true,(11669/100000)⟩⟩, .regular ⟨.polynomial 76,[28, 134, 38, 157, 25],⟨areaIndex (0,4,8),true,(5813/50000)⟩⟩,
   .regular ⟨.polynomial 77,[16, 139, 39, 7, 15],⟨areaIndex (0,3,8),true,(66143/250000)⟩⟩, .regular ⟨.polynomial 78,[6, 0, 136, 182, 159, 4, 27],⟨areaIndex (0,3,4),true,(497589/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[24, 1, 133, 183, 16, 3, 128],⟨areaIndex (1,7,8),true,(924/3125)⟩⟩, .regular ⟨.polynomial 80,[44, 2, 134, 1, 9, 4, 129],⟨areaIndex (4,7,8),true,(61159/500000)⟩⟩,
   .regular ⟨.polynomial 81,[165, 174, 16, 14, 161, 2, 38],⟨areaIndex (0,4,5),true,(108021/250000)⟩⟩, .regular ⟨.polynomial 82,[109, 15, 27, 3, 165, 0, 124],⟨areaIndex (0,4,7),true,(231711/500000)⟩⟩,
   .regular ⟨.polynomial 83,[163, 0, 17, 16, 28, 176, 39],⟨areaIndex (0,4,5),true,(218643/500000)⟩⟩, .regular ⟨.polynomial 84,[19, 7, 146, 0, 14, 177, 134],⟨areaIndex (5,6,8),true,(42989/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(42989/250000)⟩, ⟨areaIndex (0,4,5),true,(218643/500000)⟩, ⟨areaIndex (0,4,7),true,(231711/500000)⟩,
   ⟨areaIndex (0,4,5),true,(108021/250000)⟩, ⟨areaIndex (4,7,8),true,(61159/500000)⟩, ⟨areaIndex (1,7,8),true,(924/3125)⟩,
   ⟨areaIndex (0,3,4),true,(497589/1000000)⟩, ⟨areaIndex (0,3,8),true,(66143/250000)⟩, ⟨areaIndex (0,4,8),true,(5813/50000)⟩,
   ⟨areaIndex (0,3,7),true,(11669/100000)⟩, ⟨areaIndex (0,6,7),true,(255951/1000000)⟩, ⟨areaIndex (0,3,6),true,(282333/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 85,[4, 187, 5, 1, 166, 31, 25],⟨areaIndex (1,4,7),true,(487499/1000000)⟩⟩, .regular ⟨.polynomial 86,[50, 187, 31, 179, 0, 13, 27],⟨areaIndex (1,4,5),true,(98249/200000)⟩⟩,
   .regular ⟨.polynomial 87,[114, 49, 141, 13, 148, 14, 28],⟨areaIndex (3,5,8),true,(101007/500000)⟩⟩, .regular ⟨.polynomial 88,[3, 12, 150, 34, 0, 13, 78],⟨areaIndex (3,5,6),true,(413281/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 170, 151, 2, 1, 17, 132],⟨areaIndex (5,6,8),true,(91299/500000)⟩⟩, .regular ⟨.polynomial 35,[16, 144, 152, 36, 52, 117, 50],⟨areaIndex (0,3,8),true,(134807/500000)⟩⟩,
   .regular ⟨.polynomial 89,[140, 0, 3],⟨areaIndex (0,5,8),false,(40837/100000)⟩⟩, .regular ⟨.polynomial 43,[0, 54, 2],⟨areaIndex (0,5,6),false,(58491/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(58491/500000)⟩, ⟨areaIndex (0,5,8),false,(40837/100000)⟩, ⟨areaIndex (0,3,8),true,(134807/500000)⟩,
   ⟨areaIndex (5,6,8),true,(91299/500000)⟩, ⟨areaIndex (3,5,6),true,(413281/1000000)⟩, ⟨areaIndex (3,5,8),true,(101007/500000)⟩,
   ⟨areaIndex (1,4,5),true,(98249/200000)⟩, ⟨areaIndex (1,4,7),true,(487499/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  exact false_of_endpoints (l := 20) (u := 0)
    (index := areaIndex (0,5,6)) (low := (16991/125000))
    (high := (58491/500000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpmStage1
