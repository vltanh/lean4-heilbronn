module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((937353/4000000),(697543/2000000)), ((24607/200000),(266491/1000000)), ((1382651/2000000),(881437/1000000)), ((678043/1000000),(907/1000)), ((24607/200000),(266491/1000000)), ((321717/400000),(990183/1000000)), ((43207/200000),(268211/500000)), ((187031/1000000),(64207/100000)), ((471993/1000000),(756971/1000000)), ((9711/40000),(687/1250)), ((352143/500000),(209447/250000)), ((639833/1000000),(832319/1000000)), ((841539/1000000),(1)), ((61313/500000),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,6,8) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(1238922961339/2000000000000)⟩, ⟨areaIndex (2,3,8),false,(259358194597/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(1865352941867/2000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(1648227967/2000000000)⟩, ⟨areaIndex (1,3,5),false,(195989715919/200000000000)⟩, ⟨areaIndex (1,3,4),false,(175393/200000)⟩,
   ⟨areaIndex (1,2,4),false,(379201/500000)⟩, ⟨areaIndex (1,2,3),false,(343935307/500000000)⟩, ⟨areaIndex (0,4,9),false,(3181728236859/4000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(3023379/4000000)⟩, ⟨areaIndex (0,3,4),false,(568856428867/800000000000)⟩, ⟨areaIndex (0,2,5),false,(2664918115623/4000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(1681629508709/2000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(135069/400000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(97140142847/250000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(87559/200000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(24607/200000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1541296288991/2000000000000)⟩, ⟨areaIndex (1,3,4),true,(733509/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(8251135659/80000000000)⟩, ⟨areaIndex (1,2,4),true,(849669/2000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(160408531503/500000000000)⟩, ⟨areaIndex (0,4,8),true,(659580117057/2000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(712592015249/1600000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(629826566171/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(1972487879517/4000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(4328661265169/8000000000000)⟩, ⟨areaIndex (0,1,8),true,(859724781223/4000000000000)⟩, ⟨areaIndex (0,1,7),true,(223288058337/2000000000000)⟩,
   ⟨areaIndex (0,1,4),true,(24607/200000)⟩, ⟨areaIndex (0,1,3),true,(231143571133/800000000000)⟩, ⟨areaIndex (0,1,2),true,(796439786157/8000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (1238922961339/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (259358194597/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (1865352941867/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1648227967/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (195989715919/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (175393/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (379201/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (343935307/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (3181728236859/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (3023379/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (568856428867/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (2664918115623/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1681629508709/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (135069/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (97140142847/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (87559/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (24607/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1541296288991/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (733509/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (8251135659/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (849669/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (160408531503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (659580117057/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (712592015249/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (629826566171/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1972487879517/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (4328661265169/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (859724781223/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (223288058337/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (24607/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (231143571133/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (796439786157/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,8) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,6,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 4 5 6

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 1 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 8 0 2 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 8 2 4 6 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,4,6,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,6,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (2,6,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 7 1 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 6 7 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,6,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 50, 21],⟨areaIndex (0,3,4),true,(51579/100000)⟩⟩, .regular ⟨.polynomial 0,[11, 53, 22],⟨areaIndex (0,4,8),false,(525071/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[48, 44, 35],⟨areaIndex (1,2,3),true,(289139/1000000)⟩⟩, .regular ⟨.polynomial 2,[49, 38, 27],⟨areaIndex (1,2,8),true,(289139/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 45, 25],⟨areaIndex (1,4,8),false,(138193/200000)⟩⟩, .regular ⟨.polynomial 4,[49, 41, 46, 44, 0],⟨areaIndex (1,3,6),true,(111243/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 30, 59, 37, 6],⟨areaIndex (0,2,7),true,(4403/31250)⟩⟩, .regular ⟨.polynomial 6,[54, 31, 3, 38, 7],⟨areaIndex (1,2,7),true,(107189/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 29, 60, 52, 18],⟨areaIndex (1,3,8),true,(133723/1000000)⟩⟩, .regular ⟨.polynomial 8,[66, 30, 61, 43, 19],⟨areaIndex (2,3,8),true,(80767/500000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 11, 62, 44, 67],⟨areaIndex (3,4,8),false,(55389/250000)⟩⟩, .regular ⟨.polynomial 9,[67, 33, 62, 45, 21],⟨areaIndex (2,4,5),true,(77631/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(77631/500000)⟩, ⟨areaIndex (3,4,8),false,(55389/250000)⟩, ⟨areaIndex (2,3,8),true,(80767/500000)⟩,
   ⟨areaIndex (1,3,8),true,(133723/1000000)⟩, ⟨areaIndex (1,2,7),true,(107189/1000000)⟩, ⟨areaIndex (0,2,7),true,(4403/31250)⟩,
   ⟨areaIndex (1,3,6),true,(111243/1000000)⟩, ⟨areaIndex (1,4,8),false,(138193/200000)⟩, ⟨areaIndex (1,2,8),true,(289139/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(289139/1000000)⟩, ⟨areaIndex (0,4,8),false,(525071/1000000)⟩, ⟨areaIndex (0,3,4),true,(51579/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[42, 30, 37, 33, 13],⟨areaIndex (4,6,8),true,(100043/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 31, 38, 33, 14],⟨areaIndex (5,6,8),true,(59843/250000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 8, 28, 11, 43, 58, 18],⟨areaIndex (2,4,6),true,(114677/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 6, 39, 59, 45, 57, 22],⟨areaIndex (4,7,8),true,(15497/100000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 7, 40, 59, 43, 58, 23],⟨areaIndex (5,7,8),true,(43701/250000)⟩⟩, .regular ⟨.polynomial 15,[16, 41, 38, 10, 69, 48, 15],⟨areaIndex (2,3,7),true,(132783/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 10, 58, 0, 61, 49, 23],⟨areaIndex (2,5,7),true,(111721/1000000)⟩⟩, .regular ⟨.polynomial 17,[75, 36, 50, 71, 12, 40, 20],⟨areaIndex (0,4,7),true,(65173/250000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 37, 46, 41, 51, 38, 21],⟨areaIndex (4,6,7),true,(21563/200000)⟩⟩, .regular ⟨.polynomial 19,[55, 34, 43, 44, 9, 37, 23],⟨areaIndex (4,7,9),true,(18791/200000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 59, 1],⟨areaIndex (1,4,7),true,(58763/200000)⟩⟩, .regular ⟨.polynomial 21,[54, 47, 7],⟨areaIndex (2,4,8),true,(34097/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(34097/100000)⟩, ⟨areaIndex (1,4,7),true,(58763/200000)⟩, ⟨areaIndex (4,7,9),true,(18791/200000)⟩,
   ⟨areaIndex (4,6,7),true,(21563/200000)⟩, ⟨areaIndex (0,4,7),true,(65173/250000)⟩, ⟨areaIndex (2,5,7),true,(111721/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(132783/1000000)⟩, ⟨areaIndex (5,7,8),true,(43701/250000)⟩, ⟨areaIndex (4,7,8),true,(15497/100000)⟩,
   ⟨areaIndex (2,4,6),true,(114677/1000000)⟩, ⟨areaIndex (5,6,8),true,(59843/250000)⟩, ⟨areaIndex (4,6,8),true,(100043/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[55, 47, 2],⟨areaIndex (2,4,9),true,(55991/200000)⟩⟩, .regular ⟨.polynomial 23,[46, 42, 9],⟨areaIndex (3,4,7),true,(34097/100000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 44, 12],⟨areaIndex (3,5,6),true,(106343/250000)⟩⟩, .regular ⟨.polynomial 25,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[38, 49, 78, 80, 87, 70, 5],⟨areaIndex (1,7,8),true,(60851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[38, 49, 78, 81, 41, 40],⟨areaIndex (0,2,8),false,(715879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[39, 50, 79, 82, 90, 35, 70],⟨areaIndex (1,4,8),false,(630883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[40, 51, 80, 83, 87, 34, 19],⟨areaIndex (2,4,8),false,(541537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[41, 52, 81, 84, 87, 4],⟨areaIndex (2,5,8),false,(645057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[41, 11, 81, 13, 95, 80, 78],⟨areaIndex (1,2,7),true,(132571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[41, 16, 76, 0, 92, 87, 86],⟨areaIndex (0,7,8),true,(164177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[42, 17, 77, 1, 71, 60, 53],⟨areaIndex (6,7,8),true,(118147/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(118147/1000000)⟩, ⟨areaIndex (0,7,8),true,(164177/1000000)⟩, ⟨areaIndex (1,2,7),true,(132571/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(645057/1000000)⟩, ⟨areaIndex (2,4,8),false,(541537/1000000)⟩, ⟨areaIndex (1,4,8),false,(630883/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(715879/1000000)⟩, ⟨areaIndex (1,7,8),true,(60851/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,6),true,(106343/250000)⟩, ⟨areaIndex (3,4,7),true,(34097/100000)⟩, ⟨areaIndex (2,4,9),true,(55991/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[41, 57, 74, 27, 81, 68, 11],⟨areaIndex (2,8,9),true,(121507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,9, false⟩,[6, 24, 73, 76, 82, 12, 0],⟨areaIndex (2,6,9),true,(124761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,4, true⟩,[7, 25, 74, 77, 43, 27],⟨areaIndex (3,4,6),false,(26043/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[8, 26, 75, 78, 81, 13, 56],⟨areaIndex (3,6,7),true,(129553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 14, 71, 22, 102, 101, 100],⟨areaIndex (0,1,7),true,(31177/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[44, 15, 72, 23, 70, 14, 55],⟨areaIndex (5,6,7),true,(130507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[10, 26, 66, 73, 98, 95],⟨areaIndex (0,2,7),true,(16117/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[11, 27, 67, 74, 77, 33],⟨areaIndex (2,3,7),true,(146923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 27, 68, 25, 76, 63, 59],⟨areaIndex (3,7,9),true,(5131/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[6, 32, 63, 66, 77, 20, 7],⟨areaIndex (2,8,9),true,(124241/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 17, 70],⟨areaIndex (1,2,8),true,(347273/1000000)⟩⟩, .regular ⟨.polynomial 26,[73, 71, 11],⟨areaIndex (2,6,8),true,(304147/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(304147/1000000)⟩, ⟨areaIndex (1,2,8),true,(347273/1000000)⟩, ⟨areaIndex (2,8,9),true,(124241/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(5131/40000)⟩, ⟨areaIndex (2,3,7),true,(146923/1000000)⟩, ⟨areaIndex (0,2,7),true,(16117/100000)⟩,
   ⟨areaIndex (5,6,7),true,(130507/1000000)⟩, ⟨areaIndex (0,1,7),true,(31177/250000)⟩, ⟨areaIndex (3,6,7),true,(129553/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(26043/40000)⟩, ⟨areaIndex (2,6,9),true,(124761/1000000)⟩, ⟨areaIndex (2,8,9),true,(121507/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 6,[95, 72, 1, 79, 16],⟨areaIndex (1,2,7),true,(33149/250000)⟩⟩, .regular ⟨.polynomial 27,[110, 23, 48, 91, 54],⟨areaIndex (0,3,7),true,(41759/250000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 68, 2, 71, 51],⟨areaIndex (4,6,8),true,(57831/250000)⟩⟩, .regular ⟨.polynomial 11,[78, 69, 3, 71, 52],⟨areaIndex (5,6,8),true,(248389/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[83, 43, 76, 96, 28, 94, 59],⟨areaIndex (4,7,8),true,(40837/250000)⟩⟩, .regular ⟨.polynomial 16,[75, 4, 93, 9, 96, 84, 58],⟨areaIndex (2,5,7),true,(116399/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[98, 78, 75, 5, 45, 85, 23],⟨areaIndex (2,3,7),true,(147387/1000000)⟩⟩, .regular ⟨.polynomial 17,[111, 72, 86, 107, 12, 76, 56],⟨areaIndex (0,4,7),true,(133981/500000)⟩⟩,
   .regular ⟨.polynomial 29,[90, 14, 78, 82, 44, 16, 28],⟨areaIndex (4,6,7),true,(131571/1000000)⟩⟩, .regular ⟨.polynomial 19,[91, 70, 79, 80, 45, 12, 29],⟨areaIndex (4,7,9),true,(51327/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 106, 13],⟨areaIndex (0,3,9),true,(388311/1000000)⟩⟩, .regular ⟨.polynomial 20,[98, 96, 2],⟨areaIndex (1,4,7),true,(317571/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(317571/1000000)⟩, ⟨areaIndex (0,3,9),true,(388311/1000000)⟩, ⟨areaIndex (4,7,9),true,(51327/500000)⟩,
   ⟨areaIndex (4,6,7),true,(131571/1000000)⟩, ⟨areaIndex (0,4,7),true,(133981/500000)⟩, ⟨areaIndex (2,3,7),true,(147387/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(116399/1000000)⟩, ⟨areaIndex (4,7,8),true,(40837/250000)⟩, ⟨areaIndex (5,6,8),true,(248389/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(57831/250000)⟩, ⟨areaIndex (0,3,7),true,(41759/250000)⟩, ⟨areaIndex (1,2,7),true,(33149/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[91, 84, 7],⟨areaIndex (2,4,8),true,(87337/250000)⟩⟩, .regular ⟨.polynomial 22,[92, 84, 3],⟨areaIndex (2,4,9),true,(144327/500000)⟩⟩,
   .regular ⟨.polynomial 23,[83, 79, 9],⟨areaIndex (3,4,7),true,(87337/250000)⟩⟩, .regular ⟨.polynomial 24,[83, 81, 11],⟨areaIndex (3,5,6),true,(434389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[34, 88, 29, 21, 5, 96, 79],⟨areaIndex (3,7,9),true,(131363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[75, 86, 115, 117, 24, 107, 5],⟨areaIndex (1,7,8),true,(63259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[74, 8, 114, 10, 128, 113, 111],⟨areaIndex (1,2,7),true,(132643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[74, 12, 109, 0, 125, 120, 119],⟨areaIndex (0,7,8),true,(83383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[75, 13, 110, 1, 104, 20, 86],⟨areaIndex (6,7,8),true,(121547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,9, false⟩,[38, 18, 105, 108, 114, 7, 23],⟨areaIndex (2,6,9),true,(126447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[39, 19, 106, 109, 112, 7, 87],⟨areaIndex (3,6,7),true,(32697/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[74, 8, 102, 16, 133, 132, 131],⟨areaIndex (0,1,7),true,(31281/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(31281/250000)⟩, ⟨areaIndex (3,6,7),true,(32697/250000)⟩, ⟨areaIndex (2,6,9),true,(126447/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(121547/1000000)⟩, ⟨areaIndex (0,7,8),true,(83383/500000)⟩, ⟨areaIndex (1,2,7),true,(132643/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(63259/500000)⟩, ⟨areaIndex (3,7,9),true,(131363/1000000)⟩, ⟨areaIndex (3,5,6),true,(434389/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(87337/250000)⟩, ⟨areaIndex (2,4,9),true,(144327/500000)⟩, ⟨areaIndex (2,4,8),true,(87337/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[75, 9, 103, 17, 101, 8, 86],⟨areaIndex (5,6,7),true,(5261/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[34, 22, 91, 94, 105, 11, 3],⟨areaIndex (2,8,9),true,(31431/250000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 8, 98],⟨areaIndex (1,2,8),true,(352161/1000000)⟩⟩, .regular ⟨.polynomial 26,[101, 99, 6],⟨areaIndex (2,6,8),true,(307547/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[123, 100, 1, 107, 44],⟨areaIndex (1,2,7),true,(33359/250000)⟩⟩, .regular ⟨.polynomial 27,[138, 14, 76, 119, 82],⟨areaIndex (0,3,7),true,(42449/250000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 96, 2, 99, 79],⟨areaIndex (4,6,8),true,(235547/1000000)⟩⟩, .regular ⟨.polynomial 11,[106, 97, 3, 99, 80],⟨areaIndex (5,6,8),true,(31201/125000)⟩⟩,
   .regular ⟨.polynomial 13,[111, 71, 104, 124, 19, 122, 87],⟨areaIndex (4,7,8),true,(164481/1000000)⟩⟩, .regular ⟨.polynomial 14,[27, 72, 105, 124, 108, 123, 88],⟨areaIndex (5,7,8),true,(22419/125000)⟩⟩,
   .regular ⟨.polynomial 16,[104, 5, 122, 27, 125, 113, 87],⟨areaIndex (2,5,7),true,(116553/1000000)⟩⟩, .regular ⟨.polynomial 28,[127, 107, 104, 6, 74, 114, 52],⟨areaIndex (2,3,7),true,(14751/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14751/100000)⟩, ⟨areaIndex (2,5,7),true,(116553/1000000)⟩, ⟨areaIndex (5,7,8),true,(22419/125000)⟩,
   ⟨areaIndex (4,7,8),true,(164481/1000000)⟩, ⟨areaIndex (5,6,8),true,(31201/125000)⟩, ⟨areaIndex (4,6,8),true,(235547/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(42449/250000)⟩, ⟨areaIndex (1,2,7),true,(33359/250000)⟩, ⟨areaIndex (2,6,8),true,(307547/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(352161/1000000)⟩, ⟨areaIndex (2,8,9),true,(31431/250000)⟩, ⟨areaIndex (5,6,7),true,(5261/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[118, 11, 106, 110, 72, 13, 56],⟨areaIndex (4,6,7),true,(66281/500000)⟩⟩, .regular ⟨.polynomial 19,[119, 98, 107, 108, 73, 20, 57],⟨areaIndex (4,7,9),true,(51591/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 134, 21],⟨areaIndex (0,3,9),true,(394159/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 21, 111],⟨areaIndex (1,2,8),true,(176477/500000)⟩⟩,
   .regular ⟨.polynomial 20,[127, 125, 3],⟨areaIndex (1,4,7),true,(159281/500000)⟩⟩, .regular ⟨.polynomial 21,[120, 113, 8],⟨areaIndex (2,4,8),true,(350481/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[121, 113, 4],⟨areaIndex (2,4,9),true,(144591/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 115, 9],⟨areaIndex (2,5,8),true,(77781/200000)⟩⟩,
   .regular ⟨.polynomial 23,[113, 109, 11],⟨areaIndex (3,4,7),true,(350481/1000000)⟩⟩, .regular ⟨.polynomial 24,[113, 111, 13],⟨areaIndex (3,5,6),true,(54451/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[64, 118, 26, 51, 7, 126, 109],⟨areaIndex (3,7,9),true,(132123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[105, 116, 145, 147, 23, 137, 6],⟨areaIndex (1,7,8),true,(63351/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(63351/500000)⟩, ⟨areaIndex (3,7,9),true,(132123/1000000)⟩, ⟨areaIndex (3,5,6),true,(54451/125000)⟩,
   ⟨areaIndex (3,4,7),true,(350481/1000000)⟩, ⟨areaIndex (2,5,8),true,(77781/200000)⟩, ⟨areaIndex (2,4,9),true,(144591/500000)⟩,
   ⟨areaIndex (2,4,8),true,(350481/1000000)⟩, ⟨areaIndex (1,4,7),true,(159281/500000)⟩, ⟨areaIndex (1,2,8),true,(176477/500000)⟩,
   ⟨areaIndex (0,3,9),true,(394159/1000000)⟩, ⟨areaIndex (4,7,9),true,(51591/500000)⟩, ⟨areaIndex (4,6,7),true,(66281/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[103, 12, 138, 19, 154, 149, 148],⟨areaIndex (0,7,8),true,(166787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[104, 13, 139, 20, 133, 21, 115],⟨areaIndex (6,7,8),true,(61003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,2,9, false⟩,[67, 19, 134, 137, 143, 7, 24],⟨areaIndex (2,6,9),true,(126743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[68, 20, 135, 138, 141, 6, 116],⟨areaIndex (3,6,7),true,(26191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[103, 7, 131, 16, 162, 161, 160],⟨areaIndex (0,1,7),true,(15641/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[104, 8, 132, 17, 130, 7, 115],⟨areaIndex (5,6,7),true,(65831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[70, 21, 126, 133, 149, 14],⟨areaIndex (1,2,7),true,(33393/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[64, 24, 121, 124, 135, 12, 4],⟨areaIndex (2,8,9),true,(62921/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 8, 128],⟨areaIndex (1,2,8),true,(176637/500000)⟩⟩, .regular ⟨.polynomial 26,[131, 129, 7],⟨areaIndex (2,6,8),true,(154003/500000)⟩⟩,
   .regular ⟨.polynomial 6,[153, 130, 1, 137, 74],⟨areaIndex (1,2,7),true,(133627/1000000)⟩⟩, .regular ⟨.polynomial 27,[168, 14, 106, 149, 112],⟨areaIndex (0,3,7),true,(170169/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(170169/1000000)⟩, ⟨areaIndex (1,2,7),true,(133627/1000000)⟩, ⟨areaIndex (2,6,8),true,(154003/500000)⟩,
   ⟨areaIndex (1,2,8),true,(176637/500000)⟩, ⟨areaIndex (2,8,9),true,(62921/500000)⟩, ⟨areaIndex (1,2,7),true,(33393/250000)⟩,
   ⟨areaIndex (5,6,7),true,(65831/500000)⟩, ⟨areaIndex (0,1,7),true,(15641/125000)⟩, ⟨areaIndex (3,6,7),true,(26191/200000)⟩,
   ⟨areaIndex (2,6,9),true,(126743/1000000)⟩, ⟨areaIndex (6,7,8),true,(61003/500000)⟩, ⟨areaIndex (0,7,8),true,(166787/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[18, 126, 2, 129, 109],⟨areaIndex (4,6,8),true,(118059/500000)⟩⟩, .regular ⟨.polynomial 11,[17, 127, 3, 129, 110],⟨areaIndex (5,6,8),true,(31237/125000)⟩⟩,
   .regular ⟨.polynomial 13,[141, 101, 134, 154, 20, 152, 117],⟨areaIndex (4,7,8),true,(82317/500000)⟩⟩, .regular ⟨.polynomial 14,[28, 102, 135, 154, 19, 153, 118],⟨areaIndex (5,7,8),true,(179429/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[134, 5, 152, 28, 155, 143, 117],⟨areaIndex (2,5,7),true,(116591/1000000)⟩⟩, .regular ⟨.polynomial 28,[157, 137, 134, 6, 104, 144, 82],⟨areaIndex (2,3,7),true,(147539/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[148, 12, 136, 140, 102, 14, 86],⟨areaIndex (4,6,7),true,(26539/200000)⟩⟩, .regular ⟨.polynomial 19,[149, 128, 137, 138, 103, 20, 87],⟨areaIndex (4,7,9),true,(6457/62500)⟩⟩,
   .regular ⟨.polynomial 30,[8, 164, 21],⟨areaIndex (0,3,9),true,(98823/250000)⟩⟩, .regular ⟨.polynomial 31,[10, 21, 141],⟨areaIndex (1,2,8),true,(353329/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[157, 155, 3],⟨areaIndex (1,4,7),true,(63739/200000)⟩⟩, .regular ⟨.polynomial 21,[150, 143, 8],⟨areaIndex (2,4,8),true,(175317/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(175317/500000)⟩, ⟨areaIndex (1,4,7),true,(63739/200000)⟩, ⟨areaIndex (1,2,8),true,(353329/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(98823/250000)⟩, ⟨areaIndex (4,7,9),true,(6457/62500)⟩, ⟨areaIndex (4,6,7),true,(26539/200000)⟩,
   ⟨areaIndex (2,3,7),true,(147539/1000000)⟩, ⟨areaIndex (2,5,7),true,(116591/1000000)⟩, ⟨areaIndex (5,7,8),true,(179429/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(82317/500000)⟩, ⟨areaIndex (5,6,8),true,(31237/125000)⟩, ⟨areaIndex (4,6,8),true,(118059/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[151, 143, 4],⟨areaIndex (2,4,9),true,(9041/31250)⟩⟩, .regular ⟨.polynomial 32,[8, 145, 9],⟨areaIndex (2,5,8),true,(19451/50000)⟩⟩,
   .regular ⟨.polynomial 23,[143, 139, 11],⟨areaIndex (3,4,7),true,(175317/500000)⟩⟩, .regular ⟨.polynomial 24,[143, 141, 13],⟨areaIndex (3,5,6),true,(54487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[94, 148, 27, 81, 7, 156, 139],⟨areaIndex (3,7,9),true,(13227/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[135, 146, 175, 177, 24, 167, 6],⟨areaIndex (1,7,8),true,(396/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[133, 12, 168, 19, 184, 179, 178],⟨areaIndex (0,7,8),true,(20849/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[134, 13, 169, 20, 163, 21, 145],⟨areaIndex (6,7,8),true,(30517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,2,9, false⟩,[97, 19, 164, 167, 173, 7, 24],⟨areaIndex (2,6,9),true,(6339/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[98, 20, 165, 168, 171, 6, 146],⟨areaIndex (3,6,7),true,(65489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[133, 7, 161, 16, 192, 191, 190],⟨areaIndex (0,1,7),true,(125129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[134, 8, 162, 17, 160, 7, 145],⟨areaIndex (5,6,7),true,(26339/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(26339/200000)⟩, ⟨areaIndex (0,1,7),true,(125129/1000000)⟩, ⟨areaIndex (3,6,7),true,(65489/500000)⟩,
   ⟨areaIndex (2,6,9),true,(6339/50000)⟩, ⟨areaIndex (6,7,8),true,(30517/250000)⟩, ⟨areaIndex (0,7,8),true,(20849/125000)⟩,
   ⟨areaIndex (1,7,8),true,(396/3125)⟩, ⟨areaIndex (3,7,9),true,(13227/100000)⟩, ⟨areaIndex (3,5,6),true,(54487/125000)⟩,
   ⟨areaIndex (3,4,7),true,(175317/500000)⟩, ⟨areaIndex (2,5,8),true,(19451/50000)⟩, ⟨areaIndex (2,4,9),true,(9041/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[100, 21, 156, 163, 179, 14],⟨areaIndex (1,2,7),true,(33409/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[94, 24, 151, 154, 165, 12, 4],⟨areaIndex (2,8,9),true,(62933/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 8, 158],⟨areaIndex (1,2,8),true,(88339/250000)⟩⟩, .regular ⟨.polynomial 26,[161, 159, 7],⟨areaIndex (2,6,8),true,(77017/250000)⟩⟩,
   .regular ⟨.polynomial 6,[183, 160, 1, 167, 104],⟨areaIndex (1,2,7),true,(133641/1000000)⟩⟩, .regular ⟨.polynomial 27,[198, 14, 136, 179, 142],⟨areaIndex (0,3,7),true,(170219/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 156, 2, 159, 139],⟨areaIndex (4,6,8),true,(47239/200000)⟩⟩, .regular ⟨.polynomial 11,[17, 157, 3, 159, 140],⟨areaIndex (5,6,8),true,(6249/25000)⟩⟩,
   .regular ⟨.polynomial 13,[171, 131, 164, 184, 20, 182, 147],⟨areaIndex (4,7,8),true,(32931/200000)⟩⟩, .regular ⟨.polynomial 28,[185, 165, 162, 4, 132, 172, 110],⟨areaIndex (2,3,7),true,(147541/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[176, 10, 164, 168, 130, 12, 114],⟨areaIndex (4,6,7),true,(33181/250000)⟩⟩, .regular ⟨.polynomial 19,[177, 156, 165, 166, 131, 18, 115],⟨areaIndex (4,7,9),true,(103337/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(103337/1000000)⟩, ⟨areaIndex (4,6,7),true,(33181/250000)⟩, ⟨areaIndex (2,3,7),true,(147541/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(32931/200000)⟩, ⟨areaIndex (5,6,8),true,(6249/25000)⟩, ⟨areaIndex (4,6,8),true,(47239/200000)⟩,
   ⟨areaIndex (0,3,7),true,(170219/1000000)⟩, ⟨areaIndex (1,2,7),true,(133641/1000000)⟩, ⟨areaIndex (2,6,8),true,(77017/250000)⟩,
   ⟨areaIndex (1,2,8),true,(88339/250000)⟩, ⟨areaIndex (2,8,9),true,(62933/500000)⟩, ⟨areaIndex (1,2,7),true,(33409/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[6, 192, 19],⟨areaIndex (0,3,9),true,(395489/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 19, 169],⟨areaIndex (1,2,8),true,(353361/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[185, 183, 3],⟨areaIndex (1,4,7),true,(79681/250000)⟩⟩, .regular ⟨.polynomial 21,[178, 171, 6],⟨areaIndex (2,4,8),true,(70131/200000)⟩⟩,
   .regular ⟨.polynomial 22,[179, 171, 4],⟨areaIndex (2,4,9),true,(289337/1000000)⟩⟩, .regular ⟨.polynomial 23,[170, 166, 8],⟨areaIndex (3,4,7),true,(70131/200000)⟩⟩,
   .regular ⟨.polynomial 24,[170, 168, 10],⟨areaIndex (3,5,6),true,(10899/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[121, 175, 24, 108, 6, 183, 166],⟨areaIndex (3,7,9),true,(16537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[162, 173, 202, 204, 21, 194, 5],⟨areaIndex (1,7,8),true,(31681/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[160, 11, 195, 16, 211, 206, 205],⟨areaIndex (0,7,8),true,(166793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[161, 12, 196, 17, 190, 18, 172],⟨areaIndex (6,7,8),true,(122077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,9, false⟩,[124, 16, 191, 194, 200, 6, 21],⟨areaIndex (2,6,9),true,(126787/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(126787/1000000)⟩, ⟨areaIndex (6,7,8),true,(122077/1000000)⟩, ⟨areaIndex (0,7,8),true,(166793/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(31681/250000)⟩, ⟨areaIndex (3,7,9),true,(16537/125000)⟩, ⟨areaIndex (3,5,6),true,(10899/25000)⟩,
   ⟨areaIndex (3,4,7),true,(70131/200000)⟩, ⟨areaIndex (2,4,9),true,(289337/1000000)⟩, ⟨areaIndex (2,4,8),true,(70131/200000)⟩,
   ⟨areaIndex (1,4,7),true,(79681/250000)⟩, ⟨areaIndex (1,2,8),true,(353361/1000000)⟩, ⟨areaIndex (0,3,9),true,(395489/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[125, 17, 192, 195, 198, 6, 173],⟨areaIndex (3,6,7),true,(130981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[160, 7, 188, 15, 186, 6, 171],⟨areaIndex (5,6,7),true,(65851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[126, 17, 182, 189, 205, 12],⟨areaIndex (1,2,7),true,(66821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[120, 20, 177, 180, 191, 10, 3],⟨areaIndex (2,8,9),true,(125871/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 7, 184],⟨areaIndex (1,2,8),true,(176683/500000)⟩⟩, .regular ⟨.polynomial 26,[187, 185, 6],⟨areaIndex (2,6,8),true,(308077/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[209, 186, 1, 193, 130],⟨areaIndex (1,2,7),true,(133643/1000000)⟩⟩, .regular ⟨.polynomial 27,[224, 13, 162, 205, 168],⟨areaIndex (0,3,7),true,(85113/500000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 182, 2, 185, 165],⟨areaIndex (4,6,8),true,(118103/500000)⟩⟩, .regular ⟨.polynomial 13,[196, 156, 189, 209, 17, 207, 172],⟨areaIndex (4,7,8),true,(82329/500000)⟩⟩,
   .regular ⟨.polynomial 29,[200, 8, 188, 192, 154, 9, 138],⟨areaIndex (4,6,7),true,(13273/100000)⟩⟩, .regular ⟨.polynomial 19,[201, 180, 189, 190, 155, 15, 139],⟨areaIndex (4,7,9),true,(51671/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(51671/500000)⟩, ⟨areaIndex (4,6,7),true,(13273/100000)⟩, ⟨areaIndex (4,7,8),true,(82329/500000)⟩,
   ⟨areaIndex (4,6,8),true,(118103/500000)⟩, ⟨areaIndex (0,3,7),true,(85113/500000)⟩, ⟨areaIndex (1,2,7),true,(133643/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(308077/1000000)⟩, ⟨areaIndex (1,2,8),true,(176683/500000)⟩, ⟨areaIndex (2,8,9),true,(125871/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(66821/500000)⟩, ⟨areaIndex (5,6,7),true,(65851/500000)⟩, ⟨areaIndex (3,6,7),true,(130981/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[4, 216, 16],⟨areaIndex (0,3,9),true,(197761/500000)⟩⟩, .regular ⟨.polynomial 20,[208, 206, 2],⟨areaIndex (1,4,7),true,(31873/100000)⟩⟩,
   .regular ⟨.polynomial 21,[201, 194, 4],⟨areaIndex (2,4,8),true,(175329/500000)⟩⟩, .regular ⟨.polynomial 22,[202, 194, 3],⟨areaIndex (2,4,9),true,(144671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[142, 196, 18, 129, 3, 204, 187],⟨areaIndex (3,7,9),true,(1323/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[183, 194, 223, 225, 42, 215, 3],⟨areaIndex (1,7,8),true,(5069/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[181, 32, 216, 11, 210, 12, 192],⟨areaIndex (6,7,8),true,(61039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,9, false⟩,[144, 10, 211, 214, 220, 3, 15],⟨areaIndex (2,6,9),true,(31697/250000)⟩⟩,
   .regular ⟨.polynomial 26,[202, 200, 1],⟨areaIndex (2,6,8),true,(154039/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 195, 0, 198, 178],⟨areaIndex (4,6,8),true,(236207/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[212, 191, 200, 201, 166, 5, 150],⟨areaIndex (4,7,9),true,(103343/1000000)⟩⟩, .regular ⟨.polynomial 22,[210, 202, 0],⟨areaIndex (2,4,9),true,(289343/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(289343/1000000)⟩, ⟨areaIndex (4,7,9),true,(103343/1000000)⟩, ⟨areaIndex (4,6,8),true,(236207/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(154039/500000)⟩, ⟨areaIndex (2,6,9),true,(31697/250000)⟩, ⟨areaIndex (6,7,8),true,(61039/500000)⟩,
   ⟨areaIndex (1,7,8),true,(5069/40000)⟩, ⟨areaIndex (3,7,9),true,(1323/10000)⟩, ⟨areaIndex (2,4,9),true,(144671/500000)⟩,
   ⟨areaIndex (2,4,8),true,(175329/500000)⟩, ⟨areaIndex (1,4,7),true,(31873/100000)⟩, ⟨areaIndex (0,3,9),true,(197761/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[201, 198, 2],⟨areaIndex (3,4,6),true,(422207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,9, false⟩,[142, 3, 199, 202, 213, 1, 5],⟨areaIndex (2,8,9),true,(7867/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(7867/62500)⟩, ⟨areaIndex (3,4,6),true,(422207/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(379201/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(5069/40000)⟩, ⟨areaIndex (2,3,8),true,(80767/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(154039/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(7867/62500)⟩, ⟨areaIndex (3,4,6),true,(422207/1000000)⟩]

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
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhhStage1
