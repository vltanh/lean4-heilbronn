module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmLmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmpStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120533/1000000),(218637/500000)), ((52871/500000),(201211/500000)), ((363161/500000),(877311/1000000)), ((606093/1000000),(907/1000)), ((52871/500000),(458097/1000000)), ((617801/1000000),(1)), ((52871/500000),(665831/1000000)), ((6753/50000),(154693/200000)), ((6187/10000),(212053/250000)), ((46231/200000),(67859/125000)), ((99371/500000),(145557/250000)), ((48207/100000),(444261/500000)), ((889457/1000000),(1)), ((149017/1000000),(113437/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(37309221503/62500000000)⟩, ⟨areaIndex (2,5,9),false,(68563694357/100000000000)⟩, ⟨areaIndex (2,4,9),false,(6256616673/10000000000)⟩,
   ⟨areaIndex (2,4,5),false,(309160085793/500000000000)⟩, ⟨areaIndex (1,7,9),false,(40902816669/100000000000)⟩, ⟨areaIndex (1,4,9),false,(447129/500000)⟩,
   ⟨areaIndex (1,2,9),false,(87524472653/200000000000)⟩, ⟨areaIndex (1,2,4),false,(771569/1000000)⟩, ⟨areaIndex (0,5,9),false,(879467/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(109556880609/125000000000)⟩, ⟨areaIndex (0,2,4),false,(413390939469/500000000000)⟩, ⟨areaIndex (0,1,9),false,(244776522221/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(8535344599/20000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(188385835451/500000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(28329827761/125000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(76636180403/125000000000)⟩, ⟨areaIndex (1,3,4),true,(21883231/40000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(1116920549/10000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(52871/500000)⟩, ⟨areaIndex (0,1,3),true,(2148463569/12500000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (37309221503/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (68563694357/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (6256616673/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (309160085793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (40902816669/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (447129/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (87524472653/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (771569/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (879467/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109556880609/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (413390939469/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (244776522221/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (8535344599/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (188385835451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (28329827761/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (76636180403/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21883231/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1116920549/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (52871/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2148463569/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 2 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 3 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 5 9 1 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,1,2,4)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(0,1,9)]), ((-1),[(0,4,9)]), ((-93/91),[])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,1,4)]), ((-1),[(1,4,9)]), ((-93/91),[])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(0,2,9)]), ((-1),[(0,4,9)]), ((-93/91),[])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,2,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 4 0 7 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 1 2 3 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-53103/62500),[(0,2,4)]), ((53103/62500),[(0,2,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 4) (c := 7) (d := 2) (sg := false) (ps := [6, 8]) (i := 1) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (4,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 8 0 2 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 47, 29],⟨areaIndex (0,2,8),false,(320391/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 45, 18],⟨areaIndex (0,4,7),false,(86307/125000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 46, 17],⟨areaIndex (0,5,9),true,(74423/250000)⟩⟩, .regular ⟨.polynomial 3,[38, 37, 18],⟨areaIndex (1,5,9),true,(206319/500000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 33, 54, 41, 11],⟨areaIndex (0,4,8),true,(19279/200000)⟩⟩, .regular ⟨.polynomial 5,[55, 25, 53, 35, 3],⟨areaIndex (2,4,5),true,(146479/500000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 35, 43, 39, 13],⟨areaIndex (3,4,8),true,(22271/200000)⟩⟩, .regular ⟨.polynomial 7,[21, 57, 32, 55, 35, 2, 16],⟨areaIndex (2,5,8),true,(133929/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 58, 52, 2, 5, 38, 10],⟨areaIndex (0,5,7),true,(190953/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 38, 25, 42, 30, 39, 12],⟨areaIndex (3,7,8),true,(5631/50000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 24, 28, 6, 47, 25, 10],⟨areaIndex (1,7,8),true,(382/3125)⟩⟩, .regular ⟨.polynomial 11,[61, 27, 59, 38, 60, 29, 14],⟨areaIndex (0,7,8),true,(80167/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(80167/500000)⟩, ⟨areaIndex (1,7,8),true,(382/3125)⟩, ⟨areaIndex (3,7,8),true,(5631/50000)⟩,
   ⟨areaIndex (0,5,7),true,(190953/1000000)⟩, ⟨areaIndex (2,5,8),true,(133929/1000000)⟩, ⟨areaIndex (3,4,8),true,(22271/200000)⟩,
   ⟨areaIndex (2,4,5),true,(146479/500000)⟩, ⟨areaIndex (0,4,8),true,(19279/200000)⟩, ⟨areaIndex (1,5,9),true,(206319/500000)⟩,
   ⟨areaIndex (0,5,9),true,(74423/250000)⟩, ⟨areaIndex (0,4,7),false,(86307/125000)⟩, ⟨areaIndex (0,2,8),false,(320391/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 25, 41, 56, 7, 38, 11],⟨areaIndex (4,7,9),true,(128211/1000000)⟩⟩, .regular ⟨.polynomial 13,[67, 25, 63],⟨areaIndex (1,2,4),true,(45029/125000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 2, 32],⟨areaIndex (0,4,7),true,(349729/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 59, 2],⟨areaIndex (0,4,7),false,(131049/200000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 60, 31],⟨areaIndex (0,5,9),true,(376953/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 61, 30],⟨areaIndex (0,8,9),true,(173167/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 52, 31],⟨areaIndex (1,8,9),true,(3853/12500)⟩⟩, .regular ⟨.polynomial 19,[48, 11, 38],⟨areaIndex (2,4,5),true,(319929/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 46, 7],⟨areaIndex (2,4,9),true,(314211/1000000)⟩⟩, .regular ⟨.polynomial 21,[42, 11, 37],⟨areaIndex (3,5,7),true,(14931/50000)⟩⟩,
   .regular ⟨.polynomial 22,[31],⟨areaIndex (0,1,9),true,(72761/500000)⟩⟩, .regular ⟨.polynomial 23,[28],⟨areaIndex (0,1,4),true,(3193/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(3193/25000)⟩, ⟨areaIndex (0,1,9),true,(72761/500000)⟩, ⟨areaIndex (3,5,7),true,(14931/50000)⟩,
   ⟨areaIndex (2,4,9),true,(314211/1000000)⟩, ⟨areaIndex (2,4,5),true,(319929/1000000)⟩, ⟨areaIndex (1,8,9),true,(3853/12500)⟩,
   ⟨areaIndex (0,8,9),true,(173167/500000)⟩, ⟨areaIndex (0,5,9),true,(376953/1000000)⟩, ⟨areaIndex (0,4,7),false,(131049/200000)⟩,
   ⟨areaIndex (0,4,7),true,(349729/1000000)⟩, ⟨areaIndex (1,2,4),true,(45029/125000)⟩, ⟨areaIndex (4,7,9),true,(128211/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[33],⟨areaIndex (0,2,9),true,(72761/500000)⟩⟩, .regular ⟨.polynomial 25,[68],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 26,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 26,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(680071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[13, 47, 17, 24, 75, 16],⟨areaIndex (4,8,9),true,(58681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[39, 17, 74, 15, 84, 16, 72],⟨areaIndex (1,2,7),true,(24271/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[40, 18, 75, 16, 8, 67],⟨areaIndex (1,7,9),true,(94927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[41, 2, 14, 27, 86, 18, 74],⟨areaIndex (1,2,8),true,(198597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[40, 62, 70, 0, 87, 43],⟨areaIndex (0,2,8),false,(616263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[41, 63, 71, 1, 10, 84],⟨areaIndex (0,4,8),true,(24761/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[42, 64, 72, 2, 12, 10, 44],⟨areaIndex (0,8,9),false,(63009/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(63009/100000)⟩, ⟨areaIndex (0,4,8),true,(24761/250000)⟩, ⟨areaIndex (0,2,8),false,(616263/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(198597/1000000)⟩, ⟨areaIndex (1,7,9),true,(94927/1000000)⟩, ⟨areaIndex (1,2,7),true,(24271/200000)⟩,
   ⟨areaIndex (4,8,9),true,(58681/500000)⟩, ⟨areaIndex (2,3,4),false,(680071/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(72761/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[43, 65, 73, 3, 78, 41],⟨areaIndex (1,8,9),false,(667473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[44, 66, 74, 4, 43, 39],⟨areaIndex (2,8,9),false,(16487/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[45, 67, 75, 5, 74, 17],⟨areaIndex (4,8,9),true,(121523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[44, 0, 20, 76, 90, 87, 22],⟨areaIndex (0,5,8),true,(12253/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 53, 8, 29, 81, 33, 63],⟨areaIndex (3,4,7),true,(79439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 0, 71, 72, 73, 21],⟨areaIndex (2,5,7),true,(27731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 55, 68, 69, 91, 2, 25],⟨areaIndex (0,5,7),true,(2437/12500)⟩⟩, .regular ⟨.polynomial 2,[0, 87, 58],⟨areaIndex (0,5,9),true,(2381/6250)⟩⟩,
   .regular ⟨.polynomial 28,[8, 88, 57],⟨areaIndex (0,7,8),false,(44409/100000)⟩⟩, .regular ⟨.polynomial 29,[14, 84, 76],⟨areaIndex (1,2,3),true,(61471/200000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 83, 75],⟨areaIndex (1,2,4),true,(384597/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 73, 62],⟨areaIndex (2,5,9),true,(64931/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(64931/200000)⟩, ⟨areaIndex (1,2,4),true,(384597/1000000)⟩, ⟨areaIndex (1,2,3),true,(61471/200000)⟩,
   ⟨areaIndex (0,7,8),false,(44409/100000)⟩, ⟨areaIndex (0,5,9),true,(2381/6250)⟩, ⟨areaIndex (0,5,7),true,(2437/12500)⟩,
   ⟨areaIndex (2,5,7),true,(27731/200000)⟩, ⟨areaIndex (3,4,7),true,(79439/500000)⟩, ⟨areaIndex (0,5,8),true,(12253/100000)⟩,
   ⟨areaIndex (4,8,9),true,(121523/1000000)⟩, ⟨areaIndex (2,8,9),false,(16487/31250)⟩, ⟨areaIndex (1,8,9),false,(667473/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[62, 98, 73, 96, 0, 13, 57],⟨areaIndex (2,5,8),true,(34983/250000)⟩⟩, .regular ⟨.polynomial 8,[64, 99, 93, 29, 5, 79, 51],⟨areaIndex (0,5,7),true,(207339/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[63, 100, 32, 80, 94, 79, 52],⟨areaIndex (0,7,8),true,(168461/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 80, 67, 84, 72, 81, 54],⟨areaIndex (3,7,8),true,(115571/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 68, 92, 79, 26, 0, 25],⟨areaIndex (1,7,8),true,(129929/1000000)⟩⟩, .regular ⟨.polynomial 12,[103, 66, 82, 97, 18, 79, 19],⟨areaIndex (4,7,9),true,(8357/62500)⟩⟩,
   .regular ⟨.polynomial 14,[19, 3, 72],⟨areaIndex (0,4,7),true,(72101/200000)⟩⟩, .regular ⟨.polynomial 15,[64, 99, 1],⟨areaIndex (0,4,7),false,(40609/62500)⟩⟩,
   .regular ⟨.polynomial 16,[6, 100, 71],⟨areaIndex (0,5,9),true,(393339/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 101, 70],⟨areaIndex (0,8,9),true,(354461/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 26, 71],⟨areaIndex (1,8,9),true,(9933/31250)⟩⟩, .regular ⟨.polynomial 19,[88, 10, 78],⟨areaIndex (2,4,5),true,(81483/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(81483/250000)⟩, ⟨areaIndex (1,8,9),true,(9933/31250)⟩, ⟨areaIndex (0,8,9),true,(354461/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(393339/1000000)⟩, ⟨areaIndex (0,4,7),false,(40609/62500)⟩, ⟨areaIndex (0,4,7),true,(72101/200000)⟩,
   ⟨areaIndex (4,7,9),true,(8357/62500)⟩, ⟨areaIndex (1,7,8),true,(129929/1000000)⟩, ⟨areaIndex (3,7,8),true,(115571/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(168461/1000000)⟩, ⟨areaIndex (0,5,7),true,(207339/1000000)⟩, ⟨areaIndex (2,5,8),true,(34983/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[90, 86, 6],⟨areaIndex (2,4,9),true,(9991/31250)⟩⟩, .regular ⟨.polynomial 21,[82, 9, 77],⟨areaIndex (3,5,7),true,(301571/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (53103/62500)⟩ [112, 6] ⟨areaIndex (0,2,7),true,(163283/1000000)⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (1,2,5),true,(61471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[73, 10, 108, 9, 118, 17, 106],⟨areaIndex (1,2,7),true,(123941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[74, 11, 109, 10, 42, 101],⟨areaIndex (1,7,9),true,(599/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[75, 27, 8, 31, 120, 19, 108],⟨areaIndex (1,2,8),true,(210929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,4, false⟩,[31, 80, 111, 16, 117, 96, 69],⟨areaIndex (2,4,7),false,(32481/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[75, 97, 105, 1, 104, 7],⟨areaIndex (4,8,9),true,(61093/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[74, 0, 10, 106, 120, 117, 12],⟨areaIndex (0,5,8),true,(62117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[33, 83, 4, 17, 111, 63, 93],⟨areaIndex (3,4,7),true,(158903/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 110, 102],⟨areaIndex (1,2,3),true,(309941/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(309941/1000000)⟩, ⟨areaIndex (3,4,7),true,(158903/1000000)⟩, ⟨areaIndex (0,5,8),true,(62117/500000)⟩,
   ⟨areaIndex (4,8,9),true,(61093/500000)⟩, ⟨areaIndex (2,4,7),false,(32481/100000)⟩, ⟨areaIndex (1,2,8),true,(210929/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(599/6250)⟩, ⟨areaIndex (1,2,7),true,(123941/1000000)⟩, ⟨areaIndex (1,2,5),true,(61471/200000)⟩,
   ⟨areaIndex (0,2,7),true,(163283/1000000)⟩, ⟨areaIndex (3,5,7),true,(301571/1000000)⟩, ⟨areaIndex (2,4,9),true,(9991/31250)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 30,[5, 109, 101],⟨areaIndex (1,2,4),true,(396929/1000000)⟩⟩, .regular ⟨.polynomial 35,[92, 4, 87],⟨areaIndex (4,5,9),true,(154093/500000)⟩⟩,
   .regular ⟨.polynomial 36,[50, 0, 122, 110, 83],⟨areaIndex (1,4,5),true,(118549/1000000)⟩⟩, .regular ⟨.polynomial 8,[90, 125, 119, 15, 18, 105, 77],⟨areaIndex (0,5,7),true,(26259/125000)⟩⟩,
   .regular ⟨.polynomial 32,[89, 126, 18, 106, 120, 105, 78],⟨areaIndex (0,7,8),true,(169669/1000000)⟩⟩, .regular ⟨.polynomial 9,[15, 106, 93, 110, 98, 107, 80],⟨areaIndex (3,7,8),true,(23203/200000)⟩⟩,
   .regular ⟨.polynomial 37,[128, 94, 108, 8, 15, 97, 22],⟨areaIndex (2,5,8),true,(140487/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 95, 119, 106, 15, 1, 52],⟨areaIndex (1,7,8),true,(133957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 3, 98],⟨areaIndex (0,4,7),true,(361713/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 125, 96],⟨areaIndex (0,5,9),true,(49509/125000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 126, 95],⟨areaIndex (0,8,9),true,(355669/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 17, 96],⟨areaIndex (1,8,9),true,(322797/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(322797/1000000)⟩, ⟨areaIndex (0,8,9),true,(355669/1000000)⟩, ⟨areaIndex (0,5,9),true,(49509/125000)⟩,
   ⟨areaIndex (0,4,7),true,(361713/1000000)⟩, ⟨areaIndex (1,7,8),true,(133957/1000000)⟩, ⟨areaIndex (2,5,8),true,(140487/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23203/200000)⟩, ⟨areaIndex (0,7,8),true,(169669/1000000)⟩, ⟨areaIndex (0,5,7),true,(26259/125000)⟩,
   ⟨areaIndex (1,4,5),true,(118549/1000000)⟩, ⟨areaIndex (4,5,9),true,(154093/500000)⟩, ⟨areaIndex (1,2,4),true,(396929/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[113, 5, 103],⟨areaIndex (2,4,5),true,(326487/1000000)⟩⟩, .regular ⟨.polynomial 21,[106, 7, 101],⟨areaIndex (3,5,7),true,(60403/200000)⟩⟩,
   .regular ⟨.polynomial 25,[14],⟨areaIndex (1,2,5),true,(309941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[96, 33, 131, 6, 141, 14, 129],⟨areaIndex (1,2,7),true,(125249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[97, 19, 5, 53, 142, 15, 130],⟨areaIndex (1,2,8),true,(43267/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[94, 20, 5, 126, 140, 137, 7],⟨areaIndex (0,5,8),true,(62259/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 129, 121],⟨areaIndex (1,2,3),true,(311249/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 128, 120],⟨areaIndex (1,2,4),true,(80467/200000)⟩⟩,
   .regular ⟨.polynomial 8,[107, 142, 136, 7, 10, 122, 94],⟨areaIndex (0,5,7),true,(210561/1000000)⟩⟩, .regular ⟨.polynomial 32,[106, 143, 10, 123, 137, 122, 95],⟨areaIndex (0,7,8),true,(169849/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 123, 110, 127, 115, 124, 97],⟨areaIndex (3,7,8),true,(58041/500000)⟩⟩, .regular ⟨.polynomial 37,[145, 111, 125, 5, 32, 114, 39],⟨areaIndex (2,5,8),true,(8783/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(8783/62500)⟩, ⟨areaIndex (3,7,8),true,(58041/500000)⟩, ⟨areaIndex (0,7,8),true,(169849/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(210561/1000000)⟩, ⟨areaIndex (1,2,4),true,(80467/200000)⟩, ⟨areaIndex (1,2,3),true,(311249/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(62259/500000)⟩, ⟨areaIndex (1,2,8),true,(43267/200000)⟩, ⟨areaIndex (1,2,7),true,(125249/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(309941/1000000)⟩, ⟨areaIndex (3,5,7),true,(60403/200000)⟩, ⟨areaIndex (2,4,5),true,(326487/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[5, 112, 136, 123, 9, 1, 69],⟨areaIndex (1,7,8),true,(26889/200000)⟩⟩, .regular ⟨.polynomial 14,[62, 3, 115],⟨areaIndex (0,4,7),true,(361893/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 142, 113],⟨areaIndex (0,5,9),true,(396561/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 143, 112],⟨areaIndex (0,8,9),true,(355849/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 34, 113],⟨areaIndex (1,8,9),true,(64657/200000)⟩⟩, .regular ⟨.polynomial 19,[130, 5, 120],⟨areaIndex (2,4,5),true,(5102/15625)⟩⟩,
   .regular ⟨.polynomial 21,[123, 7, 118],⟨areaIndex (3,5,7),true,(151041/500000)⟩⟩, .regular ⟨.polynomial 25,[12],⟨areaIndex (1,2,5),true,(311249/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,4),false,(10523/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[114, 51, 149, 7, 159, 13, 147],⟨areaIndex (1,2,7),true,(125823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[115, 37, 6, 71, 160, 14, 148],⟨areaIndex (1,2,8),true,(6831/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[112, 38, 6, 144, 158, 155, 8],⟨areaIndex (0,5,8),true,(124569/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(124569/1000000)⟩, ⟨areaIndex (1,2,8),true,(6831/31250)⟩, ⟨areaIndex (1,2,7),true,(125823/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(10523/15625)⟩, ⟨areaIndex (1,2,5),true,(311249/1000000)⟩, ⟨areaIndex (3,5,7),true,(151041/500000)⟩,
   ⟨areaIndex (2,4,5),true,(5102/15625)⟩, ⟨areaIndex (1,8,9),true,(64657/200000)⟩, ⟨areaIndex (0,8,9),true,(355849/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(396561/1000000)⟩, ⟨areaIndex (0,4,7),true,(361893/1000000)⟩, ⟨areaIndex (1,7,8),true,(26889/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 37, 138, 139, 162, 161, 84],⟨areaIndex (0,1,7),true,(54343/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 148, 140],⟨areaIndex (1,2,3),true,(311823/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 147, 139],⟨areaIndex (1,2,4),true,(25287/62500)⟩⟩, .regular ⟨.polynomial 8,[126, 161, 155, 9, 12, 141, 113],⟨areaIndex (0,5,7),true,(210639/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[125, 162, 12, 142, 156, 141, 114],⟨areaIndex (0,7,8),true,(42469/250000)⟩⟩, .regular ⟨.polynomial 9,[10, 142, 129, 146, 134, 143, 116],⟨areaIndex (3,7,8),true,(29023/250000)⟩⟩,
   .regular ⟨.polynomial 37,[164, 130, 144, 6, 51, 133, 58],⟨areaIndex (2,5,8),true,(28107/200000)⟩⟩, .regular ⟨.polynomial 33,[5, 131, 155, 142, 11, 1, 88],⟨areaIndex (1,7,8),true,(5387/40000)⟩⟩,
   .regular ⟨.polynomial 14,[81, 3, 134],⟨areaIndex (0,4,7),true,(1131/3125)⟩⟩, .regular ⟨.polynomial 16,[5, 161, 132],⟨areaIndex (0,5,9),true,(396639/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 162, 131],⟨areaIndex (0,8,9),true,(88969/250000)⟩⟩, .regular ⟨.polynomial 18,[3, 53, 132],⟨areaIndex (1,8,9),true,(64703/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(64703/200000)⟩, ⟨areaIndex (0,8,9),true,(88969/250000)⟩, ⟨areaIndex (0,5,9),true,(396639/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(1131/3125)⟩, ⟨areaIndex (1,7,8),true,(5387/40000)⟩, ⟨areaIndex (2,5,8),true,(28107/200000)⟩,
   ⟨areaIndex (3,7,8),true,(29023/250000)⟩, ⟨areaIndex (0,7,8),true,(42469/250000)⟩, ⟨areaIndex (0,5,7),true,(210639/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(25287/62500)⟩, ⟨areaIndex (1,2,3),true,(311823/1000000)⟩, ⟨areaIndex (0,1,7),true,(54343/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[149, 5, 139],⟨areaIndex (2,4,5),true,(65307/200000)⟩⟩, .regular ⟨.polynomial 21,[142, 7, 137],⟨areaIndex (3,5,7),true,(75523/250000)⟩⟩,
   .regular ⟨.polynomial 25,[12],⟨areaIndex (1,2,5),true,(311823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[132, 69, 167, 6, 177, 12, 165],⟨areaIndex (1,2,7),true,(63031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[133, 55, 5, 89, 178, 13, 166],⟨areaIndex (1,2,8),true,(109759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[130, 56, 5, 162, 176, 173, 7],⟨areaIndex (0,5,8),true,(124577/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 165, 157],⟨areaIndex (1,2,3),true,(156031/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 164, 156],⟨areaIndex (1,2,4),true,(202759/500000)⟩⟩,
   .regular ⟨.polynomial 8,[143, 178, 172, 7, 10, 158, 130],⟨areaIndex (0,5,7),true,(52663/250000)⟩⟩, .regular ⟨.polynomial 32,[142, 179, 10, 159, 173, 158, 131],⟨areaIndex (0,7,8),true,(4247/25000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 159, 146, 163, 151, 160, 133],⟨areaIndex (3,7,8),true,(58047/500000)⟩⟩, .regular ⟨.polynomial 37,[181, 147, 161, 5, 68, 150, 75],⟨areaIndex (2,5,8),true,(17567/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(17567/125000)⟩, ⟨areaIndex (3,7,8),true,(58047/500000)⟩, ⟨areaIndex (0,7,8),true,(4247/25000)⟩,
   ⟨areaIndex (0,5,7),true,(52663/250000)⟩, ⟨areaIndex (1,2,4),true,(202759/500000)⟩, ⟨areaIndex (1,2,3),true,(156031/500000)⟩,
   ⟨areaIndex (0,5,8),true,(124577/1000000)⟩, ⟨areaIndex (1,2,8),true,(109759/500000)⟩, ⟨areaIndex (1,2,7),true,(63031/500000)⟩,
   ⟨areaIndex (1,2,5),true,(311823/1000000)⟩, ⟨areaIndex (3,5,7),true,(75523/250000)⟩, ⟨areaIndex (2,4,5),true,(65307/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[5, 148, 172, 159, 9, 1, 105],⟨areaIndex (1,7,8),true,(134773/1000000)⟩⟩, .regular ⟨.polynomial 14,[98, 3, 151],⟨areaIndex (0,4,7),true,(90481/250000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 143, 178],⟨areaIndex (4,7,9),false,(105383/250000)⟩⟩, .regular ⟨.polynomial 16,[6, 179, 150],⟨areaIndex (0,5,9),true,(99163/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 180, 149],⟨areaIndex (0,8,9),true,(8897/25000)⟩⟩, .regular ⟨.polynomial 18,[4, 71, 150],⟨areaIndex (1,8,9),true,(323613/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[167, 6, 157],⟨areaIndex (2,4,5),true,(40817/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[148, 70, 2, 104, 193, 11, 181],⟨areaIndex (1,2,8),true,(27487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[149, 71, 3, 105, 150, 79],⟨areaIndex (2,4,8),false,(45189/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[146, 72, 3, 178, 192, 189, 5],⟨areaIndex (0,5,8),true,(62289/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 179, 171],⟨areaIndex (1,2,4),true,(50737/125000)⟩⟩, .regular ⟨.polynomial 8,[158, 193, 187, 4, 7, 173, 145],⟨areaIndex (0,5,7),true,(105327/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(105327/500000)⟩, ⟨areaIndex (1,2,4),true,(50737/125000)⟩, ⟨areaIndex (0,5,8),true,(62289/500000)⟩,
   ⟨areaIndex (2,4,8),false,(45189/125000)⟩, ⟨areaIndex (1,2,8),true,(27487/125000)⟩, ⟨areaIndex (2,4,5),true,(40817/125000)⟩,
   ⟨areaIndex (1,8,9),true,(323613/1000000)⟩, ⟨areaIndex (0,8,9),true,(8897/25000)⟩, ⟨areaIndex (0,5,9),true,(99163/250000)⟩,
   ⟨areaIndex (4,7,9),false,(105383/250000)⟩, ⟨areaIndex (0,4,7),true,(90481/250000)⟩, ⟨areaIndex (1,7,8),true,(134773/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[194, 160, 174, 2, 81, 163, 88],⟨areaIndex (2,5,8),true,(140537/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 189, 160],⟨areaIndex (0,5,9),true,(198327/500000)⟩⟩,
   .regular ⟨.polynomial 19,[175, 1, 165],⟨areaIndex (2,4,5),true,(326537/1000000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (2,3,4),false,(673463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[157, 79, 11, 113, 202, 5, 190],⟨areaIndex (1,2,8),true,(220049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[1, 78, 179, 180, 181, 2],⟨areaIndex (2,5,7),true,(2202/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 79, 180, 181, 153, 122],⟨areaIndex (4,5,7),false,(244903/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 167, 169, 170, 199, 95],⟨areaIndex (0,4,8),false,(385351/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 189, 181],⟨areaIndex (1,2,4),true,(406049/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 179, 168],⟨areaIndex (2,5,9),true,(20433/62500)⟩⟩,
   .regular ⟨.polynomial 8,[169, 204, 198, 7, 8, 184, 156],⟨areaIndex (0,5,7),true,(42131/200000)⟩⟩, .regular ⟨.polynomial 16,[0, 199, 170],⟨areaIndex (0,5,9),true,(79331/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(79331/200000)⟩, ⟨areaIndex (0,5,7),true,(42131/200000)⟩, ⟨areaIndex (2,5,9),true,(20433/62500)⟩,
   ⟨areaIndex (1,2,4),true,(406049/1000000)⟩, ⟨areaIndex (0,4,8),false,(385351/1000000)⟩, ⟨areaIndex (4,5,7),false,(244903/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2202/15625)⟩, ⟨areaIndex (1,2,8),true,(220049/1000000)⟩, ⟨areaIndex (2,3,4),false,(673463/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(326537/1000000)⟩, ⟨areaIndex (0,5,9),true,(198327/500000)⟩, ⟨areaIndex (2,5,8),true,(140537/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[165, 102, 200, 22, 210, 3, 198],⟨areaIndex (1,2,7),true,(126217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[166, 88, 20, 122, 211, 4, 199],⟨areaIndex (1,2,8),true,(220111/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 197, 189],⟨areaIndex (1,2,3),true,(312217/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 196, 188],⟨areaIndex (1,2,4),true,(406111/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(312217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[170, 92, 24, 126, 215, 1, 203],⟨areaIndex (1,2,8),true,(220137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[169, 191, 199, 0, 1, 165],⟨areaIndex (2,5,8),false,(431631/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 200, 192],⟨areaIndex (1,2,4),true,(406137/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(406137/1000000)⟩, ⟨areaIndex (2,5,8),false,(431631/1000000)⟩, ⟨areaIndex (1,2,8),true,(220137/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(312217/1000000)⟩, ⟨areaIndex (1,2,4),true,(406111/1000000)⟩, ⟨areaIndex (1,2,3),true,(312217/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(220111/1000000)⟩, ⟨areaIndex (1,2,7),true,(126217/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(3193/25000)⟩, ⟨areaIndex (0,1,4),false,(8535344599/20000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(54343/500000)⟩, ⟨areaIndex (0,1,9),true,(72761/500000)⟩,
   ⟨areaIndex (0,1,9),false,(244776522221/500000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(72761/500000)⟩,
   ⟨areaIndex (0,4,7),true,(90481/250000)⟩, ⟨areaIndex (0,4,8),true,(24761/250000)⟩, ⟨areaIndex (0,4,8),false,(385351/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),false,(109556880609/125000000000)⟩, ⟨areaIndex (0,5,9),true,(79331/200000)⟩,
   ⟨areaIndex (0,5,9),false,(879467/1000000)⟩, ⟨areaIndex (0,7,8),false,(44409/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(8897/25000)⟩, ⟨areaIndex (0,8,9),false,(63009/100000)⟩, ⟨areaIndex (1,2,4),true,(406137/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(771569/1000000)⟩, ⟨areaIndex (1,4,5),true,(118549/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),false,(447129/500000)⟩, ⟨areaIndex (1,7,9),true,(599/6250)⟩,
   ⟨areaIndex (1,7,9),false,(40902816669/100000000000)⟩, ⟨areaIndex (2,4,5),true,(326537/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(32481/100000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(45189/125000)⟩,
   ⟨areaIndex (2,4,9),true,(9991/31250)⟩, ⟨areaIndex (2,4,9),false,(6256616673/10000000000)⟩, ⟨areaIndex (2,5,7),true,(2202/15625)⟩,
   ⟨areaIndex (2,5,8),true,(140537/1000000)⟩, ⟨areaIndex (2,5,8),false,(431631/1000000)⟩, ⟨areaIndex (2,5,9),true,(20433/62500)⟩,
   ⟨areaIndex (2,5,9),false,(68563694357/100000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,8,9),false,(16487/31250)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),false,(244903/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(8357/62500)⟩, ⟨areaIndex (4,7,9),false,(105383/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmpStage2
