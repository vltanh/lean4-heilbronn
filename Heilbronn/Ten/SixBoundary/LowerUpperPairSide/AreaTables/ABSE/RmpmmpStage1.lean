module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((48591/250000),(7689/10000)), ((113129/1000000),(201211/500000)), ((563579/1000000),(881577/1000000)), ((821563/1000000),(907/1000)), ((387703/1000000),(755191/1000000)), ((821563/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116829/500000),(1666/3125)), ((350887/1000000),(634119/1000000)), ((335393/500000),(433083/500000)), ((405119/1000000),(332633/500000)), ((724347/1000000),(1)), ((121023/1000000),(10323/50000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(266248951/500000000)⟩, ⟨areaIndex (3,4,5),false,(178437/1000000)⟩, ⟨areaIndex (2,5,8),false,(338758473507/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(388871469341/500000000000)⟩, ⟨areaIndex (2,3,5),false,(947587153/1000000000)⟩, ⟨areaIndex (2,3,4),false,(148985133/250000000)⟩,
   ⟨areaIndex (1,5,8),false,(414148938657/500000000000)⟩, ⟨areaIndex (1,4,5),false,(755191/1000000)⟩, ⟨areaIndex (1,3,5),false,(989479003/1000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(267213740303/500000000000)⟩, ⟨areaIndex (0,3,9),false,(785977/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(303794545657/500000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(6736660841/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(46861/250000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(110223564729/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(387703/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(821563/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(12454615613/50000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(821563/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(277616517/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(132400628391/1000000000000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(19272813351/50000000000)⟩,
   ⟨areaIndex (0,4,8),true,(92394198807/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(55636474203/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (266248951/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (178437/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (338758473507/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (388871469341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (947587153/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (148985133/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (414148938657/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (755191/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989479003/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (267213740303/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (785977/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (303794545657/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (6736660841/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (46861/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (110223564729/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (387703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (821563/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (12454615613/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (821563/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (277616517/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (132400628391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (19272813351/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (92394198807/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (55636474203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 9 1 3 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 2 0 3 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 0 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 0 3 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,2,3,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,3,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,3) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 3 0 7 8 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 1 3 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 7 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 1 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((-1),[(0,3,7),(3,4,7)]), ((1023/1000),[(0,3,7)]), ((-1023/1000),[(0,4,7)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 0) (c := 5) (d := 4) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .fan (0,2,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 7 2 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 0 1 3 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 8 9 0 1 2 3

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,3,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 3 0 2 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,1,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,3,8,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 41, 50, 48, 12],⟨areaIndex (0,3,7),true,(120461/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 41, 50, 0, 12],⟨areaIndex (0,2,7),true,(9637/100000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 42, 46, 43, 12],⟨areaIndex (0,4,7),true,(3101/31250)⟩⟩, .regular ⟨.polynomial 3,[59, 37, 57, 38, 9],⟨areaIndex (0,1,3),true,(287173/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 35, 39, 37, 11],⟨areaIndex (1,3,7),true,(135361/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 33, 57, 39, 14],⟨areaIndex (0,3,8),true,(65741/500000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 34, 40, 35, 6],⟨areaIndex (1,2,3),true,(286969/1000000)⟩⟩, .regular ⟨.polynomial 6,[42, 35, 41, 36, 16],⟨areaIndex (3,5,8),true,(55047/250000)⟩⟩,
   .regular ⟨.polynomial 7,[64, 29, 54, 43, 15],⟨areaIndex (0,3,5),true,(56313/500000)⟩⟩, .regular ⟨.polynomial 8,[47, 27, 44, 33, 13],⟨areaIndex (1,5,7),true,(106821/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 49, 29, 63, 44, 54, 21],⟨areaIndex (1,4,8),true,(157321/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 48, 27, 68, 50, 4, 22],⟨areaIndex (1,2,8),true,(128427/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(128427/1000000)⟩, ⟨areaIndex (1,4,8),true,(157321/1000000)⟩, ⟨areaIndex (1,5,7),true,(106821/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(56313/500000)⟩, ⟨areaIndex (3,5,8),true,(55047/250000)⟩, ⟨areaIndex (1,2,3),true,(286969/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(65741/500000)⟩, ⟨areaIndex (1,3,7),true,(135361/1000000)⟩, ⟨areaIndex (0,1,3),true,(287173/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(3101/31250)⟩, ⟨areaIndex (0,2,7),true,(9637/100000)⟩, ⟨areaIndex (0,3,7),true,(120461/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 46, 53, 47, 54, 7, 27],⟨areaIndex (5,7,8),true,(11843/100000)⟩⟩, .regular ⟨.polynomial 12,[54, 45, 52, 46, 53, 2, 27],⟨areaIndex (7,8,9),true,(94621/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 65, 55, 43, 8, 38, 16],⟨areaIndex (0,3,7),true,(71793/500000)⟩⟩, .regular ⟨.polynomial 14,[51, 39, 35, 53, 48, 44, 18],⟨areaIndex (1,3,7),true,(751/5000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 1, 0],⟨areaIndex (0,1,3),true,(193393/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 58, 40],⟨areaIndex (0,2,8),true,(28237/100000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 29, 58],⟨areaIndex (3,7,9),false,(549391/1000000)⟩⟩, .regular ⟨.polynomial 18,[60, 59, 5],⟨areaIndex (0,8,9),true,(280621/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 54, 48],⟨areaIndex (1,2,3),true,(314427/1000000)⟩⟩, .regular ⟨.polynomial 20,[45, 44, 8],⟨areaIndex (2,5,8),true,(30443/100000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (1,2,5),true,(314427/1000000)⟩⟩, .regular ⟨.polynomial 22,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(314427/1000000)⟩, ⟨areaIndex (2,5,8),true,(30443/100000)⟩,
   ⟨areaIndex (1,2,3),true,(314427/1000000)⟩, ⟨areaIndex (0,8,9),true,(280621/1000000)⟩, ⟨areaIndex (3,7,9),false,(549391/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(28237/100000)⟩, ⟨areaIndex (0,1,3),true,(193393/500000)⟩, ⟨areaIndex (1,3,7),true,(751/5000)⟩,
   ⟨areaIndex (0,3,7),true,(71793/500000)⟩, ⟨areaIndex (7,8,9),true,(94621/1000000)⟩, ⟨areaIndex (5,7,8),true,(11843/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[39, 58, 22, 80, 7, 13, 50],⟨areaIndex (2,7,8),true,(124361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[39, 54, 20, 8, 72, 52, 47],⟨areaIndex (4,5,8),true,(27301/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[39, 1, 68, 25, 18, 56, 19],⟨areaIndex (3,5,7),true,(238199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[40, 2, 69, 26, 74, 54, 1],⟨areaIndex (4,5,7),true,(9063/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[40, 45, 9, 23, 86, 8, 66],⟨areaIndex (1,2,8),true,(172057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[40, 16, 70, 71, 24, 77],⟨areaIndex (0,3,7),true,(4489/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[38, 2, 21, 64, 10, 61, 60],⟨areaIndex (2,3,7),true,(352617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[39, 3, 22, 65, 2, 57, 10],⟨areaIndex (2,7,8),true,(134217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[40, 4, 23, 66, 67, 52, 25],⟨areaIndex (3,7,8),true,(54331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 6, 58, 2, 91, 17, 90],⟨areaIndex (0,1,7),true,(123123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[11, 7, 59, 3, 12, 70],⟨areaIndex (1,5,7),true,(33363/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(33363/200000)⟩, ⟨areaIndex (0,1,7),true,(123123/1000000)⟩, ⟨areaIndex (3,7,8),true,(54331/500000)⟩,
   ⟨areaIndex (2,7,8),true,(134217/1000000)⟩, ⟨areaIndex (2,3,7),true,(352617/1000000)⟩, ⟨areaIndex (0,3,7),true,(4489/31250)⟩,
   ⟨areaIndex (1,2,8),true,(172057/1000000)⟩, ⟨areaIndex (4,5,7),true,(9063/62500)⟩, ⟨areaIndex (3,5,7),true,(238199/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27301/200000)⟩, ⟨areaIndex (2,7,8),true,(124361/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[12, 8, 60, 4, 41, 37],⟨areaIndex (3,4,7),false,(186261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[13, 29, 15, 65, 13],⟨areaIndex (2,5,8),false,(148453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[0, 25, 5, 62, 68, 59, 57],⟨areaIndex (3,4,7),true,(26019/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[20, 25, 55, 5, 8, 86],⟨areaIndex (0,3,8),true,(8079/50000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 6],⟨areaIndex (0,2,3),true,(22141/31250)⟩⟩, .regular ⟨.polynomial 25,[82, 7],⟨areaIndex (0,3,9),true,(22141/31250)⟩⟩,
   .regular ⟨.polynomial 26,[7, 11, 26],⟨areaIndex (0,1,3),true,(416971/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 12, 83],⟨areaIndex (3,7,9),false,(549329/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 4, 60],⟨areaIndex (0,8,9),false,(531397/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 79, 73],⟨areaIndex (1,2,3),true,(358057/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[79, 10, 17],⟨areaIndex (1,4,5),true,(404823/1000000)⟩⟩, .regular ⟨.polynomial 31,[71, 14, 34],⟨areaIndex (2,5,8),true,(345647/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(345647/1000000)⟩, ⟨areaIndex (1,4,5),true,(404823/1000000)⟩, ⟨areaIndex (1,2,3),true,(358057/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(531397/1000000)⟩, ⟨areaIndex (3,7,9),false,(549329/1000000)⟩, ⟨areaIndex (0,1,3),true,(416971/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(22141/31250)⟩, ⟨areaIndex (0,2,3),true,(22141/31250)⟩, ⟨areaIndex (0,3,8),true,(8079/50000)⟩,
   ⟨areaIndex (3,4,7),true,(26019/200000)⟩, ⟨areaIndex (2,5,8),false,(148453/250000)⟩, ⟨areaIndex (3,4,7),false,(186261/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[8, 88, 6, 89, 3],⟨areaIndex (0,3,7),true,(6091/40000)⟩⟩, .regular ⟨.polynomial 4,[85, 13, 84, 82, 56],⟨areaIndex (1,3,7),true,(2539/15625)⟩⟩,
   .regular ⟨.polynomial 33,[9, 74, 101, 18, 26],⟨areaIndex (0,2,7),true,(108803/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 78, 9, 5, 64],⟨areaIndex (1,3,9),true,(2627/8000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 68, 10, 18, 8],⟨areaIndex (0,3,8),true,(165929/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 74, 88, 83, 29],⟨areaIndex (1,3,4),true,(36179/125000)⟩⟩,
   .regular ⟨.polynomial 37,[110, 83, 45, 31, 62],⟨areaIndex (0,2,5),true,(56503/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 76, 101, 84, 30],⟨areaIndex (0,3,5),true,(120547/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[97, 4, 36, 6, 96, 90, 71],⟨areaIndex (7,8,9),true,(51419/500000)⟩⟩, .regular ⟨.polynomial 13,[23, 2, 98, 86, 4, 81, 19],⟨areaIndex (0,3,7),true,(35067/200000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 82, 19, 35, 91, 87, 33],⟨areaIndex (1,3,7),true,(100019/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 11, 25, 36, 93, 83, 35],⟨areaIndex (1,7,8),true,(123437/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123437/1000000)⟩, ⟨areaIndex (1,3,7),true,(100019/500000)⟩, ⟨areaIndex (0,3,7),true,(35067/200000)⟩,
   ⟨areaIndex (7,8,9),true,(51419/500000)⟩, ⟨areaIndex (0,3,5),true,(120547/1000000)⟩, ⟨areaIndex (0,2,5),true,(56503/500000)⟩,
   ⟨areaIndex (1,3,4),true,(36179/125000)⟩, ⟨areaIndex (0,3,8),true,(165929/1000000)⟩, ⟨areaIndex (1,3,9),true,(2627/8000)⟩,
   ⟨areaIndex (0,2,7),true,(108803/1000000)⟩, ⟨areaIndex (1,3,7),true,(2539/15625)⟩, ⟨areaIndex (0,3,7),true,(6091/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[14, 31, 89, 93, 37, 21, 68],⟨areaIndex (2,4,7),true,(171031/1000000)⟩⟩, .regular ⟨.polynomial 42,[96, 102, 5, 1, 117, 27, 76],⟨areaIndex (5,7,8),true,(3843/31250)⟩⟩,
   .regular ⟨.polynomial 15,[27, 4, 3],⟨areaIndex (0,1,3),true,(7789/15625)⟩⟩, .regular ⟨.polynomial 16,[12, 104, 30],⟨areaIndex (0,2,8),true,(16801/50000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 75, 104],⟨areaIndex (3,7,9),false,(258821/500000)⟩⟩, .regular ⟨.polynomial 18,[106, 105, 8],⟨areaIndex (0,8,9),true,(144419/500000)⟩⟩,
   .regular ⟨.polynomial 20,[90, 33, 4],⟨areaIndex (2,5,8),true,(350193/1000000)⟩⟩, .regular ⟨.polynomial 43,[33, 83, 10],⟨areaIndex (3,7,9),true,(609/2000)⟩⟩,
   .support 44 ⟨areaIndex (0,3,7), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [10, 31] ⟨areaIndex (0,4,7),true,(111487/1000000)⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (1,2,5),true,(358057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[85, 11, 12, 35, 116, 23, 91],⟨areaIndex (4,5,7),true,(159313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[85, 104, 2, 36, 7, 41, 96],⟨areaIndex (2,7,8),true,(8727/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(8727/62500)⟩, ⟨areaIndex (4,5,7),true,(159313/1000000)⟩, ⟨areaIndex (1,2,5),true,(358057/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(111487/1000000)⟩, ⟨areaIndex (3,7,9),true,(609/2000)⟩, ⟨areaIndex (2,5,8),true,(350193/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(144419/500000)⟩, ⟨areaIndex (3,7,9),false,(258821/500000)⟩, ⟨areaIndex (0,2,8),true,(16801/50000)⟩,
   ⟨areaIndex (0,1,3),true,(7789/15625)⟩, ⟨areaIndex (5,7,8),true,(3843/31250)⟩, ⟨areaIndex (2,4,7),true,(171031/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[84, 0, 113, 21, 16, 101, 64],⟨areaIndex (3,5,7),true,(24569/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[84, 5, 113, 15, 86, 100],⟨areaIndex (2,3,7),false,(565831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[85, 90, 8, 21, 131, 28, 111],⟨areaIndex (1,2,8),true,(38081/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[82, 4, 39, 108, 29, 105, 104],⟨areaIndex (2,3,7),true,(362493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[83, 5, 40, 109, 1, 101, 9],⟨areaIndex (2,7,8),true,(145221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[53, 4, 101, 1, 134, 14, 133],⟨areaIndex (0,1,7),true,(134577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[54, 5, 102, 2, 37, 23],⟨areaIndex (0,2,7),true,(29453/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[55, 6, 103, 3, 9, 114],⟨areaIndex (1,5,7),true,(18123/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[6, 46, 3, 108, 25, 24, 123],⟨areaIndex (0,5,8),true,(103911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[43, 19, 4, 105, 111, 102, 100],⟨areaIndex (3,4,7),true,(131519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[17, 25, 98, 48, 24, 40],⟨areaIndex (0,3,8),true,(180229/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 25, 24],⟨areaIndex (0,1,3),true,(10199/20000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(10199/20000)⟩, ⟨areaIndex (0,3,8),true,(180229/1000000)⟩, ⟨areaIndex (3,4,7),true,(131519/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(103911/1000000)⟩, ⟨areaIndex (1,5,7),true,(18123/100000)⟩, ⟨areaIndex (0,2,7),true,(29453/250000)⟩,
   ⟨areaIndex (0,1,7),true,(134577/1000000)⟩, ⟨areaIndex (2,7,8),true,(145221/1000000)⟩, ⟨areaIndex (2,3,7),true,(362493/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(38081/200000)⟩, ⟨areaIndex (2,3,7),false,(565831/1000000)⟩, ⟨areaIndex (3,5,7),true,(24569/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 45,[5, 125, 7],⟨areaIndex (0,2,8),true,(356033/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 119, 113],⟨areaIndex (1,2,3),true,(75281/200000)⟩⟩,
   .regular ⟨.polynomial 30,[119, 6, 15],⟨areaIndex (1,4,5),true,(433543/1000000)⟩⟩, .regular ⟨.polynomial 46,[26, 111, 16],⟨areaIndex (2,4,5),true,(26459/62500)⟩⟩,
   .regular ⟨.polynomial 34,[4, 115, 46, 2, 101],⟨areaIndex (1,3,9),true,(352679/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 110, 124, 119, 65],⟨areaIndex (1,3,4),true,(291313/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[146, 119, 34, 20, 98],⟨areaIndex (0,2,5),true,(120839/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 112, 137, 120, 66],⟨areaIndex (0,3,5),true,(60779/500000)⟩⟩,
   .regular ⟨.polynomial 47,[122, 135, 113, 13, 4, 34, 68],⟨areaIndex (0,4,7),true,(4901/40000)⟩⟩, .regular ⟨.polynomial 11,[136, 127, 134, 128, 12, 34, 108],⟨areaIndex (5,7,8),true,(128373/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[135, 5, 28, 35, 134, 128, 109],⟨areaIndex (7,8,9),true,(120351/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 119, 36, 4, 37, 25, 71],⟨areaIndex (0,1,7),true,(37039/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(37039/250000)⟩, ⟨areaIndex (7,8,9),true,(120351/1000000)⟩, ⟨areaIndex (5,7,8),true,(128373/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4901/40000)⟩, ⟨areaIndex (0,3,5),true,(60779/500000)⟩, ⟨areaIndex (0,2,5),true,(120839/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(291313/1000000)⟩, ⟨areaIndex (1,3,9),true,(352679/1000000)⟩, ⟨areaIndex (2,4,5),true,(26459/62500)⟩,
   ⟨areaIndex (1,4,5),true,(433543/1000000)⟩, ⟨areaIndex (1,2,3),true,(75281/200000)⟩, ⟨areaIndex (0,2,8),true,(356033/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[62, 5, 137, 125, 13, 120, 58],⟨areaIndex (0,3,7),true,(2797/15625)⟩⟩, .regular ⟨.polynomial 14,[7, 121, 15, 27, 130, 126, 72],⟨areaIndex (1,3,7),true,(10443/50000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 27, 127, 131, 28, 16, 106],⟨areaIndex (2,4,7),true,(185413/1000000)⟩⟩, .regular ⟨.polynomial 49,[156, 115, 13, 33, 15, 121, 112],⟨areaIndex (1,8,9),true,(46257/250000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 3, 2],⟨areaIndex (0,1,3),true,(67003/125000)⟩⟩, .regular ⟨.polynomial 17,[4, 112, 141],⟨areaIndex (3,7,9),false,(513969/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[143, 142, 7],⟨areaIndex (0,8,9),true,(306351/1000000)⟩⟩, .regular ⟨.polynomial 50,[137, 3, 119],⟨areaIndex (1,3,9),true,(92757/250000)⟩⟩,
   .regular ⟨.polynomial 20,[128, 27, 10],⟨areaIndex (2,5,8),true,(183297/500000)⟩⟩, .regular ⟨.polynomial 43,[71, 121, 10],⟨areaIndex (3,7,9),true,(322013/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (1,2,5),true,(75281/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[122, 9, 10, 11, 153, 20, 128],⟨areaIndex (4,5,7),true,(166937/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(166937/1000000)⟩, ⟨areaIndex (1,2,5),true,(75281/200000)⟩, ⟨areaIndex (3,7,9),true,(322013/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(183297/500000)⟩, ⟨areaIndex (1,3,9),true,(92757/250000)⟩, ⟨areaIndex (0,8,9),true,(306351/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(513969/1000000)⟩, ⟨areaIndex (0,1,3),true,(67003/125000)⟩, ⟨areaIndex (1,8,9),true,(46257/250000)⟩,
   ⟨areaIndex (2,4,7),true,(185413/1000000)⟩, ⟨areaIndex (1,3,7),true,(10443/50000)⟩, ⟨areaIndex (0,3,7),true,(2797/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[122, 141, 15, 12, 23, 33, 133],⟨areaIndex (2,7,8),true,(147027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[121, 0, 150, 30, 17, 138, 101],⟨areaIndex (3,5,7),true,(247827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[121, 4, 150, 13, 123, 137],⟨areaIndex (2,3,7),false,(280617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[122, 127, 8, 28, 168, 25, 148],⟨areaIndex (1,2,8),true,(203463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[119, 4, 32, 145, 26, 142, 141],⟨areaIndex (2,3,7),true,(183673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[120, 5, 33, 146, 1, 138, 8],⟨areaIndex (2,7,8),true,(15111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[90, 4, 138, 1, 73, 23],⟨areaIndex (0,2,7),true,(121589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[91, 5, 139, 2, 8, 150],⟨areaIndex (1,5,7),true,(187087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[5, 82, 2, 144, 25, 24, 159],⟨areaIndex (0,5,8),true,(106079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[79, 23, 3, 141, 147, 138, 136],⟨areaIndex (3,4,7),true,(13321/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 23, 134, 84, 21, 76],⟨areaIndex (0,3,8),true,(91091/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 160, 5],⟨areaIndex (0,2,8),true,(365699/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(365699/1000000)⟩, ⟨areaIndex (0,3,8),true,(91091/500000)⟩, ⟨areaIndex (3,4,7),true,(13321/100000)⟩,
   ⟨areaIndex (0,5,8),true,(106079/1000000)⟩, ⟨areaIndex (1,5,7),true,(187087/1000000)⟩, ⟨areaIndex (0,2,7),true,(121589/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(15111/100000)⟩, ⟨areaIndex (2,3,7),true,(183673/500000)⟩, ⟨areaIndex (1,2,8),true,(203463/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(280617/500000)⟩, ⟨areaIndex (3,5,7),true,(247827/1000000)⟩, ⟨areaIndex (2,7,8),true,(147027/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[8, 154, 148],⟨areaIndex (1,2,3),true,(389463/1000000)⟩⟩, .regular ⟨.polynomial 30,[154, 5, 13],⟨areaIndex (1,4,5),true,(27939/62500)⟩⟩,
   .regular ⟨.polynomial 46,[23, 146, 14],⟨areaIndex (2,4,5),true,(8907/20000)⟩⟩, .regular ⟨.polynomial 51,[4, 150, 81, 151, 136],⟨areaIndex (3,8,9),true,(18601/200000)⟩⟩,
   .regular ⟨.polynomial 35,[27, 0, 82, 90, 22],⟨areaIndex (0,3,8),true,(22773/125000)⟩⟩, .regular ⟨.polynomial 36,[4, 146, 160, 155, 101],⟨areaIndex (1,3,4),true,(73163/250000)⟩⟩,
   .regular ⟨.polynomial 37,[182, 155, 34, 19, 134],⟨areaIndex (0,2,5),true,(123459/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 148, 173, 156, 102],⟨areaIndex (0,3,5),true,(15237/125000)⟩⟩,
   .regular ⟨.polynomial 47,[158, 171, 149, 13, 5, 31, 104],⟨areaIndex (0,4,7),true,(12897/100000)⟩⟩, .regular ⟨.polynomial 11,[172, 163, 170, 164, 12, 31, 144],⟨areaIndex (5,7,8),true,(65017/500000)⟩⟩,
   .regular ⟨.polynomial 39,[171, 26, 27, 32, 170, 164, 145],⟨areaIndex (7,8,9),true,(32487/250000)⟩⟩, .regular ⟨.polynomial 48,[30, 155, 33, 4, 34, 24, 107],⟨areaIndex (0,1,7),true,(157679/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(157679/1000000)⟩, ⟨areaIndex (7,8,9),true,(32487/250000)⟩, ⟨areaIndex (5,7,8),true,(65017/500000)⟩,
   ⟨areaIndex (0,4,7),true,(12897/100000)⟩, ⟨areaIndex (0,3,5),true,(15237/125000)⟩, ⟨areaIndex (0,2,5),true,(123459/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(73163/250000)⟩, ⟨areaIndex (0,3,8),true,(22773/125000)⟩, ⟨areaIndex (3,8,9),true,(18601/200000)⟩,
   ⟨areaIndex (2,4,5),true,(8907/20000)⟩, ⟨areaIndex (1,4,5),true,(27939/62500)⟩, ⟨areaIndex (1,2,3),true,(389463/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[98, 5, 173, 161, 7, 156, 94],⟨areaIndex (0,3,7),true,(179793/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 157, 15, 26, 166, 162, 108],⟨areaIndex (1,3,7),true,(213263/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[191, 10, 13, 31, 33, 156, 147],⟨areaIndex (1,8,9),true,(199643/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 2, 1],⟨areaIndex (0,1,3),true,(110147/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 147, 176],⟨areaIndex (3,7,9),false,(16037/31250)⟩⟩, .regular ⟨.polynomial 18,[178, 177, 6],⟨areaIndex (0,8,9),true,(78987/250000)⟩⟩,
   .regular ⟨.polynomial 50,[172, 3, 14],⟨areaIndex (1,3,9),true,(24103/62500)⟩⟩, .regular ⟨.polynomial 20,[163, 25, 9],⟨areaIndex (2,5,8),true,(5846/15625)⟩⟩,
   .regular ⟨.polynomial 43,[106, 16, 9],⟨areaIndex (3,7,9),true,(66323/200000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (1,2,5),true,(389463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[157, 8, 9, 10, 188, 20, 163],⟨areaIndex (4,5,7),true,(170201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[157, 176, 14, 11, 23, 31, 168],⟨areaIndex (2,7,8),true,(151793/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(151793/1000000)⟩, ⟨areaIndex (4,5,7),true,(170201/1000000)⟩, ⟨areaIndex (1,2,5),true,(389463/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(66323/200000)⟩, ⟨areaIndex (2,5,8),true,(5846/15625)⟩, ⟨areaIndex (1,3,9),true,(24103/62500)⟩,
   ⟨areaIndex (0,8,9),true,(78987/250000)⟩, ⟨areaIndex (3,7,9),false,(16037/31250)⟩, ⟨areaIndex (0,1,3),true,(110147/200000)⟩,
   ⟨areaIndex (1,8,9),true,(199643/1000000)⟩, ⟨areaIndex (1,3,7),true,(213263/1000000)⟩, ⟨areaIndex (0,3,7),true,(179793/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[156, 0, 185, 29, 16, 173, 136],⟨areaIndex (3,5,7),true,(248659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[156, 4, 185, 12, 158, 172],⟨areaIndex (2,3,7),false,(140063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[157, 22, 8, 21, 203, 25, 183],⟨areaIndex (1,2,8),true,(53043/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[154, 4, 31, 180, 26, 177, 176],⟨areaIndex (2,3,7),true,(37071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[155, 5, 32, 181, 1, 173, 8],⟨areaIndex (2,7,8),true,(1931/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[125, 4, 173, 1, 108, 22],⟨areaIndex (0,2,7),true,(30777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[126, 5, 174, 2, 8, 185],⟨areaIndex (1,5,7),true,(191013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[5, 117, 2, 179, 24, 23, 194],⟨areaIndex (0,5,8),true,(171/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[114, 22, 3, 176, 182, 173, 171],⟨areaIndex (3,4,7),true,(13373/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 22, 29, 119, 20, 111],⟨areaIndex (0,3,8),true,(36521/200000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 195, 5],⟨areaIndex (0,2,8),true,(92647/250000)⟩⟩, .regular ⟨.polynomial 29,[8, 189, 183],⟨areaIndex (1,2,3),true,(99543/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(99543/250000)⟩, ⟨areaIndex (0,2,8),true,(92647/250000)⟩, ⟨areaIndex (0,3,8),true,(36521/200000)⟩,
   ⟨areaIndex (3,4,7),true,(13373/100000)⟩, ⟨areaIndex (0,5,8),true,(171/1600)⟩, ⟨areaIndex (1,5,7),true,(191013/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(30777/250000)⟩, ⟨areaIndex (2,7,8),true,(1931/12500)⟩, ⟨areaIndex (2,3,7),true,(37071/100000)⟩,
   ⟨areaIndex (1,2,8),true,(53043/250000)⟩, ⟨areaIndex (2,3,7),false,(140063/250000)⟩, ⟨areaIndex (3,5,7),true,(248659/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[189, 5, 13],⟨areaIndex (1,4,5),true,(227107/500000)⟩⟩, .regular ⟨.polynomial 51,[3, 184, 115, 185, 170],⟨areaIndex (3,8,9),true,(93049/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 0, 116, 124, 21],⟨areaIndex (0,3,8),true,(9131/50000)⟩⟩, .regular ⟨.polynomial 36,[3, 180, 194, 189, 135],⟨areaIndex (1,3,4),true,(58709/200000)⟩⟩,
   .regular ⟨.polynomial 37,[216, 189, 32, 18, 168],⟨areaIndex (0,2,5),true,(31299/250000)⟩⟩, .regular ⟨.polynomial 38,[0, 182, 207, 190, 136],⟨areaIndex (0,3,5),true,(3053/25000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 196, 203, 6, 7, 28, 177],⟨areaIndex (2,7,8),true,(77329/500000)⟩⟩, .regular ⟨.polynomial 11,[206, 197, 204, 198, 11, 29, 178],⟨areaIndex (5,7,8),true,(65403/500000)⟩⟩,
   .regular ⟨.polynomial 39,[205, 25, 26, 30, 204, 198, 179],⟨areaIndex (7,8,9),true,(27143/200000)⟩⟩, .regular ⟨.polynomial 48,[29, 189, 31, 4, 32, 23, 141],⟨areaIndex (0,1,7),true,(163109/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[132, 5, 207, 195, 7, 190, 128],⟨areaIndex (0,3,7),true,(9009/50000)⟩⟩, .regular ⟨.polynomial 14,[7, 191, 14, 25, 200, 196, 142],⟨areaIndex (1,3,7),true,(27009/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(27009/125000)⟩, ⟨areaIndex (0,3,7),true,(9009/50000)⟩, ⟨areaIndex (0,1,7),true,(163109/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(27143/200000)⟩, ⟨areaIndex (5,7,8),true,(65403/500000)⟩, ⟨areaIndex (2,7,8),true,(77329/500000)⟩,
   ⟨areaIndex (0,3,5),true,(3053/25000)⟩, ⟨areaIndex (0,2,5),true,(31299/250000)⟩, ⟨areaIndex (1,3,4),true,(58709/200000)⟩,
   ⟨areaIndex (0,3,8),true,(9131/50000)⟩, ⟨areaIndex (3,8,9),true,(93049/1000000)⟩, ⟨areaIndex (1,4,5),true,(227107/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[225, 10, 12, 30, 32, 190, 181],⟨areaIndex (1,8,9),true,(20847/100000)⟩⟩, .regular ⟨.polynomial 15,[3, 2, 1],⟨areaIndex (0,1,3),true,(559361/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 211, 7],⟨areaIndex (0,2,8),true,(185383/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 182, 211],⟨areaIndex (3,7,9),false,(512797/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[213, 212, 7],⟨areaIndex (0,8,9),true,(64343/200000)⟩⟩, .regular ⟨.polynomial 20,[197, 10, 9],⟨areaIndex (2,5,8),true,(11827/31250)⟩⟩,
   .regular ⟨.polynomial 43,[140, 16, 9],⟨areaIndex (3,7,9),true,(168713/500000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(99543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[191, 8, 9, 10, 222, 19, 197],⟨areaIndex (4,5,7),true,(171939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[190, 205, 18, 6, 135, 204],⟨areaIndex (3,8,9),true,(1861/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[190, 15, 219, 28, 16, 207, 170],⟨areaIndex (3,5,7),true,(249049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[190, 4, 219, 12, 192, 206],⟨areaIndex (2,3,7),false,(559767/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(559767/1000000)⟩, ⟨areaIndex (3,5,7),true,(249049/1000000)⟩, ⟨areaIndex (3,8,9),true,(1861/20000)⟩,
   ⟨areaIndex (4,5,7),true,(171939/1000000)⟩, ⟨areaIndex (1,2,5),true,(99543/250000)⟩, ⟨areaIndex (3,7,9),true,(168713/500000)⟩,
   ⟨areaIndex (2,5,8),true,(11827/31250)⟩, ⟨areaIndex (0,8,9),true,(64343/200000)⟩, ⟨areaIndex (3,7,9),false,(512797/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(185383/500000)⟩, ⟨areaIndex (0,1,3),true,(559361/1000000)⟩, ⟨areaIndex (1,8,9),true,(20847/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[191, 2, 7, 21, 237, 24, 217],⟨areaIndex (1,2,8),true,(27239/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[188, 4, 30, 214, 25, 211, 210],⟨areaIndex (2,3,7),true,(372947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[189, 5, 31, 215, 1, 207, 8],⟨areaIndex (2,7,8),true,(156593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[159, 4, 207, 1, 142, 22],⟨areaIndex (0,2,7),true,(62063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[160, 5, 208, 2, 8, 219],⟨areaIndex (1,5,7),true,(193571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[5, 151, 2, 213, 24, 23, 228],⟨areaIndex (0,5,8),true,(26849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[148, 22, 3, 210, 216, 207, 205],⟨areaIndex (3,4,7),true,(33493/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 22, 9, 153, 20, 145],⟨areaIndex (0,3,8),true,(45707/250000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 229, 5],⟨areaIndex (0,2,8),true,(373719/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 223, 217],⟨areaIndex (1,2,3),true,(50489/125000)⟩⟩,
   .regular ⟨.polynomial 53,[224, 21, 12],⟨areaIndex (1,3,9),true,(9863/25000)⟩⟩, .regular ⟨.polynomial 30,[224, 6, 14],⟨areaIndex (1,4,5),true,(45851/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(45851/100000)⟩, ⟨areaIndex (1,3,9),true,(9863/25000)⟩, ⟨areaIndex (1,2,3),true,(50489/125000)⟩,
   ⟨areaIndex (0,2,8),true,(373719/1000000)⟩, ⟨areaIndex (0,3,8),true,(45707/250000)⟩, ⟨areaIndex (3,4,7),true,(33493/250000)⟩,
   ⟨areaIndex (0,5,8),true,(26849/250000)⟩, ⟨areaIndex (1,5,7),true,(193571/1000000)⟩, ⟨areaIndex (0,2,7),true,(62063/500000)⟩,
   ⟨areaIndex (2,7,8),true,(156593/1000000)⟩, ⟨areaIndex (2,3,7),true,(372947/1000000)⟩, ⟨areaIndex (1,2,8),true,(27239/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 51,[4, 219, 150, 220, 205],⟨areaIndex (3,8,9),true,(5817/62500)⟩⟩, .regular ⟨.polynomial 35,[26, 0, 151, 159, 21],⟨areaIndex (0,3,8),true,(45709/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 215, 229, 224, 170],⟨areaIndex (1,3,4),true,(147067/500000)⟩⟩, .regular ⟨.polynomial 37,[251, 224, 33, 19, 203],⟨areaIndex (0,2,5),true,(126359/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 217, 242, 225, 171],⟨areaIndex (0,3,5),true,(12227/100000)⟩⟩, .regular ⟨.polynomial 52,[13, 231, 238, 7, 8, 29, 212],⟨areaIndex (2,7,8),true,(157503/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[241, 232, 239, 233, 12, 30, 213],⟨areaIndex (5,7,8),true,(131307/1000000)⟩⟩, .regular ⟨.polynomial 39,[240, 8, 26, 31, 239, 233, 214],⟨areaIndex (7,8,9),true,(17413/125000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 224, 32, 4, 33, 24, 176],⟨areaIndex (0,1,7),true,(33311/200000)⟩⟩, .regular ⟨.polynomial 13,[167, 5, 242, 230, 7, 225, 163],⟨areaIndex (0,3,7),true,(90213/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 226, 15, 26, 235, 231, 177],⟨areaIndex (1,3,7),true,(27237/125000)⟩⟩, .regular ⟨.polynomial 49,[260, 10, 13, 30, 33, 225, 216],⟨areaIndex (1,8,9),true,(8561/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(8561/40000)⟩, ⟨areaIndex (1,3,7),true,(27237/125000)⟩, ⟨areaIndex (0,3,7),true,(90213/500000)⟩,
   ⟨areaIndex (0,1,7),true,(33311/200000)⟩, ⟨areaIndex (7,8,9),true,(17413/125000)⟩, ⟨areaIndex (5,7,8),true,(131307/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(157503/1000000)⟩, ⟨areaIndex (0,3,5),true,(12227/100000)⟩, ⟨areaIndex (0,2,5),true,(126359/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(147067/500000)⟩, ⟨areaIndex (0,3,8),true,(45709/250000)⟩, ⟨areaIndex (3,8,9),true,(5817/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[3, 2, 1],⟨areaIndex (0,1,3),true,(564877/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 246, 7],⟨areaIndex (0,2,8),true,(374629/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 217, 246],⟨areaIndex (3,7,9),false,(512551/1000000)⟩⟩, .regular ⟨.polynomial 18,[248, 247, 7],⟨areaIndex (0,8,9),true,(40663/125000)⟩⟩,
   .regular ⟨.polynomial 20,[232, 10, 9],⟨areaIndex (2,5,8),true,(38181/100000)⟩⟩, .regular ⟨.polynomial 43,[175, 16, 9],⟨areaIndex (3,7,9),true,(170519/500000)⟩⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (1,2,5),true,(50489/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[226, 8, 9, 10, 257, 19, 232],⟨areaIndex (4,5,7),true,(172987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[225, 240, 18, 6, 170, 239],⟨areaIndex (3,8,9),true,(93073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[225, 15, 254, 29, 16, 242, 205],⟨areaIndex (3,5,7),true,(24931/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[225, 4, 254, 12, 227, 241],⟨areaIndex (2,3,7),false,(559459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[226, 2, 7, 21, 272, 25, 252],⟨areaIndex (1,2,8),true,(221681/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(221681/1000000)⟩, ⟨areaIndex (2,3,7),false,(559459/1000000)⟩, ⟨areaIndex (3,5,7),true,(24931/100000)⟩,
   ⟨areaIndex (3,8,9),true,(93073/1000000)⟩, ⟨areaIndex (4,5,7),true,(172987/1000000)⟩, ⟨areaIndex (1,2,5),true,(50489/125000)⟩,
   ⟨areaIndex (3,7,9),true,(170519/500000)⟩, ⟨areaIndex (2,5,8),true,(38181/100000)⟩, ⟨areaIndex (0,8,9),true,(40663/125000)⟩,
   ⟨areaIndex (3,7,9),false,(512551/1000000)⟩, ⟨areaIndex (0,2,8),true,(374629/1000000)⟩, ⟨areaIndex (0,1,3),true,(564877/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[223, 4, 31, 249, 26, 246, 245],⟨areaIndex (2,3,7),true,(93607/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[224, 5, 32, 250, 1, 242, 8],⟨areaIndex (2,7,8),true,(79021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[194, 4, 242, 1, 177, 22],⟨areaIndex (0,2,7),true,(124811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[195, 5, 243, 2, 8, 254],⟨areaIndex (1,5,7),true,(3051/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[5, 186, 2, 248, 24, 23, 263],⟨areaIndex (0,5,8),true,(107747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[183, 22, 3, 245, 251, 242, 240],⟨areaIndex (3,4,7),true,(134129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 22, 9, 188, 20, 180],⟨areaIndex (0,3,8),true,(182969/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 264, 5],⟨areaIndex (0,2,8),true,(375853/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 258, 252],⟨areaIndex (1,2,3),true,(407681/1000000)⟩⟩, .regular ⟨.polynomial 53,[259, 21, 12],⟨areaIndex (1,3,9),true,(200049/500000)⟩⟩,
   .regular ⟨.polynomial 30,[259, 6, 14],⟨areaIndex (1,4,5),true,(461251/1000000)⟩⟩, .regular ⟨.polynomial 51,[4, 254, 185, 255, 240],⟨areaIndex (3,8,9),true,(93087/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(93087/1000000)⟩, ⟨areaIndex (1,4,5),true,(461251/1000000)⟩, ⟨areaIndex (1,3,9),true,(200049/500000)⟩,
   ⟨areaIndex (1,2,3),true,(407681/1000000)⟩, ⟨areaIndex (0,2,8),true,(375853/1000000)⟩, ⟨areaIndex (0,3,8),true,(182969/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(134129/1000000)⟩, ⟨areaIndex (0,5,8),true,(107747/1000000)⟩, ⟨areaIndex (1,5,7),true,(3051/15625)⟩,
   ⟨areaIndex (0,2,7),true,(124811/1000000)⟩, ⟨areaIndex (2,7,8),true,(79021/500000)⟩, ⟨areaIndex (2,3,7),true,(93607/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[26, 0, 186, 194, 21],⟨areaIndex (0,3,8),true,(91487/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 250, 264, 259, 205],⟨areaIndex (1,3,4),true,(7363/25000)⟩⟩,
   .regular ⟨.polynomial 37,[286, 259, 33, 19, 238],⟨areaIndex (0,2,5),true,(127129/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 252, 277, 260, 206],⟨areaIndex (0,3,5),true,(122369/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 266, 273, 7, 8, 29, 247],⟨areaIndex (2,7,8),true,(39849/250000)⟩⟩, .regular ⟨.polynomial 11,[276, 267, 274, 268, 12, 30, 248],⟨areaIndex (5,7,8),true,(131637/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[275, 8, 26, 31, 274, 268, 249],⟨areaIndex (7,8,9),true,(141593/1000000)⟩⟩, .regular ⟨.polynomial 48,[30, 259, 32, 4, 33, 24, 211],⟨areaIndex (0,1,7),true,(16881/100000)⟩⟩,
   .regular ⟨.polynomial 13,[202, 5, 277, 265, 7, 260, 198],⟨areaIndex (0,3,7),true,(180589/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 261, 15, 26, 270, 266, 212],⟨areaIndex (1,3,7),true,(219101/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[295, 10, 13, 30, 33, 260, 251],⟨areaIndex (1,8,9),true,(217607/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 2, 1],⟨areaIndex (0,1,3),true,(1137/2000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(1137/2000)⟩, ⟨areaIndex (1,8,9),true,(217607/1000000)⟩, ⟨areaIndex (1,3,7),true,(219101/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(180589/1000000)⟩, ⟨areaIndex (0,1,7),true,(16881/100000)⟩, ⟨areaIndex (7,8,9),true,(141593/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(131637/1000000)⟩, ⟨areaIndex (2,7,8),true,(39849/250000)⟩, ⟨areaIndex (0,3,5),true,(122369/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(127129/1000000)⟩, ⟨areaIndex (1,3,4),true,(7363/25000)⟩, ⟨areaIndex (0,3,8),true,(91487/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[3, 251, 280],⟨areaIndex (3,7,9),false,(128097/250000)⟩⟩, .regular ⟨.polynomial 18,[282, 281, 6],⟨areaIndex (0,8,9),true,(327593/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[276, 3, 14],⟨areaIndex (1,3,9),true,(201847/500000)⟩⟩, .regular ⟨.polynomial 43,[209, 15, 8],⟨areaIndex (3,7,9),true,(171671/500000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(407681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[260, 7, 8, 9, 291, 18, 266],⟨areaIndex (4,5,7),true,(173659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[258, 13, 287, 27, 14, 275, 238],⟨areaIndex (3,5,7),true,(62371/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[258, 3, 287, 10, 260, 274],⟨areaIndex (2,3,7),false,(111851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[259, 20, 6, 19, 305, 23, 285],⟨areaIndex (1,2,8),true,(112079/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[256, 3, 29, 282, 24, 279, 278],⟨areaIndex (2,3,7),true,(187703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[226, 3, 274, 0, 209, 19],⟨areaIndex (0,2,7),true,(62633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[227, 4, 275, 1, 6, 286],⟨areaIndex (1,5,7),true,(98189/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(98189/500000)⟩, ⟨areaIndex (0,2,7),true,(62633/500000)⟩, ⟨areaIndex (2,3,7),true,(187703/500000)⟩,
   ⟨areaIndex (1,2,8),true,(112079/500000)⟩, ⟨areaIndex (2,3,7),false,(111851/200000)⟩, ⟨areaIndex (3,5,7),true,(62371/250000)⟩,
   ⟨areaIndex (4,5,7),true,(173659/1000000)⟩, ⟨areaIndex (1,2,5),true,(407681/1000000)⟩, ⟨areaIndex (3,7,9),true,(171671/500000)⟩,
   ⟨areaIndex (1,3,9),true,(201847/500000)⟩, ⟨areaIndex (0,8,9),true,(327593/1000000)⟩, ⟨areaIndex (3,7,9),false,(128097/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[4, 218, 19, 280, 21, 20, 295],⟨areaIndex (0,5,8),true,(108001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[215, 19, 20, 277, 283, 274, 272],⟨areaIndex (3,4,7),true,(16779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[13, 19, 26, 220, 17, 212],⟨areaIndex (0,3,8),true,(91531/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 296, 22],⟨areaIndex (0,2,8),true,(188831/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 290, 284],⟨areaIndex (1,2,3),true,(205079/500000)⟩⟩, .regular ⟨.polynomial 30,[290, 5, 11],⟨areaIndex (1,4,5),true,(463037/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 285, 216, 286, 271],⟨areaIndex (3,8,9),true,(11637/125000)⟩⟩, .regular ⟨.polynomial 35,[22, 0, 217, 225, 18],⟨areaIndex (0,3,8),true,(36613/200000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 281, 295, 290, 236],⟨areaIndex (1,3,4),true,(147387/500000)⟩⟩, .regular ⟨.polynomial 37,[317, 290, 29, 16, 269],⟨areaIndex (0,2,5),true,(25527/200000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 283, 308, 291, 237],⟨areaIndex (0,3,5),true,(61217/500000)⟩⟩, .regular ⟨.polynomial 52,[12, 297, 304, 6, 7, 25, 278],⟨areaIndex (2,7,8),true,(160757/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(160757/1000000)⟩, ⟨areaIndex (0,3,5),true,(61217/500000)⟩, ⟨areaIndex (0,2,5),true,(25527/200000)⟩,
   ⟨areaIndex (1,3,4),true,(147387/500000)⟩, ⟨areaIndex (0,3,8),true,(36613/200000)⟩, ⟨areaIndex (3,8,9),true,(11637/125000)⟩,
   ⟨areaIndex (1,4,5),true,(463037/1000000)⟩, ⟨areaIndex (1,2,3),true,(205079/500000)⟩, ⟨areaIndex (0,2,8),true,(188831/500000)⟩,
   ⟨areaIndex (0,3,8),true,(91531/500000)⟩, ⟨areaIndex (3,4,7),true,(16779/125000)⟩, ⟨areaIndex (0,5,8),true,(108001/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 11,[307, 298, 305, 299, 11, 26, 279],⟨areaIndex (5,7,8),true,(65931/500000)⟩⟩, .regular ⟨.polynomial 39,[306, 22, 23, 27, 305, 299, 280],⟨areaIndex (7,8,9),true,(143083/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 290, 28, 4, 29, 21, 242],⟨areaIndex (0,1,7),true,(34059/200000)⟩⟩, .regular ⟨.polynomial 13,[233, 5, 308, 296, 7, 291, 229],⟨areaIndex (0,3,7),true,(22587/125000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 292, 14, 23, 301, 297, 243],⟨areaIndex (1,3,7),true,(219893/1000000)⟩⟩, .regular ⟨.polynomial 49,[326, 10, 12, 27, 29, 291, 282],⟨areaIndex (1,8,9),true,(43989/200000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 2, 1],⟨areaIndex (0,1,3),true,(142721/250000)⟩⟩, .regular ⟨.polynomial 16,[20, 312, 7],⟨areaIndex (0,2,8),true,(379023/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 283, 312],⟨areaIndex (3,7,9),false,(512281/1000000)⟩⟩, .regular ⟨.polynomial 18,[314, 313, 7],⟨areaIndex (0,8,9),true,(329083/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[240, 15, 8],⟨areaIndex (3,7,9),true,(344841/1000000)⟩⟩, .regular ⟨.polynomial 21,[18],⟨areaIndex (1,2,5),true,(205079/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(205079/500000)⟩, ⟨areaIndex (3,7,9),true,(344841/1000000)⟩, ⟨areaIndex (0,8,9),true,(329083/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(512281/1000000)⟩, ⟨areaIndex (0,2,8),true,(379023/1000000)⟩, ⟨areaIndex (0,1,3),true,(142721/250000)⟩,
   ⟨areaIndex (1,8,9),true,(43989/200000)⟩, ⟨areaIndex (1,3,7),true,(219893/1000000)⟩, ⟨areaIndex (0,3,7),true,(22587/125000)⟩,
   ⟨areaIndex (0,1,7),true,(34059/200000)⟩, ⟨areaIndex (7,8,9),true,(143083/1000000)⟩, ⟨areaIndex (5,7,8),true,(65931/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[291, 7, 8, 9, 322, 18, 297],⟨areaIndex (4,5,7),true,(174099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[290, 305, 17, 5, 235, 304],⟨areaIndex (3,8,9),true,(93097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[290, 14, 319, 27, 15, 307, 270],⟨areaIndex (3,5,7),true,(249599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[290, 4, 319, 11, 292, 306],⟨areaIndex (2,3,7),false,(559121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[291, 2, 6, 20, 337, 23, 317],⟨areaIndex (1,2,8),true,(225791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[288, 4, 29, 314, 24, 311, 310],⟨areaIndex (2,3,7),true,(94013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[258, 3, 306, 0, 241, 20],⟨areaIndex (0,2,7),true,(62783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[259, 4, 307, 1, 7, 318],⟨areaIndex (1,5,7),true,(197111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[4, 250, 20, 312, 22, 21, 327],⟨areaIndex (0,5,8),true,(108193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[247, 20, 21, 309, 315, 306, 304],⟨areaIndex (3,4,7),true,(134303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[13, 20, 8, 252, 18, 244],⟨areaIndex (0,3,8),true,(183123/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 328, 23],⟨areaIndex (0,2,8),true,(379323/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(379323/1000000)⟩, ⟨areaIndex (0,3,8),true,(183123/1000000)⟩, ⟨areaIndex (3,4,7),true,(134303/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(108193/1000000)⟩, ⟨areaIndex (1,5,7),true,(197111/1000000)⟩, ⟨areaIndex (0,2,7),true,(62783/500000)⟩,
   ⟨areaIndex (2,3,7),true,(94013/250000)⟩, ⟨areaIndex (1,2,8),true,(225791/1000000)⟩, ⟨areaIndex (2,3,7),false,(559121/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(249599/1000000)⟩, ⟨areaIndex (3,8,9),true,(93097/1000000)⟩, ⟨areaIndex (4,5,7),true,(174099/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[7, 322, 316],⟨areaIndex (1,2,3),true,(411791/1000000)⟩⟩, .regular ⟨.polynomial 53,[323, 19, 11],⟨areaIndex (1,3,9),true,(203021/500000)⟩⟩,
   .regular ⟨.polynomial 30,[323, 6, 13],⟨areaIndex (1,4,5),true,(46421/100000)⟩⟩, .regular ⟨.polynomial 51,[4, 318, 249, 319, 304],⟨areaIndex (3,8,9),true,(93103/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 0, 250, 258, 19],⟨areaIndex (0,3,8),true,(293/1600)⟩⟩, .regular ⟨.polynomial 36,[4, 314, 328, 323, 269],⟨areaIndex (1,3,4),true,(147471/500000)⟩⟩,
   .regular ⟨.polynomial 37,[350, 323, 31, 18, 302],⟨areaIndex (0,2,5),true,(127969/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 316, 341, 324, 270],⟨areaIndex (0,3,5),true,(122477/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 330, 337, 7, 8, 27, 311],⟨areaIndex (2,7,8),true,(161781/1000000)⟩⟩, .regular ⟨.polynomial 11,[340, 331, 338, 332, 12, 28, 312],⟨areaIndex (5,7,8),true,(132017/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[339, 8, 24, 29, 338, 332, 313],⟨areaIndex (7,8,9),true,(7203/50000)⟩⟩, .regular ⟨.polynomial 48,[28, 323, 30, 4, 31, 23, 275],⟨areaIndex (0,1,7),true,(85637/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(85637/500000)⟩, ⟨areaIndex (7,8,9),true,(7203/50000)⟩, ⟨areaIndex (5,7,8),true,(132017/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(161781/1000000)⟩, ⟨areaIndex (0,3,5),true,(122477/1000000)⟩, ⟨areaIndex (0,2,5),true,(127969/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(147471/500000)⟩, ⟨areaIndex (0,3,8),true,(293/1600)⟩, ⟨areaIndex (3,8,9),true,(93103/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(46421/100000)⟩, ⟨areaIndex (1,3,9),true,(203021/500000)⟩, ⟨areaIndex (1,2,3),true,(411791/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 13,[266, 5, 341, 329, 7, 324, 262],⟨areaIndex (0,3,7),true,(90383/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 325, 15, 25, 334, 330, 276],⟨areaIndex (1,3,7),true,(3444/15625)⟩⟩,
   .regular ⟨.polynomial 41,[13, 25, 331, 335, 26, 16, 310],⟨areaIndex (2,4,7),true,(205343/1000000)⟩⟩, .regular ⟨.polynomial 49,[360, 11, 14, 29, 32, 325, 316],⟨areaIndex (1,8,9),true,(55371/250000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 3, 2],⟨areaIndex (0,1,3),true,(71557/125000)⟩⟩, .regular ⟨.polynomial 17,[4, 316, 345],⟨areaIndex (3,7,9),false,(512211/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[347, 346, 7],⟨areaIndex (0,8,9),true,(16503/50000)⟩⟩, .regular ⟨.polynomial 50,[341, 3, 15],⟨areaIndex (1,3,9),true,(407587/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[332, 11, 10],⟨areaIndex (2,5,8),true,(193399/500000)⟩⟩, .regular ⟨.polynomial 43,[275, 17, 10],⟨areaIndex (3,7,9),true,(13833/40000)⟩⟩,
   .regular ⟨.polynomial 21,[21],⟨areaIndex (1,2,5),true,(411791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[326, 9, 10, 11, 357, 20, 332],⟨areaIndex (4,5,7),true,(174387/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(174387/1000000)⟩, ⟨areaIndex (1,2,5),true,(411791/1000000)⟩, ⟨areaIndex (3,7,9),true,(13833/40000)⟩,
   ⟨areaIndex (2,5,8),true,(193399/500000)⟩, ⟨areaIndex (1,3,9),true,(407587/1000000)⟩, ⟨areaIndex (0,8,9),true,(16503/50000)⟩,
   ⟨areaIndex (3,7,9),false,(512211/1000000)⟩, ⟨areaIndex (0,1,3),true,(71557/125000)⟩, ⟨areaIndex (1,8,9),true,(55371/250000)⟩,
   ⟨areaIndex (2,4,7),true,(205343/1000000)⟩, ⟨areaIndex (1,3,7),true,(3444/15625)⟩, ⟨areaIndex (0,3,7),true,(90383/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[324, 15, 353, 29, 16, 341, 304],⟨areaIndex (3,5,7),true,(9987/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[324, 3, 353, 12, 326, 340],⟨areaIndex (2,3,7),false,(279517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[325, 22, 7, 21, 371, 25, 351],⟨areaIndex (1,2,8),true,(226871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[322, 3, 31, 348, 26, 345, 344],⟨areaIndex (2,3,7),true,(376479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[292, 3, 340, 0, 275, 21],⟨areaIndex (0,2,7),true,(25153/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[293, 4, 341, 1, 6, 352],⟨areaIndex (1,5,7),true,(39519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[4, 284, 21, 346, 23, 22, 361],⟨areaIndex (0,5,8),true,(108327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[281, 21, 22, 343, 349, 340, 338],⟨areaIndex (3,4,7),true,(134351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[14, 21, 28, 286, 19, 278],⟨areaIndex (0,3,8),true,(183163/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 362, 24],⟨areaIndex (0,2,8),true,(190273/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 356, 350],⟨areaIndex (1,2,3),true,(412871/1000000)⟩⟩, .regular ⟨.polynomial 30,[356, 5, 11],⟨areaIndex (1,4,5),true,(232491/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(232491/500000)⟩, ⟨areaIndex (1,2,3),true,(412871/1000000)⟩, ⟨areaIndex (0,2,8),true,(190273/500000)⟩,
   ⟨areaIndex (0,3,8),true,(183163/1000000)⟩, ⟨areaIndex (3,4,7),true,(134351/1000000)⟩, ⟨areaIndex (0,5,8),true,(108327/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(39519/200000)⟩, ⟨areaIndex (0,2,7),true,(25153/200000)⟩, ⟨areaIndex (2,3,7),true,(376479/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(226871/1000000)⟩, ⟨areaIndex (2,3,7),false,(279517/500000)⟩, ⟨areaIndex (3,5,7),true,(9987/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 46,[21, 348, 12],⟨areaIndex (2,4,5),true,(47273/100000)⟩⟩, .regular ⟨.polynomial 51,[4, 352, 283, 353, 338],⟨areaIndex (3,8,9),true,(93107/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 0, 284, 292, 20],⟨areaIndex (0,3,8),true,(45791/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 348, 362, 357, 303],⟨areaIndex (1,3,4),true,(295053/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[384, 357, 32, 17, 336],⟨areaIndex (0,2,5),true,(32047/250000)⟩⟩, .regular ⟨.polynomial 38,[0, 350, 375, 358, 304],⟨areaIndex (0,3,5),true,(61253/500000)⟩⟩,
   .regular ⟨.polynomial 47,[360, 373, 351, 13, 5, 29, 306],⟨areaIndex (0,4,7),true,(67859/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 365, 372, 8, 9, 29, 346],⟨areaIndex (2,7,8),true,(162493/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[375, 366, 373, 367, 13, 30, 347],⟨areaIndex (5,7,8),true,(66061/500000)⟩⟩, .regular ⟨.polynomial 39,[374, 25, 26, 31, 373, 367, 348],⟨areaIndex (7,8,9),true,(2261/15625)⟩⟩,
   .regular ⟨.polynomial 48,[29, 358, 32, 5, 33, 23, 310],⟨areaIndex (0,1,7),true,(171919/1000000)⟩⟩, .regular ⟨.polynomial 13,[301, 6, 376, 364, 8, 359, 297],⟨areaIndex (0,3,7),true,(45203/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(45203/250000)⟩, ⟨areaIndex (0,1,7),true,(171919/1000000)⟩, ⟨areaIndex (7,8,9),true,(2261/15625)⟩,
   ⟨areaIndex (5,7,8),true,(66061/500000)⟩, ⟨areaIndex (2,7,8),true,(162493/1000000)⟩, ⟨areaIndex (0,4,7),true,(67859/500000)⟩,
   ⟨areaIndex (0,3,5),true,(61253/500000)⟩, ⟨areaIndex (0,2,5),true,(32047/250000)⟩, ⟨areaIndex (1,3,4),true,(295053/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(45791/250000)⟩, ⟨areaIndex (3,8,9),true,(93107/1000000)⟩, ⟨areaIndex (2,4,5),true,(47273/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[8, 360, 16, 25, 369, 365, 311],⟨areaIndex (1,3,7),true,(110381/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 28, 303, 26, 371, 361, 313],⟨areaIndex (1,7,8),true,(30603/200000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 2, 1],⟨areaIndex (0,1,3),true,(573493/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 8, 372],⟨areaIndex (0,1,4),true,(400637/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 381, 2],⟨areaIndex (0,1,8),true,(208967/500000)⟩⟩, .regular ⟨.polynomial 56,[14, 352, 15],⟨areaIndex (0,8,9),false,(254853/500000)⟩⟩,
   .regular ⟨.polynomial 18,[383, 382, 8],⟨areaIndex (0,8,9),true,(20669/62500)⟩⟩, .regular ⟨.polynomial 20,[367, 11, 10],⟨areaIndex (2,5,8),true,(77523/200000)⟩⟩,
   .support 57 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [3, 2] ⟨areaIndex (0,1,9),true,(209699/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[360, 8, 9, 10, 391, 21, 366],⟨areaIndex (4,5,7),true,(174577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[358, 14, 387, 29, 16, 375, 338],⟨areaIndex (3,5,7),true,(9989/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[354, 1, 29, 380, 24, 377, 376],⟨areaIndex (2,3,7),true,(188381/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(188381/500000)⟩, ⟨areaIndex (3,5,7),true,(9989/40000)⟩, ⟨areaIndex (4,5,7),true,(174577/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(209699/1000000)⟩, ⟨areaIndex (2,5,8),true,(77523/200000)⟩, ⟨areaIndex (0,8,9),true,(20669/62500)⟩,
   ⟨areaIndex (0,8,9),false,(254853/500000)⟩, ⟨areaIndex (0,1,8),true,(208967/500000)⟩, ⟨areaIndex (0,1,4),true,(400637/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(573493/1000000)⟩, ⟨areaIndex (1,7,8),true,(30603/200000)⟩, ⟨areaIndex (1,3,7),true,(110381/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[324, 1, 372, 0, 324],⟨areaIndex (3,5,7),false,(218619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[325, 341, 5, 377, 325],⟨areaIndex (3,5,8),false,(85277/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(85277/200000)⟩, ⟨areaIndex (3,5,7),false,(218619/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(573493/1000000)⟩, ⟨areaIndex (0,1,4),true,(400637/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(208967/500000)⟩, ⟨areaIndex (0,1,9),true,(209699/1000000)⟩, ⟨areaIndex (0,3,9),true,(22141/31250)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(20669/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(232491/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(218619/500000)⟩,
   ⟨areaIndex (3,5,8),false,(85277/200000)⟩]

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
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpStage1
