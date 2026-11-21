module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmLm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((8059/40000),(756997/2000000)), ((7279/62500),(33721/200000)), ((25327/31250),(53781/62500)), ((45689/62500),(907/1000)), ((632913/1000000),(53781/62500)), ((365793/500000),(1)), ((8519/25000),(32997/50000)), ((62497/500000),(33409/125000)), ((403123/1000000),(381133/500000)), ((374983/1000000),(324533/500000)), ((98513/500000),(230297/500000)), ((593239/1000000),(888679/1000000)), ((481613/500000),(1)), ((240353/1000000),(416329/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false,
   Bracket.fact (3,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (0,6,9) true, Bracket.fact (1,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (1,6,7) true,
   Bracket.fact (3,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(335033491/500000000)⟩, ⟨areaIndex (3,4,5),false,(8403049961/31250000000)⟩, ⟨areaIndex (2,8,9),false,(211914346023/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(16467364583/31250000000)⟩, ⟨areaIndex (2,4,5),false,(53781/62500)⟩, ⟨areaIndex (2,3,9),false,(3948550181/31250000000)⟩,
   ⟨areaIndex (2,3,5),false,(28894589/31250000)⟩, ⟨areaIndex (1,3,8),false,(45392945841/62500000000)⟩, ⟨areaIndex (1,3,5),false,(61823053/62500000)⟩,
   ⟨areaIndex (1,2,9),false,(9680065579/31250000000)⟩, ⟨areaIndex (0,4,5),false,(1717818921/2500000000)⟩, ⟨areaIndex (0,3,9),false,(666647/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(31941/40000)⟩, ⟨areaIndex (0,2,9),false,(51381436741/125000000000)⟩, ⟨areaIndex (0,2,5),false,(1717818921/2500000000)⟩,
   ⟨areaIndex (0,2,4),false,(53781/62500)⟩, ⟨areaIndex (0,2,3),false,(104158990843/125000000000)⟩, ⟨areaIndex (0,1,3),false,(187042598163/400000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(369412963623/1000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(8234073279/50000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(70494656217/250000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(2876589953/7812500000)⟩, ⟨areaIndex (2,3,5),true,(22846950039/31250000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(621858316471/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(73149124399/100000000000)⟩, ⟨areaIndex (1,2,9),true,(154272736227/1000000000000)⟩, ⟨areaIndex (1,2,8),true,(380775791301/1000000000000)⟩,
   ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(234787529187/500000000000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,3),true,(29325895851/62500000000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(13604122411/40000000000)⟩,
   ⟨areaIndex (0,4,9),true,(566093409911/1000000000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(28247/80000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(1486522425653/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(5172741681/40000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (335033491/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (8403049961/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (211914346023/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (16467364583/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (53781/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (3948550181/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (28894589/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (45392945841/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (61823053/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (9680065579/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1717818921/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (666647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (31941/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (51381436741/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1717818921/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (53781/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (104158990843/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (187042598163/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (369412963623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (8234073279/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (70494656217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (2876589953/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (22846950039/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (621858316471/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (73149124399/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (154272736227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (380775791301/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (234787529187/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (29325895851/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (13604122411/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (566093409911/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (28247/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1486522425653/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (5172741681/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,6⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨6,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 5 2 7 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 3 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 8 0 2 3 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 1 2 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 9 2 3 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 9 2 4 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,3,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (1,2,7) 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 8 1 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 59, 56],⟨areaIndex (2,3,6),false,(57659/125000)⟩⟩, .regular ⟨.polynomial 1,[4, 31, 21],⟨areaIndex (2,5,7),false,(85239/250000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 27, 21],⟨areaIndex (3,5,9),true,(350681/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 55, 62, 57, 16],⟨areaIndex (0,4,6),true,(3703/12500)⟩⟩,
   .regular ⟨.polynomial 4,[64, 38, 63, 41, 18],⟨areaIndex (2,4,6),true,(194527/1000000)⟩⟩, .regular ⟨.polynomial 5,[66, 48, 60, 56, 22],⟨areaIndex (2,3,7),true,(115673/500000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 3, 51, 44, 12],⟨areaIndex (1,3,9),true,(251531/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 26, 60, 33, 7],⟨areaIndex (0,5,8),true,(96209/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 27, 50, 34, 8],⟨areaIndex (1,5,8),true,(93917/500000)⟩⟩, .regular ⟨.polynomial 9,[49, 28, 42, 35, 9],⟨areaIndex (2,5,8),true,(140607/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 29, 36, 32, 10],⟨areaIndex (5,6,8),true,(33761/250000)⟩⟩, .regular ⟨.polynomial 11,[70, 38, 67, 45, 10],⟨areaIndex (0,5,6),true,(49043/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(49043/250000)⟩, ⟨areaIndex (5,6,8),true,(33761/250000)⟩, ⟨areaIndex (2,5,8),true,(140607/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93917/500000)⟩, ⟨areaIndex (0,5,8),true,(96209/1000000)⟩, ⟨areaIndex (1,3,9),true,(251531/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115673/500000)⟩, ⟨areaIndex (2,4,6),true,(194527/1000000)⟩, ⟨areaIndex (0,4,6),true,(3703/12500)⟩,
   ⟨areaIndex (3,5,9),true,(350681/1000000)⟩, ⟨areaIndex (2,5,7),false,(85239/250000)⟩, ⟨areaIndex (2,3,6),false,(57659/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 63, 43, 57, 2, 55, 19],⟨areaIndex (2,5,7),true,(171753/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 6, 31, 64, 42, 56, 20],⟨areaIndex (2,7,9),true,(25603/200000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 56, 32, 63, 0, 5, 16],⟨areaIndex (1,5,7),true,(11849/40000)⟩⟩, .regular ⟨.polynomial 15,[41, 1, 34, 9, 12, 46, 13],⟨areaIndex (3,8,9),true,(24209/125000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 35, 54, 8, 74, 42, 27],⟨areaIndex (2,5,8),true,(149159/1000000)⟩⟩, .regular ⟨.polynomial 17,[65, 36, 48, 59, 64, 37, 20],⟨areaIndex (1,7,8),true,(226189/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 37, 49, 15, 57, 38, 21],⟨areaIndex (3,7,8),true,(167701/1000000)⟩⟩, .regular ⟨.polynomial 19,[55, 38, 50, 42, 54, 39, 22],⟨areaIndex (4,7,8),true,(4089/31250)⟩⟩,
   .regular ⟨.polynomial 20,[71, 29, 58],⟨areaIndex (1,3,9),true,(63113/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 52, 2],⟨areaIndex (2,3,8),true,(492047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 8, 42],⟨areaIndex (2,5,9),true,(6137/15625)⟩⟩, .regular ⟨.polynomial 23,[49, 4, 44],⟨areaIndex (3,5,7),true,(353701/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(353701/1000000)⟩, ⟨areaIndex (2,5,9),true,(6137/15625)⟩, ⟨areaIndex (2,3,8),true,(492047/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(63113/250000)⟩, ⟨areaIndex (4,7,8),true,(4089/31250)⟩, ⟨areaIndex (3,7,8),true,(167701/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(226189/1000000)⟩, ⟨areaIndex (2,5,8),true,(149159/1000000)⟩, ⟨areaIndex (3,8,9),true,(24209/125000)⟩,
   ⟨areaIndex (1,5,7),true,(11849/40000)⟩, ⟨areaIndex (2,7,9),true,(25603/200000)⟩, ⟨areaIndex (2,5,7),true,(171753/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50, 8, 43],⟨areaIndex (3,5,9),true,(47459/125000)⟩⟩, .regular ⟨.polynomial 25,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,1,2, false⟩,[41, 21, 22, 85, 88, 76],⟨areaIndex (1,2,6),true,(104239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,5, true⟩,[41, 61, 15, 86, 39, 1],⟨areaIndex (3,5,6),false,(19239/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,5, true⟩,[42, 62, 16, 87, 38, 32],⟨areaIndex (4,5,6),false,(720567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[37, 5, 14, 72, 80, 69],⟨areaIndex (2,3,7),true,(47303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[38, 6, 15, 73, 76, 68, 7],⟨areaIndex (2,7,9),true,(143093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,6, true⟩,[39, 7, 16, 74, 75, 58],⟨areaIndex (3,6,7),true,(98503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[6, 58, 15, 10, 83, 40],⟨areaIndex (1,3,8),false,(676961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 59, 16, 11, 7],⟨areaIndex (2,3,8),false,(664841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[8, 60, 17, 12, 39, 37],⟨areaIndex (2,8,9),false,(101761/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[9, 61, 18, 13, 73, 10],⟨areaIndex (3,8,9),true,(215507/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(215507/1000000)⟩, ⟨areaIndex (2,8,9),false,(101761/250000)⟩, ⟨areaIndex (2,3,8),false,(664841/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(676961/1000000)⟩, ⟨areaIndex (3,6,7),true,(98503/1000000)⟩, ⟨areaIndex (2,7,9),true,(143093/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(47303/200000)⟩, ⟨areaIndex (4,5,6),false,(720567/1000000)⟩, ⟨areaIndex (3,5,6),false,(19239/25000)⟩,
   ⟨areaIndex (1,2,6),true,(104239/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(47459/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[2, 17, 67, 6, 70, 63, 25],⟨areaIndex (5,6,7),true,(96013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,3, true⟩,[2, 55, 6, 68, 88, 4, 16],⟨areaIndex (1,3,7),false,(101369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[3, 56, 7, 69, 4, 76],⟨areaIndex (2,3,7),false,(21237/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,3,5, true⟩,[11, 2, 7, 15, 11],⟨areaIndex (3,5,7),false,(479031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,4,5, true⟩,[12, 3, 8, 16, 41, 11],⟨areaIndex (4,5,7),false,(32227/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[1, 62, 22, 67, 49, 3],⟨areaIndex (1,3,8),false,(644451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[2, 63, 23, 68, 16, 3],⟨areaIndex (2,3,8),false,(124159/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 64, 23, 67, 93, 92, 91],⟨areaIndex (1,2,8),true,(40221/100000)⟩⟩,
   .regular ⟨.polynomial 26,[26, 65],⟨areaIndex (1,3,5),true,(826039/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 86, 77],⟨areaIndex (1,2,7),true,(290239/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 33, 22],⟨areaIndex (2,3,5),true,(761969/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 78, 28],⟨areaIndex (2,3,8),true,(7769/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(7769/15625)⟩, ⟨areaIndex (2,3,5),true,(761969/1000000)⟩, ⟨areaIndex (1,2,7),true,(290239/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(826039/1000000)⟩, ⟨areaIndex (1,2,8),true,(40221/100000)⟩, ⟨areaIndex (2,3,8),false,(124159/200000)⟩,
   ⟨areaIndex (1,3,8),false,(644451/1000000)⟩, ⟨areaIndex (4,5,7),false,(32227/62500)⟩, ⟨areaIndex (3,5,7),false,(479031/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(21237/62500)⟩, ⟨areaIndex (1,3,7),false,(101369/500000)⟩, ⟨areaIndex (5,6,7),true,(96013/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[5, 18, 79],⟨areaIndex (3,7,8),false,(3641/12500)⟩⟩, .regular ⟨.polynomial 30,[80, 18, 67],⟨areaIndex (2,8,9),true,(329093/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 14, 69],⟨areaIndex (3,5,9),true,(401507/1000000)⟩⟩, .regular ⟨.polynomial 31,[102, 27, 94, 4, 59],⟨areaIndex (2,3,7),true,(239417/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[103, 1, 7, 90, 26],⟨areaIndex (1,3,9),true,(36551/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 74, 84, 79, 4],⟨areaIndex (2,5,8),true,(47111/250000)⟩⟩,
   .regular ⟨.polynomial 12,[75, 105, 85, 9, 0, 97, 12],⟨areaIndex (2,5,7),true,(21411/100000)⟩⟩, .regular ⟨.polynomial 13,[86, 2, 73, 106, 5, 98, 13],⟨areaIndex (2,7,9),true,(157399/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 87, 32, 12, 99, 2, 13],⟨areaIndex (1,5,7),true,(190569/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 76, 88, 6, 9, 77, 60],⟨areaIndex (3,7,8),true,(40173/200000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 3, 34],⟨areaIndex (2,3,5),true,(201807/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 90, 1],⟨areaIndex (2,3,8),true,(266641/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(266641/500000)⟩, ⟨areaIndex (2,3,5),true,(201807/250000)⟩, ⟨areaIndex (3,7,8),true,(40173/200000)⟩,
   ⟨areaIndex (1,5,7),true,(190569/500000)⟩, ⟨areaIndex (2,7,9),true,(157399/1000000)⟩, ⟨areaIndex (2,5,7),true,(21411/100000)⟩,
   ⟨areaIndex (2,5,8),true,(47111/250000)⟩, ⟨areaIndex (1,3,9),true,(36551/125000)⟩, ⟨areaIndex (2,3,7),true,(239417/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(401507/1000000)⟩, ⟨areaIndex (2,8,9),true,(329093/1000000)⟩, ⟨areaIndex (3,7,8),false,(3641/12500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[91, 4, 78],⟨areaIndex (2,8,9),true,(343399/1000000)⟩⟩, .regular ⟨.polynomial 23,[87, 3, 82],⟨areaIndex (3,5,7),true,(77373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[70, 0, 5, 105, 70],⟨areaIndex (1,5,7),false,(63663/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[71, 1, 6, 106, 114, 4],⟨areaIndex (2,3,7),true,(64851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[38, 2, 9, 0, 38],⟨areaIndex (2,5,7),false,(260731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[39, 3, 10, 1, 39],⟨areaIndex (3,5,7),false,(216743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[40, 92, 12, 6, 71, 69],⟨areaIndex (2,8,9),false,(389693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, false⟩,[24, 9, 98, 3, 105, 6],⟨areaIndex (2,7,9),true,(9839/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[1, 86, 0, 99, 25, 106],⟨areaIndex (2,3,7),false,(37787/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[3, 90, 11, 95, 112, 6],⟨areaIndex (1,7,8),false,(13541/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[4, 91, 12, 96, 44, 1],⟨areaIndex (2,3,8),false,(14567/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 92, 13, 97, 12, 16],⟨areaIndex (2,5,8),true,(219117/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(219117/1000000)⟩, ⟨areaIndex (2,3,8),false,(14567/25000)⟩, ⟨areaIndex (1,7,8),false,(13541/50000)⟩,
   ⟨areaIndex (2,3,7),false,(37787/125000)⟩, ⟨areaIndex (2,7,9),true,(9839/62500)⟩, ⟨areaIndex (2,8,9),false,(389693/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(216743/500000)⟩, ⟨areaIndex (2,5,7),false,(260731/1000000)⟩, ⟨areaIndex (2,3,7),true,(64851/250000)⟩,
   ⟨areaIndex (1,5,7),false,(63663/125000)⟩, ⟨areaIndex (3,5,7),true,(77373/200000)⟩, ⟨areaIndex (2,8,9),true,(343399/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[8, 17, 10],⟨areaIndex (2,3,5),true,(860379/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 104, 15],⟨areaIndex (2,3,7),false,(57763/200000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 10, 105],⟨areaIndex (3,7,8),false,(57569/250000)⟩⟩, .regular ⟨.polynomial 36,[2, 106, 11, 3, 4],⟨areaIndex (2,5,7),true,(234871/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 14, 119, 0, 2],⟨areaIndex (1,5,7),true,(232201/500000)⟩⟩, .regular ⟨.polynomial 38,[31, 98, 0, 108, 12],⟨areaIndex (1,7,8),true,(67293/250000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 13, 32, 99, 109],⟨areaIndex (1,5,7),false,(469021/1000000)⟩⟩, .regular ⟨.polynomial 39,[122, 100, 1, 17, 4],⟨areaIndex (1,5,7),true,(489769/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(489769/1000000)⟩, ⟨areaIndex (1,5,7),false,(469021/1000000)⟩, ⟨areaIndex (1,7,8),true,(67293/250000)⟩,
   ⟨areaIndex (1,5,7),true,(232201/500000)⟩, ⟨areaIndex (2,5,7),true,(234871/1000000)⟩, ⟨areaIndex (3,7,8),false,(57569/250000)⟩,
   ⟨areaIndex (2,3,7),false,(57763/200000)⟩, ⟨areaIndex (2,3,5),true,(860379/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,5,7)) (low := (489769/1000000))
    (high := (469021/1000000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlmStage1
