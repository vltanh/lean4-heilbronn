module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((6069/50000),(108661/200000)), ((29197/250000),(281479/1000000)), ((10903/20000),(430491/500000)), ((391933/500000),(907/1000)), ((25177/200000),(281479/1000000)), ((391933/500000),(182611/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((98733/250000),(138637/200000)), ((14831/50000),(288743/500000)), ((481521/1000000),(340823/500000)), ((118447/200000),(817213/1000000)), ((752737/1000000),(1)), ((60801/500000),(214289/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(30298537909/62500000000)⟩, ⟨areaIndex (4,5,9),false,(50318426057/125000000000)⟩, ⟨areaIndex (3,8,9),false,(203606184821/500000000000)⟩,
   ⟨areaIndex (3,5,9),false,(157379035493/200000000000)⟩, ⟨areaIndex (3,4,5),false,(108067/500000)⟩, ⟨areaIndex (2,8,9),false,(385344327831/1000000000000)⟩,
   ⟨areaIndex (2,7,9),false,(147429786051/500000000000)⟩, ⟨areaIndex (2,3,9),false,(3572382803/10000000000)⟩, ⟨areaIndex (2,3,8),false,(228889221917/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(3639016467/4000000000)⟩, ⟨areaIndex (2,3,4),false,(167024671/200000000)⟩, ⟨areaIndex (1,8,9),false,(67742006589/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(441052893303/500000000000)⟩, ⟨areaIndex (1,4,5),false,(281479/1000000)⟩, ⟨areaIndex (1,3,5),false,(45617392433/50000000000)⟩,
   ⟨areaIndex (1,3,4),false,(438040585499/500000000000)⟩, ⟨areaIndex (1,2,9),false,(79736294033/500000000000)⟩, ⟨areaIndex (1,2,8),false,(304082505661/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(67949005267/100000000000)⟩, ⟨areaIndex (1,2,3),false,(337491979/500000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(6493519817/40000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(391933/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(201815766393/500000000000)⟩, ⟨areaIndex (1,4,9),true,(235629/500000)⟩, ⟨areaIndex (1,4,5),true,(61959414501/500000000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(391933/500000)⟩,
   ⟨areaIndex (1,3,4),true,(718521/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(103341366043/500000000000)⟩, ⟨areaIndex (1,2,4),true,(263671/1000000)⟩, ⟨areaIndex (1,2,3),true,(103341366043/500000000000)⟩,
   ⟨areaIndex (0,5,8),true,(115835173281/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(12694449167/40000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (30298537909/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (50318426057/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (203606184821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (157379035493/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (108067/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (385344327831/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (147429786051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (3572382803/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (228889221917/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (3639016467/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (167024671/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (67742006589/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (441052893303/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (281479/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (45617392433/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (438040585499/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (79736294033/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (304082505661/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (67949005267/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (337491979/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (6493519817/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (391933/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (201815766393/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (235629/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (61959414501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (391933/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (718521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (103341366043/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (263671/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (103341366043/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (115835173281/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (12694449167/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 2 4 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 2 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 3 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 3 5 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 1 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 7 1 3 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 5 1 2 4 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 0 1 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 1 2 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 1 2 3 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 1 3 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 2 3 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 9 2 3 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (4,5,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (5,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 8 3 5 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 1 2 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,2,3,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,4,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,2,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,3,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (5,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 2 4 5 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 8 4 5 7 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,5,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 3 8 4 5 7 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,7,8,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,4,8) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,4,7,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 27],⟨areaIndex (7,8,9),false,(93523/500000)⟩⟩, .regular ⟨.polynomial 1,[57, 55, 30],⟨areaIndex (0,3,5),true,(60367/200000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 47, 31],⟨areaIndex (1,5,8),false,(135087/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 33, 24],⟨areaIndex (3,7,9),false,(25931/62500)⟩⟩,
   .regular ⟨.polynomial 4,[55, 42, 53, 43, 23],⟨areaIndex (2,5,9),true,(68239/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 33, 52, 43, 14],⟨areaIndex (1,3,9),true,(237797/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 35, 51, 38, 20],⟨areaIndex (3,4,8),true,(50841/500000)⟩⟩, .regular ⟨.polynomial 7,[52, 35, 1, 36, 21],⟨areaIndex (3,8,9),true,(59117/250000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 36, 15, 12, 17],⟨areaIndex (3,4,9),true,(222271/500000)⟩⟩, .regular ⟨.polynomial 9,[68, 48, 7, 60, 23],⟨areaIndex (0,2,5),true,(3707/25000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 35, 65, 52, 23],⟨areaIndex (0,5,9),true,(225539/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 32, 6, 41, 14],⟨areaIndex (2,5,7),true,(141031/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(141031/1000000)⟩, ⟨areaIndex (0,5,9),true,(225539/1000000)⟩, ⟨areaIndex (0,2,5),true,(3707/25000)⟩,
   ⟨areaIndex (3,4,9),true,(222271/500000)⟩, ⟨areaIndex (3,8,9),true,(59117/250000)⟩, ⟨areaIndex (3,4,8),true,(50841/500000)⟩,
   ⟨areaIndex (1,3,9),true,(237797/1000000)⟩, ⟨areaIndex (2,5,9),true,(68239/500000)⟩, ⟨areaIndex (3,7,9),false,(25931/62500)⟩,
   ⟨areaIndex (1,5,8),false,(135087/250000)⟩, ⟨areaIndex (0,3,5),true,(60367/200000)⟩, ⟨areaIndex (7,8,9),false,(93523/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 33, 42, 35, 8],⟨areaIndex (4,5,7),true,(125077/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 38, 55, 47, 25],⟨areaIndex (2,5,9),true,(78539/500000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 35, 56, 37, 15],⟨areaIndex (1,7,9),true,(50531/250000)⟩⟩, .regular ⟨.polynomial 15,[49, 36, 1, 38, 16],⟨areaIndex (2,7,9),true,(50373/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 37, 44, 39, 17],⟨areaIndex (3,7,9),true,(52607/200000)⟩⟩, .regular ⟨.polynomial 17,[4, 66, 38, 69, 40, 68, 18],⟨areaIndex (1,2,7),true,(137561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 59, 11, 0, 53, 64, 26],⟨areaIndex (1,4,7),true,(3566/15625)⟩⟩, .regular ⟨.polynomial 19,[48, 4, 39, 65, 47, 60, 21],⟨areaIndex (1,5,7),true,(268377/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 55, 49, 78, 76, 57, 30],⟨areaIndex (0,5,8),true,(154257/1000000)⟩⟩, .regular ⟨.polynomial 21,[68, 56, 50, 73, 66, 58, 31],⟨areaIndex (1,5,8),true,(5398/15625)⟩⟩,
   .regular ⟨.polynomial 22,[69, 55, 51, 4, 67, 10, 19],⟨areaIndex (2,3,7),true,(231407/1000000)⟩⟩, .regular ⟨.polynomial 23,[75, 52, 58, 70, 73, 55, 32],⟨areaIndex (1,4,8),true,(295867/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(295867/1000000)⟩, ⟨areaIndex (2,3,7),true,(231407/1000000)⟩, ⟨areaIndex (1,5,8),true,(5398/15625)⟩,
   ⟨areaIndex (0,5,8),true,(154257/1000000)⟩, ⟨areaIndex (1,5,7),true,(268377/1000000)⟩, ⟨areaIndex (1,4,7),true,(3566/15625)⟩,
   ⟨areaIndex (1,2,7),true,(137561/1000000)⟩, ⟨areaIndex (3,7,9),true,(52607/200000)⟩, ⟨areaIndex (2,7,9),true,(50373/500000)⟩,
   ⟨areaIndex (1,7,9),true,(50531/250000)⟩, ⟨areaIndex (2,5,9),true,(78539/500000)⟩, ⟨areaIndex (4,5,7),true,(125077/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[84, 45, 70, 13, 81, 66, 27],⟨areaIndex (0,1,7),true,(107333/1000000)⟩⟩, .regular ⟨.polynomial 25,[58, 67, 66, 11, 75, 46, 25],⟨areaIndex (1,2,7),true,(16109/100000)⟩⟩,
   .regular ⟨.polynomial 26,[64, 67, 20, 59, 75, 53, 25],⟨areaIndex (1,2,3),true,(210713/1000000)⟩⟩, .regular ⟨.polynomial 27,[59, 68, 71, 54, 74, 51, 42],⟨areaIndex (5,7,8),true,(106237/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 61, 14, 55, 66, 0, 37],⟨areaIndex (7,8,9),true,(97861/1000000)⟩⟩, .regular ⟨.polynomial 29,[69, 50, 68, 52, 33, 35, 25],⟨areaIndex (2,4,5),true,(2776/15625)⟩⟩,
   .regular ⟨.polynomial 30,[5, 87, 76],⟨areaIndex (0,1,3),true,(293333/1000000)⟩⟩, .regular ⟨.polynomial 31,[87, 10, 60],⟨areaIndex (0,3,5),true,(340257/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 73, 65],⟨areaIndex (1,2,8),true,(34709/100000)⟩⟩, .regular ⟨.polynomial 33,[69, 17, 56],⟨areaIndex (2,4,9),true,(143373/500000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 67, 6],⟨areaIndex (2,5,8),true,(85067/250000)⟩⟩, .regular ⟨.polynomial 35,[28, 62, 59],⟨areaIndex (3,4,7),true,(143841/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(143841/500000)⟩, ⟨areaIndex (2,5,8),true,(85067/250000)⟩, ⟨areaIndex (2,4,9),true,(143373/500000)⟩,
   ⟨areaIndex (1,2,8),true,(34709/100000)⟩, ⟨areaIndex (0,3,5),true,(340257/1000000)⟩, ⟨areaIndex (0,1,3),true,(293333/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(2776/15625)⟩, ⟨areaIndex (7,8,9),true,(97861/1000000)⟩, ⟨areaIndex (5,7,8),true,(106237/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(210713/1000000)⟩, ⟨areaIndex (1,2,7),true,(16109/100000)⟩, ⟨areaIndex (0,1,7),true,(107333/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[39, 19, 57],⟨areaIndex (3,5,7),false,(430861/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 60, 58],⟨areaIndex (4,5,9),true,(311077/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 59, 9],⟨areaIndex (5,8,9),true,(148549/500000)⟩⟩, .support 39 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [5, 40] ⟨areaIndex (2,5,9),true,(21739/125000)⟩,
   .regular ⟨.polynomial 40,[13],⟨areaIndex (1,2,5),true,(210713/1000000)⟩⟩, .regular ⟨.polynomial 41,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 42,[82],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 42,[13],⟨areaIndex (2,3,4),false,(12849/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[61, 77, 85, 18, 60, 49],⟨areaIndex (2,7,9),false,(145939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[62, 78, 86, 19, 92, 84, 74],⟨areaIndex (3,5,7),true,(304293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[61, 39, 22, 91, 59, 50],⟨areaIndex (4,5,8),false,(169771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[61, 76, 25, 92, 20, 86],⟨areaIndex (2,3,8),true,(65297/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(65297/250000)⟩, ⟨areaIndex (4,5,8),false,(169771/1000000)⟩, ⟨areaIndex (3,5,7),true,(304293/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(145939/500000)⟩, ⟨areaIndex (2,3,4),false,(12849/15625)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(210713/1000000)⟩, ⟨areaIndex (2,5,9),true,(21739/125000)⟩,
   ⟨areaIndex (5,8,9),true,(148549/500000)⟩, ⟨areaIndex (4,5,9),true,(311077/1000000)⟩, ⟨areaIndex (3,5,7),false,(430861/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[62, 77, 26, 93, 100, 4, 18],⟨areaIndex (2,4,8),false,(40583/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[63, 78, 27, 94, 8, 7],⟨areaIndex (2,5,8),false,(257851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[64, 79, 28, 95, 92, 53],⟨areaIndex (5,8,9),false,(53113/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 44, 86, 3, 41, 19, 106],⟨areaIndex (0,5,8),true,(45931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 45, 87, 4, 11, 99, 96],⟨areaIndex (1,5,8),true,(89639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 46, 88, 5, 9],⟨areaIndex (2,3,8),false,(220827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 42, 31, 115, 23, 113],⟨areaIndex (0,1,7),true,(2483/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[13, 84, 20, 7, 74, 73],⟨areaIndex (1,2,8),false,(9502/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 80, 89, 92, 13, 9],⟨areaIndex (4,5,7),false,(204659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[20, 29, 84, 86, 61, 0],⟨areaIndex (4,5,8),false,(83503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[61, 79, 41, 12, 97, 18],⟨areaIndex (2,5,7),true,(159893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[62, 80, 42, 13, 62],⟨areaIndex (3,7,9),false,(389603/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(389603/1000000)⟩, ⟨areaIndex (2,5,7),true,(159893/1000000)⟩, ⟨areaIndex (4,5,8),false,(83503/500000)⟩,
   ⟨areaIndex (4,5,7),false,(204659/1000000)⟩, ⟨areaIndex (1,2,8),false,(9502/15625)⟩, ⟨areaIndex (0,1,7),true,(2483/20000)⟩,
   ⟨areaIndex (2,3,8),false,(220827/500000)⟩, ⟨areaIndex (1,5,8),true,(89639/250000)⟩, ⟨areaIndex (0,5,8),true,(45931/250000)⟩,
   ⟨areaIndex (5,8,9),false,(53113/125000)⟩, ⟨areaIndex (2,5,8),false,(257851/500000)⟩, ⟨areaIndex (2,4,8),false,(40583/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[63, 81, 43, 14, 92, 22],⟨areaIndex (4,5,7),true,(26257/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[64, 22, 53, 90, 75, 55],⟨areaIndex (1,3,8),false,(215977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[65, 23, 54, 91, 65],⟨areaIndex (3,8,9),false,(198399/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,5, true⟩,[64, 84, 86, 2, 95, 66],⟨areaIndex (3,5,7),false,(401819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,8, false⟩,[65, 85, 87, 3, 90, 13],⟨areaIndex (5,7,8),false,(207089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[14, 36, 86, 37, 24, 32, 114],⟨areaIndex (1,2,7),true,(43931/250000)⟩⟩,
   .regular ⟨.polynomial 0,[93, 37],⟨areaIndex (3,5,9),true,(697711/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 124, 113],⟨areaIndex (0,1,3),true,(6203/20000)⟩⟩,
   .regular ⟨.polynomial 1,[124, 16, 97],⟨areaIndex (0,3,5),true,(92431/250000)⟩⟩, .regular ⟨.polynomial 44,[3, 110, 102],⟨areaIndex (1,2,8),true,(90431/250000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 111, 97],⟨areaIndex (1,3,7),false,(122977/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 104, 43],⟨areaIndex (2,5,8),true,(35913/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35913/100000)⟩, ⟨areaIndex (1,3,7),false,(122977/500000)⟩, ⟨areaIndex (1,2,8),true,(90431/250000)⟩,
   ⟨areaIndex (0,3,5),true,(92431/250000)⟩, ⟨areaIndex (0,1,3),true,(6203/20000)⟩, ⟨areaIndex (3,5,9),true,(697711/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(43931/250000)⟩, ⟨areaIndex (5,7,8),false,(207089/1000000)⟩, ⟨areaIndex (3,5,7),false,(401819/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(198399/500000)⟩, ⟨areaIndex (1,3,8),false,(215977/500000)⟩, ⟨areaIndex (4,5,7),true,(26257/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[131, 111, 3, 31, 86],⟨areaIndex (0,2,5),true,(165293/1000000)⟩⟩, .regular ⟨.polynomial 47,[53, 106, 114, 14, 8],⟨areaIndex (1,2,7),true,(24041/125000)⟩⟩,
   .regular ⟨.polynomial 48,[55, 95, 54, 97, 17],⟨areaIndex (1,7,9),true,(112831/500000)⟩⟩, .regular ⟨.polynomial 49,[111, 96, 16, 98, 18],⟨areaIndex (2,7,9),true,(57459/500000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 97, 30, 99, 19],⟨areaIndex (3,7,9),true,(269001/1000000)⟩⟩, .regular ⟨.polynomial 12,[41, 98, 31, 100, 17],⟨areaIndex (4,5,7),true,(141307/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 111, 119, 6, 22],⟨areaIndex (5,7,8),true,(54877/500000)⟩⟩, .regular ⟨.polynomial 18,[119, 120, 72, 5, 114, 125, 25],⟨areaIndex (1,4,7),true,(124583/500000)⟩⟩,
   .regular ⟨.polynomial 19,[109, 5, 41, 126, 13, 121, 17],⟨areaIndex (1,5,7),true,(286049/1000000)⟩⟩, .regular ⟨.polynomial 22,[128, 114, 110, 7, 126, 22, 78],⟨areaIndex (2,3,7),true,(62643/250000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 32, 103, 34, 15, 115, 36],⟨areaIndex (2,8,9),false,(367217/1000000)⟩⟩, .regular ⟨.polynomial 23,[135, 112, 118, 130, 13, 115, 41],⟨areaIndex (1,4,8),true,(9539/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(9539/31250)⟩, ⟨areaIndex (2,8,9),false,(367217/1000000)⟩, ⟨areaIndex (2,3,7),true,(62643/250000)⟩,
   ⟨areaIndex (1,5,7),true,(286049/1000000)⟩, ⟨areaIndex (1,4,7),true,(124583/500000)⟩, ⟨areaIndex (5,7,8),true,(54877/500000)⟩,
   ⟨areaIndex (4,5,7),true,(141307/1000000)⟩, ⟨areaIndex (3,7,9),true,(269001/1000000)⟩, ⟨areaIndex (2,7,9),true,(57459/500000)⟩,
   ⟨areaIndex (1,7,9),true,(112831/500000)⟩, ⟨areaIndex (1,2,7),true,(24041/125000)⟩, ⟨areaIndex (0,2,5),true,(165293/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[10, 113, 117, 131, 125, 123, 20],⟨areaIndex (1,2,8),true,(407361/1000000)⟩⟩, .regular ⟨.polynomial 25,[118, 127, 126, 45, 0, 106, 34],⟨areaIndex (1,2,7),true,(13473/62500)⟩⟩,
   .regular ⟨.polynomial 28,[19, 119, 46, 113, 124, 7, 44],⟨areaIndex (7,8,9),true,(50313/500000)⟩⟩, .regular ⟨.polynomial 29,[127, 108, 126, 110, 91, 42, 27],⟨areaIndex (2,4,5),true,(47713/250000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 26, 40],⟨areaIndex (1,2,3),true,(47319/200000)⟩⟩, .regular ⟨.polynomial 54,[4, 5, 40],⟨areaIndex (1,2,4),true,(306779/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 37, 40],⟨areaIndex (1,2,5),true,(50043/200000)⟩⟩, .regular ⟨.polynomial 56,[20, 16, 14],⟨areaIndex (1,3,9),true,(248709/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[128, 16, 115],⟨areaIndex (2,4,9),true,(150459/500000)⟩⟩, .regular ⟨.polynomial 34,[34, 126, 14],⟨areaIndex (2,5,8),true,(362647/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 117, 115],⟨areaIndex (4,5,9),true,(327307/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 116, 8],⟨areaIndex (5,8,9),true,(15169/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(15169/50000)⟩, ⟨areaIndex (4,5,9),true,(327307/1000000)⟩, ⟨areaIndex (2,5,8),true,(362647/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(150459/500000)⟩, ⟨areaIndex (1,3,9),true,(248709/1000000)⟩, ⟨areaIndex (1,2,5),true,(50043/200000)⟩,
   ⟨areaIndex (1,2,4),true,(306779/1000000)⟩, ⟨areaIndex (1,2,3),true,(47319/200000)⟩, ⟨areaIndex (2,4,5),true,(47713/250000)⟩,
   ⟨areaIndex (7,8,9),true,(50313/500000)⟩, ⟨areaIndex (1,2,7),true,(13473/62500)⟩, ⟨areaIndex (1,2,8),true,(407361/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 39 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [3, 97] ⟨areaIndex (2,5,9),true,(182507/1000000)⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (2,3,4),false,(202287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[42, 131, 139, 12, 114, 15],⟨areaIndex (2,7,9),false,(27929/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[43, 132, 140, 13, 146, 138, 128],⟨areaIndex (3,5,7),true,(60861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[44, 133, 141, 14, 47, 6],⟨areaIndex (5,7,8),true,(27573/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[115, 130, 48, 146, 12, 140],⟨areaIndex (2,3,8),true,(131913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[116, 131, 49, 147, 12, 4, 14],⟨areaIndex (2,4,8),false,(48699/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[117, 132, 50, 148, 12, 61],⟨areaIndex (2,5,8),false,(20467/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[118, 133, 51, 149, 12, 37],⟨areaIndex (3,8,9),true,(47743/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 98, 140, 3, 32, 36, 160],⟨areaIndex (0,5,8),true,(197501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 99, 141, 4, 15, 153, 150],⟨areaIndex (1,5,8),true,(22959/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 100, 142, 5, 9],⟨areaIndex (2,3,8),false,(214233/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(214233/500000)⟩, ⟨areaIndex (1,5,8),true,(22959/62500)⟩, ⟨areaIndex (0,5,8),true,(197501/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47743/200000)⟩, ⟨areaIndex (2,5,8),false,(20467/40000)⟩, ⟨areaIndex (2,4,8),false,(48699/125000)⟩,
   ⟨areaIndex (2,3,8),true,(131913/500000)⟩, ⟨areaIndex (5,7,8),true,(27573/250000)⟩, ⟨areaIndex (3,5,7),true,(60861/200000)⟩,
   ⟨areaIndex (2,7,9),false,(27929/100000)⟩, ⟨areaIndex (2,3,4),false,(202287/250000)⟩, ⟨areaIndex (2,5,9),true,(182507/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[66, 8, 49, 26, 169, 40, 167],⟨areaIndex (0,1,7),true,(1641/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[67, 138, 15, 7, 128, 127],⟨areaIndex (1,2,8),false,(608017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 134, 143, 146, 67, 52],⟨areaIndex (4,5,7),false,(7991/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[47, 10, 138, 140, 115, 0],⟨areaIndex (4,5,8),false,(6493/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[115, 133, 35, 12, 151, 15],⟨areaIndex (2,5,7),true,(8161/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[116, 134, 36, 13, 116],⟨areaIndex (3,7,9),false,(389591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[117, 18, 9, 143, 128, 22],⟨areaIndex (1,3,8),false,(423381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[118, 19, 10, 144, 118],⟨areaIndex (3,8,9),false,(97629/250000)⟩⟩,
   .regular ⟨.polynomial 0,[143, 29],⟨areaIndex (3,5,9),true,(175119/250000)⟩⟩, .regular ⟨.polynomial 43,[8, 174, 163],⟨areaIndex (0,1,3),true,(1983/6250)⟩⟩,
   .regular ⟨.polynomial 1,[174, 12, 147],⟨areaIndex (0,3,5),true,(383501/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 160, 146],⟨areaIndex (1,3,7),false,(237381/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(237381/1000000)⟩, ⟨areaIndex (0,3,5),true,(383501/1000000)⟩, ⟨areaIndex (0,1,3),true,(1983/6250)⟩,
   ⟨areaIndex (3,5,9),true,(175119/250000)⟩, ⟨areaIndex (3,8,9),false,(97629/250000)⟩, ⟨areaIndex (1,3,8),false,(423381/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(389591/1000000)⟩, ⟨areaIndex (2,5,7),true,(8161/50000)⟩, ⟨areaIndex (4,5,8),false,(6493/40000)⟩,
   ⟨areaIndex (4,5,7),false,(7991/40000)⟩, ⟨areaIndex (1,2,8),false,(608017/1000000)⟩, ⟨areaIndex (0,1,7),true,(1641/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[7, 153, 19],⟨areaIndex (2,5,8),true,(22907/62500)⟩⟩, .regular ⟨.polynomial 57,[20, 142, 34],⟨areaIndex (5,8,9),true,(151959/500000)⟩⟩,
   .regular ⟨.polynomial 9,[181, 161, 3, 31, 136],⟨areaIndex (0,2,5),true,(185079/1000000)⟩⟩, .regular ⟨.polynomial 48,[43, 144, 42, 146, 12],⟨areaIndex (1,7,9),true,(49831/200000)⟩⟩,
   .regular ⟨.polynomial 49,[160, 145, 11, 147, 13],⟨areaIndex (2,7,9),true,(29819/250000)⟩⟩, .regular ⟨.polynomial 12,[89, 146, 25, 148, 14],⟨areaIndex (3,7,9),true,(275583/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[90, 147, 26, 149, 12],⟨areaIndex (4,5,7),true,(70657/500000)⟩⟩, .regular ⟨.polynomial 50,[20, 160, 168, 6, 17],⟨areaIndex (5,7,8),true,(112247/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[150, 37, 33, 43, 16, 144, 77],⟨areaIndex (1,2,4),true,(61527/200000)⟩⟩, .regular ⟨.polynomial 18,[169, 170, 122, 43, 164, 175, 21],⟨areaIndex (1,4,7),true,(5247/20000)⟩⟩,
   .regular ⟨.polynomial 19,[159, 6, 8, 176, 13, 171, 14],⟨areaIndex (1,5,7),true,(9329/31250)⟩⟩, .regular ⟨.polynomial 59,[152, 47, 154, 24, 36, 172, 20],⟨areaIndex (1,8,9),true,(116369/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(116369/250000)⟩, ⟨areaIndex (1,5,7),true,(9329/31250)⟩, ⟨areaIndex (1,4,7),true,(5247/20000)⟩,
   ⟨areaIndex (1,2,4),true,(61527/200000)⟩, ⟨areaIndex (5,7,8),true,(112247/1000000)⟩, ⟨areaIndex (4,5,7),true,(70657/500000)⟩,
   ⟨areaIndex (3,7,9),true,(275583/1000000)⟩, ⟨areaIndex (2,7,9),true,(29819/250000)⟩, ⟨areaIndex (1,7,9),true,(49831/200000)⟩,
   ⟨areaIndex (0,2,5),true,(185079/1000000)⟩, ⟨areaIndex (5,8,9),true,(151959/500000)⟩, ⟨areaIndex (2,5,8),true,(22907/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[179, 167, 161, 3, 177, 44, 34],⟨areaIndex (1,5,8),true,(371447/1000000)⟩⟩, .regular ⟨.polynomial 22,[180, 166, 162, 47, 178, 20, 130],⟨areaIndex (2,3,7),true,(256289/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 30, 155, 32, 17, 167, 34],⟨areaIndex (2,8,9),false,(2883/8000)⟩⟩, .regular ⟨.polynomial 23,[6, 164, 170, 182, 50, 167, 93],⟨areaIndex (1,4,8),true,(62887/200000)⟩⟩,
   .regular ⟨.polynomial 52,[50, 165, 169, 183, 177, 175, 72],⟨areaIndex (1,2,8),true,(20637/50000)⟩⟩, .regular ⟨.polynomial 25,[170, 179, 178, 40, 0, 158, 86],⟨areaIndex (1,2,7),true,(218627/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 171, 41, 165, 176, 10, 96],⟨areaIndex (7,8,9),true,(51023/500000)⟩⟩, .regular ⟨.polynomial 29,[179, 160, 178, 162, 143, 40, 25],⟨areaIndex (2,4,5),true,(98921/500000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 25, 38],⟨areaIndex (1,2,3),true,(50637/200000)⟩⟩, .regular ⟨.polynomial 54,[4, 5, 38],⟨areaIndex (1,2,4),true,(337583/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 9, 38],⟨areaIndex (1,2,5),true,(4258/15625)⟩⟩, .regular ⟨.polynomial 56,[23, 19, 17],⟨areaIndex (1,3,9),true,(287357/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(287357/1000000)⟩, ⟨areaIndex (1,2,5),true,(4258/15625)⟩, ⟨areaIndex (1,2,4),true,(337583/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(50637/200000)⟩, ⟨areaIndex (2,4,5),true,(98921/500000)⟩, ⟨areaIndex (7,8,9),true,(51023/500000)⟩,
   ⟨areaIndex (1,2,7),true,(218627/1000000)⟩, ⟨areaIndex (1,2,8),true,(20637/50000)⟩, ⟨areaIndex (1,4,8),true,(62887/200000)⟩,
   ⟨areaIndex (2,8,9),false,(2883/8000)⟩, ⟨areaIndex (2,3,7),true,(256289/1000000)⟩, ⟨areaIndex (1,5,8),true,(371447/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 60,[11, 12, 93],⟨areaIndex (1,5,9),true,(412019/1000000)⟩⟩, .regular ⟨.polynomial 33,[181, 20, 168],⟨areaIndex (2,4,9),true,(76319/250000)⟩⟩,
   .regular ⟨.polynomial 34,[33, 179, 18],⟨areaIndex (2,5,8),true,(368467/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 170, 168],⟨areaIndex (4,5,9),true,(163657/500000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 169, 9],⟨areaIndex (5,8,9),true,(307293/1000000)⟩⟩, .support 39 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [3, 150] ⟨areaIndex (2,5,9),true,(3703/20000)⟩,
   .regular ⟨.polynomial 42,[10],⟨areaIndex (2,3,4),false,(401079/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[41, 184, 192, 13, 167, 16],⟨areaIndex (2,7,9),false,(10981/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[42, 185, 193, 14, 199, 191, 181],⟨areaIndex (3,5,7),true,(38043/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[43, 186, 194, 15, 20, 6],⟨areaIndex (5,7,8),true,(56587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[168, 183, 21, 199, 13, 193],⟨areaIndex (2,3,8),true,(132759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[169, 184, 22, 200, 13, 4, 15],⟨areaIndex (2,4,8),false,(15207/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(15207/40000)⟩, ⟨areaIndex (2,3,8),true,(132759/500000)⟩, ⟨areaIndex (5,7,8),true,(56587/500000)⟩,
   ⟨areaIndex (3,5,7),true,(38043/125000)⟩, ⟨areaIndex (2,7,9),false,(10981/40000)⟩, ⟨areaIndex (2,3,4),false,(401079/500000)⟩,
   ⟨areaIndex (2,5,9),true,(3703/20000)⟩, ⟨areaIndex (5,8,9),true,(307293/1000000)⟩, ⟨areaIndex (4,5,9),true,(163657/500000)⟩,
   ⟨areaIndex (2,5,8),true,(368467/1000000)⟩, ⟨areaIndex (2,4,9),true,(76319/250000)⟩, ⟨areaIndex (1,5,9),true,(412019/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[170, 185, 23, 201, 13, 114],⟨areaIndex (2,5,8),false,(509403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[171, 186, 24, 202, 13, 40],⟨areaIndex (3,8,9),true,(487/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[172, 187, 25, 203, 13, 161],⟨areaIndex (5,8,9),false,(424049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 152, 194, 4, 36, 40, 214],⟨areaIndex (0,5,8),true,(205711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[9, 153, 195, 5, 17, 207, 204],⟨areaIndex (1,5,8),true,(372291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 154, 196, 6, 10],⟨areaIndex (2,3,8),false,(105369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 9, 49, 28, 223, 44, 221],⟨areaIndex (0,1,7),true,(1667/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[121, 192, 16, 8, 182, 181],⟨areaIndex (1,2,8),false,(151997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[8, 188, 197, 200, 121, 52],⟨areaIndex (4,5,7),false,(195999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[101, 11, 192, 194, 169, 0],⟨areaIndex (4,5,8),false,(161451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[169, 187, 40, 13, 205, 16],⟨areaIndex (2,5,7),true,(164251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[170, 188, 41, 14, 170],⟨areaIndex (3,7,9),false,(24347/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(24347/62500)⟩, ⟨areaIndex (2,5,7),true,(164251/1000000)⟩, ⟨areaIndex (4,5,8),false,(161451/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(195999/1000000)⟩, ⟨areaIndex (1,2,8),false,(151997/250000)⟩, ⟨areaIndex (0,1,7),true,(1667/12500)⟩,
   ⟨areaIndex (2,3,8),false,(105369/250000)⟩, ⟨areaIndex (1,5,8),true,(372291/1000000)⟩, ⟨areaIndex (0,5,8),true,(205711/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(424049/1000000)⟩, ⟨areaIndex (3,8,9),true,(487/2000)⟩, ⟨areaIndex (2,5,8),false,(509403/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[171, 19, 10, 197, 182, 24],⟨areaIndex (1,3,8),false,(103569/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[172, 20, 11, 198, 172],⟨areaIndex (3,8,9),false,(386603/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[197, 31],⟨areaIndex (3,5,9),true,(87737/125000)⟩⟩, .regular ⟨.polynomial 43,[8, 228, 217],⟨areaIndex (0,1,3),true,(998/3125)⟩⟩,
   .regular ⟨.polynomial 1,[228, 12, 201],⟨areaIndex (0,3,5),true,(391711/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 214, 200],⟨areaIndex (1,3,7),false,(57069/250000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 207, 20],⟨areaIndex (2,5,8),true,(14817/40000)⟩⟩, .regular ⟨.polynomial 57,[21, 196, 36],⟨areaIndex (5,8,9),true,(15411/50000)⟩⟩,
   .regular ⟨.polynomial 61,[188, 133, 220, 30, 28],⟨areaIndex (1,2,4),false,(70909/100000)⟩⟩, .regular ⟨.polynomial 9,[236, 216, 4, 34, 191],⟨areaIndex (0,2,5),true,(24613/125000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 199, 47, 201, 13],⟨areaIndex (1,7,9),true,(66533/250000)⟩⟩, .regular ⟨.polynomial 49,[215, 200, 12, 202, 14],⟨areaIndex (2,7,9),true,(122063/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(122063/1000000)⟩, ⟨areaIndex (1,7,9),true,(66533/250000)⟩, ⟨areaIndex (0,2,5),true,(24613/125000)⟩,
   ⟨areaIndex (1,2,4),false,(70909/100000)⟩, ⟨areaIndex (5,8,9),true,(15411/50000)⟩, ⟨areaIndex (2,5,8),true,(14817/40000)⟩,
   ⟨areaIndex (1,3,7),false,(57069/250000)⟩, ⟨areaIndex (0,3,5),true,(391711/1000000)⟩, ⟨areaIndex (0,1,3),true,(998/3125)⟩,
   ⟨areaIndex (3,5,9),true,(87737/125000)⟩, ⟨areaIndex (3,8,9),false,(386603/1000000)⟩, ⟨areaIndex (1,3,8),false,(103569/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[144, 201, 27, 203, 15],⟨areaIndex (3,7,9),true,(280911/1000000)⟩⟩, .regular ⟨.polynomial 12,[145, 202, 28, 204, 13],⟨areaIndex (4,5,7),true,(141337/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 215, 223, 7, 18],⟨areaIndex (5,7,8),true,(14201/125000)⟩⟩, .regular ⟨.polynomial 62,[228, 209, 47, 212, 180],⟨areaIndex (3,4,8),true,(12767/125000)⟩⟩,
   .regular ⟨.polynomial 18,[224, 225, 0, 46, 219, 230, 22],⟨areaIndex (1,4,7),true,(10707/40000)⟩⟩, .regular ⟨.polynomial 19,[214, 6, 9, 231, 14, 226, 15],⟨areaIndex (1,5,7),true,(30701/100000)⟩⟩,
   .regular ⟨.polynomial 59,[207, 50, 209, 25, 38, 227, 21],⟨areaIndex (1,8,9),true,(240577/500000)⟩⟩, .regular ⟨.polynomial 21,[234, 222, 216, 45, 232, 47, 36],⟨areaIndex (1,5,8),true,(95147/250000)⟩⟩,
   .regular ⟨.polynomial 22,[235, 221, 217, 50, 233, 21, 185],⟨areaIndex (2,3,7),true,(64337/250000)⟩⟩, .regular ⟨.polynomial 51,[21, 32, 210, 34, 18, 222, 36],⟨areaIndex (2,8,9),false,(71281/200000)⟩⟩,
   .regular ⟨.polynomial 23,[48, 219, 225, 237, 53, 222, 148],⟨areaIndex (1,4,8),true,(159029/500000)⟩⟩, .regular ⟨.polynomial 52,[53, 220, 224, 238, 232, 230, 127],⟨areaIndex (1,2,8),true,(51681/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(51681/125000)⟩, ⟨areaIndex (1,4,8),true,(159029/500000)⟩, ⟨areaIndex (2,8,9),false,(71281/200000)⟩,
   ⟨areaIndex (2,3,7),true,(64337/250000)⟩, ⟨areaIndex (1,5,8),true,(95147/250000)⟩, ⟨areaIndex (1,8,9),true,(240577/500000)⟩,
   ⟨areaIndex (1,5,7),true,(30701/100000)⟩, ⟨areaIndex (1,4,7),true,(10707/40000)⟩, ⟨areaIndex (3,4,8),true,(12767/125000)⟩,
   ⟨areaIndex (5,7,8),true,(14201/125000)⟩, ⟨areaIndex (4,5,7),true,(141337/1000000)⟩, ⟨areaIndex (3,7,9),true,(280911/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 63,[213, 8, 215, 221, 44, 219, 27],⟨areaIndex (3,8,9),true,(123949/500000)⟩⟩, .regular ⟨.polynomial 25,[226, 48, 234, 43, 1, 214, 34],⟨areaIndex (1,2,7),true,(110821/500000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 227, 44, 221, 232, 11, 152],⟨areaIndex (7,8,9),true,(51301/500000)⟩⟩, .regular ⟨.polynomial 29,[235, 216, 234, 218, 199, 43, 27],⟨areaIndex (2,4,5),true,(40101/200000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 27, 41],⟨areaIndex (1,2,3),true,(26469/100000)⟩⟩, .regular ⟨.polynomial 54,[5, 6, 41],⟨areaIndex (1,2,4),true,(351331/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 10, 41],⟨areaIndex (1,2,5),true,(284633/1000000)⟩⟩, .regular ⟨.polynomial 56,[25, 20, 18],⟨areaIndex (1,3,9),true,(318767/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 13, 41],⟨areaIndex (1,5,9),true,(437693/1000000)⟩⟩, .regular ⟨.polynomial 33,[237, 21, 224],⟨areaIndex (2,4,9),true,(308063/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 235, 19],⟨areaIndex (2,5,8),true,(370859/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 230, 227],⟨areaIndex (3,4,7),true,(36017/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36017/125000)⟩, ⟨areaIndex (2,5,8),true,(370859/1000000)⟩, ⟨areaIndex (2,4,9),true,(308063/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(437693/1000000)⟩, ⟨areaIndex (1,3,9),true,(318767/1000000)⟩, ⟨areaIndex (1,2,5),true,(284633/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(351331/1000000)⟩, ⟨areaIndex (1,2,3),true,(26469/100000)⟩, ⟨areaIndex (2,4,5),true,(40101/200000)⟩,
   ⟨areaIndex (7,8,9),true,(51301/500000)⟩, ⟨areaIndex (1,2,7),true,(110821/500000)⟩, ⟨areaIndex (3,8,9),true,(123949/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[22, 227, 225],⟨areaIndex (4,5,9),true,(327337/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 226, 10],⟨areaIndex (5,8,9),true,(30921/100000)⟩⟩,
   .support 39 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [4, 207] ⟨areaIndex (2,5,9),true,(186841/1000000)⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (2,3,4),false,(159899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[44, 241, 249, 14, 224, 18],⟨areaIndex (2,7,9),false,(54353/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[45, 242, 250, 15, 256, 248, 238],⟨areaIndex (3,5,7),true,(152177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[46, 243, 251, 16, 22, 7],⟨areaIndex (5,7,8),true,(114943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[225, 240, 23, 256, 14, 250],⟨areaIndex (2,3,8),true,(26669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[226, 241, 24, 257, 14, 4, 16],⟨areaIndex (2,4,8),false,(188191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[227, 242, 25, 258, 14, 171],⟨areaIndex (2,5,8),false,(508167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[228, 243, 26, 259, 13, 217],⟨areaIndex (5,8,9),false,(52679/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, true⟩,[229, 244, 27, 260, 36, 47, 236],⟨areaIndex (7,8,9),false,(175149/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(175149/1000000)⟩, ⟨areaIndex (5,8,9),false,(52679/125000)⟩, ⟨areaIndex (2,5,8),false,(508167/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(188191/500000)⟩, ⟨areaIndex (2,3,8),true,(26669/100000)⟩, ⟨areaIndex (5,7,8),true,(114943/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(152177/500000)⟩, ⟨areaIndex (2,7,9),false,(54353/200000)⟩, ⟨areaIndex (2,3,4),false,(159899/200000)⟩,
   ⟨areaIndex (2,5,9),true,(186841/1000000)⟩, ⟨areaIndex (5,8,9),true,(30921/100000)⟩, ⟨areaIndex (4,5,9),true,(327337/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 32, 251, 4, 38, 43, 271],⟨areaIndex (0,5,8),true,(42103/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 33, 252, 5, 236, 40],⟨areaIndex (1,2,8),false,(303301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 34, 253, 6, 10],⟨areaIndex (2,3,8),false,(418359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 9, 52, 30, 280, 47, 278],⟨areaIndex (0,1,7),true,(16749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 244, 253, 256, 177, 54],⟨areaIndex (4,5,7),false,(7787/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[157, 10, 248, 250, 225, 0],⟨areaIndex (4,5,8),false,(20143/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[225, 243, 41, 12, 261, 15],⟨areaIndex (2,5,7),true,(41227/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[226, 244, 42, 13, 226],⟨areaIndex (3,7,9),false,(194771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[227, 18, 31, 253, 238, 24],⟨areaIndex (1,3,8),false,(408341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[228, 19, 32, 254, 228],⟨areaIndex (3,8,9),false,(192343/500000)⟩⟩,
   .regular ⟨.polynomial 0,[253, 31],⟨areaIndex (3,5,9),true,(175613/250000)⟩⟩, .regular ⟨.polynomial 43,[7, 284, 273],⟨areaIndex (0,1,3),true,(39999/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(39999/125000)⟩, ⟨areaIndex (3,5,9),true,(175613/250000)⟩, ⟨areaIndex (3,8,9),false,(192343/500000)⟩,
   ⟨areaIndex (1,3,8),false,(408341/1000000)⟩, ⟨areaIndex (3,7,9),false,(194771/500000)⟩, ⟨areaIndex (2,5,7),true,(41227/250000)⟩,
   ⟨areaIndex (4,5,8),false,(20143/125000)⟩, ⟨areaIndex (4,5,7),false,(7787/40000)⟩, ⟨areaIndex (0,1,7),true,(16749/125000)⟩,
   ⟨areaIndex (2,3,8),false,(418359/1000000)⟩, ⟨areaIndex (1,2,8),false,(303301/500000)⟩, ⟨areaIndex (0,5,8),true,(42103/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 1,[284, 11, 257],⟨areaIndex (0,3,5),true,(79303/200000)⟩⟩, .regular ⟨.polynomial 45,[4, 270, 256],⟨areaIndex (1,3,7),false,(222341/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 263, 19],⟨areaIndex (2,5,8),true,(372851/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 252, 36],⟨areaIndex (5,8,9),true,(62109/200000)⟩⟩,
   .regular ⟨.polynomial 61,[244, 189, 276, 30, 27],⟨areaIndex (1,2,4),false,(141597/200000)⟩⟩, .regular ⟨.polynomial 9,[292, 272, 4, 34, 247],⟨areaIndex (0,2,5),true,(203607/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 255, 48, 257, 13],⟨areaIndex (1,7,9),true,(137269/500000)⟩⟩, .regular ⟨.polynomial 49,[271, 256, 12, 258, 14],⟨areaIndex (2,7,9),true,(123207/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 257, 26, 259, 15],⟨areaIndex (3,7,9),true,(283043/1000000)⟩⟩, .regular ⟨.polynomial 12,[33, 258, 27, 260, 13],⟨areaIndex (4,5,7),true,(35363/250000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 271, 279, 7, 20],⟨areaIndex (5,7,8),true,(14439/125000)⟩⟩, .regular ⟨.polynomial 62,[284, 265, 48, 268, 236],⟨areaIndex (3,4,8),true,(2569/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(2569/25000)⟩, ⟨areaIndex (5,7,8),true,(14439/125000)⟩, ⟨areaIndex (4,5,7),true,(35363/250000)⟩,
   ⟨areaIndex (3,7,9),true,(283043/1000000)⟩, ⟨areaIndex (2,7,9),true,(123207/1000000)⟩, ⟨areaIndex (1,7,9),true,(137269/500000)⟩,
   ⟨areaIndex (0,2,5),true,(203607/1000000)⟩, ⟨areaIndex (1,2,4),false,(141597/200000)⟩, ⟨areaIndex (5,8,9),true,(62109/200000)⟩,
   ⟨areaIndex (2,5,8),true,(372851/1000000)⟩, ⟨areaIndex (1,3,7),false,(222341/1000000)⟩, ⟨areaIndex (0,3,5),true,(79303/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 13,[289, 35, 39, 38, 252],⟨areaIndex (2,5,9),true,(187369/1000000)⟩⟩, .regular ⟨.polynomial 18,[281, 282, 1, 47, 276, 287, 22],⟨areaIndex (1,4,7),true,(16921/62500)⟩⟩,
   .regular ⟨.polynomial 19,[271, 7, 10, 288, 15, 283, 16],⟨areaIndex (1,5,7),true,(77817/250000)⟩⟩, .regular ⟨.polynomial 59,[264, 52, 266, 55, 38, 284, 22],⟨areaIndex (1,8,9),true,(490131/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[291, 279, 273, 46, 289, 48, 36],⟨areaIndex (1,5,8),true,(6006/15625)⟩⟩, .regular ⟨.polynomial 22,[292, 278, 274, 51, 290, 22, 242],⟨areaIndex (2,3,7),true,(129103/500000)⟩⟩,
   .regular ⟨.polynomial 23,[48, 275, 281, 293, 54, 278, 204],⟨areaIndex (1,4,8),true,(15977/50000)⟩⟩, .regular ⟨.polynomial 52,[53, 276, 280, 294, 288, 286, 183],⟨areaIndex (1,2,8),true,(207073/500000)⟩⟩,
   .regular ⟨.polynomial 63,[269, 8, 271, 277, 43, 275, 27],⟨areaIndex (3,8,9),true,(249893/1000000)⟩⟩, .regular ⟨.polynomial 25,[282, 48, 290, 8, 1, 270, 34],⟨areaIndex (1,2,7),true,(14333/62500)⟩⟩,
   .regular ⟨.polynomial 28,[23, 283, 9, 277, 288, 11, 208],⟨areaIndex (7,8,9),true,(51541/500000)⟩⟩, .regular ⟨.polynomial 29,[291, 272, 290, 274, 255, 42, 27],⟨areaIndex (2,4,5),true,(101021/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(101021/500000)⟩, ⟨areaIndex (7,8,9),true,(51541/500000)⟩, ⟨areaIndex (1,2,7),true,(14333/62500)⟩,
   ⟨areaIndex (3,8,9),true,(249893/1000000)⟩, ⟨areaIndex (1,2,8),true,(207073/500000)⟩, ⟨areaIndex (1,4,8),true,(15977/50000)⟩,
   ⟨areaIndex (2,3,7),true,(129103/500000)⟩, ⟨areaIndex (1,5,8),true,(6006/15625)⟩, ⟨areaIndex (1,8,9),true,(490131/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(77817/250000)⟩, ⟨areaIndex (1,4,7),true,(16921/62500)⟩, ⟨areaIndex (2,5,9),true,(187369/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[4, 27, 40],⟨areaIndex (1,2,3),true,(54499/200000)⟩⟩, .regular ⟨.polynomial 54,[5, 6, 40],⟨areaIndex (1,2,4),true,(44663/125000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 9, 40],⟨areaIndex (1,2,5),true,(290363/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 296, 288],⟨areaIndex (1,2,8),true,(12979/31250)⟩⟩,
   .regular ⟨.polynomial 56,[26, 21, 19],⟨areaIndex (1,3,9),true,(8381/25000)⟩⟩, .regular ⟨.polynomial 60,[12, 13, 42],⟨areaIndex (1,5,9),true,(453083/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[294, 22, 281],⟨areaIndex (2,4,9),true,(309207/1000000)⟩⟩, .regular ⟨.polynomial 34,[36, 292, 20],⟨areaIndex (2,5,8),true,(18671/50000)⟩⟩,
   .regular ⟨.polynomial 64,[293, 51, 44],⟨areaIndex (2,8,9),false,(176957/500000)⟩⟩, .regular ⟨.polynomial 35,[21, 288, 285],⟨areaIndex (3,4,7),true,(7219/25000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 285, 283],⟨areaIndex (4,5,9),true,(81863/250000)⟩⟩, .regular ⟨.polynomial 38,[24, 284, 12],⟨areaIndex (5,8,9),true,(155797/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(155797/500000)⟩, ⟨areaIndex (4,5,9),true,(81863/250000)⟩, ⟨areaIndex (3,4,7),true,(7219/25000)⟩,
   ⟨areaIndex (2,8,9),false,(176957/500000)⟩, ⟨areaIndex (2,5,8),true,(18671/50000)⟩, ⟨areaIndex (2,4,9),true,(309207/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(453083/1000000)⟩, ⟨areaIndex (1,3,9),true,(8381/25000)⟩, ⟨areaIndex (1,2,8),true,(12979/31250)⟩,
   ⟨areaIndex (1,2,5),true,(290363/1000000)⟩, ⟨areaIndex (1,2,4),true,(44663/125000)⟩, ⟨areaIndex (1,2,3),true,(54499/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 39 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [5, 265] ⟨areaIndex (2,5,9),true,(93767/500000)⟩, .regular ⟨.polynomial 42,[13],⟨areaIndex (2,3,4),false,(398979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[48, 299, 307, 16, 282, 5],⟨areaIndex (2,7,9),false,(67461/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[49, 300, 308, 17, 314, 306, 296],⟨areaIndex (3,5,7),true,(304837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[50, 301, 309, 18, 23, 8],⟨areaIndex (5,7,8),true,(116181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[283, 298, 24, 314, 16, 308],⟨areaIndex (2,3,8),true,(133743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[284, 299, 25, 315, 16, 4, 18],⟨areaIndex (2,4,8),false,(374393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[285, 300, 26, 316, 16, 229],⟨areaIndex (2,5,8),false,(507583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[286, 301, 27, 317, 14, 275],⟨areaIndex (5,8,9),false,(419863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, true⟩,[287, 302, 28, 318, 38, 49, 294],⟨areaIndex (7,8,9),false,(87143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 34, 309, 4, 40, 45, 329],⟨areaIndex (0,5,8),true,(42673/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 35, 310, 5, 294, 42],⟨areaIndex (1,2,8),false,(302637/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(302637/500000)⟩, ⟨areaIndex (0,5,8),true,(42673/200000)⟩, ⟨areaIndex (7,8,9),false,(87143/500000)⟩,
   ⟨areaIndex (5,8,9),false,(419863/1000000)⟩, ⟨areaIndex (2,5,8),false,(507583/1000000)⟩, ⟨areaIndex (2,4,8),false,(374393/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(133743/500000)⟩, ⟨areaIndex (5,7,8),true,(116181/1000000)⟩, ⟨areaIndex (3,5,7),true,(304837/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(67461/250000)⟩, ⟨areaIndex (2,3,4),false,(398979/500000)⟩, ⟨areaIndex (2,5,9),true,(93767/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 36, 311, 6, 10],⟨areaIndex (2,3,8),false,(208099/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[235, 9, 54, 31, 338, 49, 336],⟨areaIndex (0,1,7),true,(13427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 302, 311, 314, 235, 56],⟨areaIndex (4,5,7),false,(194007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[215, 10, 306, 308, 283, 0],⟨areaIndex (4,5,8),false,(16099/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[283, 301, 43, 12, 319, 15],⟨areaIndex (2,5,7),true,(165291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[284, 302, 44, 13, 284],⟨areaIndex (3,7,9),false,(389059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[285, 18, 33, 311, 296, 25],⟨areaIndex (1,3,8),false,(40363/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[286, 19, 34, 312, 286],⟨areaIndex (3,8,9),false,(191151/500000)⟩⟩,
   .regular ⟨.polynomial 0,[311, 33],⟨areaIndex (3,5,9),true,(175733/250000)⟩⟩, .regular ⟨.polynomial 43,[7, 342, 331],⟨areaIndex (0,1,3),true,(32027/100000)⟩⟩,
   .regular ⟨.polynomial 1,[342, 11, 315],⟨areaIndex (0,3,5),true,(79873/200000)⟩⟩, .regular ⟨.polynomial 45,[4, 328, 314],⟨areaIndex (1,3,7),false,(21763/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(21763/100000)⟩, ⟨areaIndex (0,3,5),true,(79873/200000)⟩, ⟨areaIndex (0,1,3),true,(32027/100000)⟩,
   ⟨areaIndex (3,5,9),true,(175733/250000)⟩, ⟨areaIndex (3,8,9),false,(191151/500000)⟩, ⟨areaIndex (1,3,8),false,(40363/100000)⟩,
   ⟨areaIndex (3,7,9),false,(389059/1000000)⟩, ⟨areaIndex (2,5,7),true,(165291/1000000)⟩, ⟨areaIndex (4,5,8),false,(16099/100000)⟩,
   ⟨areaIndex (4,5,7),false,(194007/1000000)⟩, ⟨areaIndex (0,1,7),true,(13427/100000)⟩, ⟨areaIndex (2,3,8),false,(208099/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 46,[7, 321, 19],⟨areaIndex (2,5,8),true,(46809/125000)⟩⟩, .regular ⟨.polynomial 57,[20, 310, 38],⟨areaIndex (5,8,9),true,(312263/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[302, 247, 334, 31, 27],⟨areaIndex (1,2,4),false,(88413/125000)⟩⟩, .regular ⟨.polynomial 9,[350, 330, 4, 36, 305],⟨areaIndex (0,2,5),true,(51751/250000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 313, 49, 315, 13],⟨areaIndex (1,7,9),true,(278991/1000000)⟩⟩, .regular ⟨.polynomial 49,[329, 314, 12, 316, 14],⟨areaIndex (2,7,9),true,(24763/200000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 315, 26, 317, 15],⟨areaIndex (3,7,9),true,(284549/1000000)⟩⟩, .regular ⟨.polynomial 12,[33, 316, 27, 318, 13],⟨areaIndex (4,5,7),true,(35473/250000)⟩⟩,
   .regular ⟨.polynomial 50,[51, 329, 337, 7, 20],⟨areaIndex (5,7,8),true,(116597/1000000)⟩⟩, .regular ⟨.polynomial 62,[342, 323, 50, 326, 294],⟨areaIndex (3,4,8),true,(20603/200000)⟩⟩,
   .regular ⟨.polynomial 13,[347, 35, 40, 39, 310],⟨areaIndex (2,5,9),true,(193343/1000000)⟩⟩, .regular ⟨.polynomial 18,[339, 340, 1, 49, 334, 345, 22],⟨areaIndex (1,4,7),true,(13709/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(13709/50000)⟩, ⟨areaIndex (2,5,9),true,(193343/1000000)⟩, ⟨areaIndex (3,4,8),true,(20603/200000)⟩,
   ⟨areaIndex (5,7,8),true,(116597/1000000)⟩, ⟨areaIndex (4,5,7),true,(35473/250000)⟩, ⟨areaIndex (3,7,9),true,(284549/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24763/200000)⟩, ⟨areaIndex (1,7,9),true,(278991/1000000)⟩, ⟨areaIndex (0,2,5),true,(51751/250000)⟩,
   ⟨areaIndex (1,2,4),false,(88413/125000)⟩, ⟨areaIndex (5,8,9),true,(312263/1000000)⟩, ⟨areaIndex (2,5,8),true,(46809/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 19,[329, 7, 10, 346, 15, 341, 16],⟨areaIndex (1,5,7),true,(314827/1000000)⟩⟩, .regular ⟨.polynomial 59,[322, 54, 324, 56, 38, 342, 22],⟨areaIndex (1,8,9),true,(123601/250000)⟩⟩,
   .regular ⟨.polynomial 21,[349, 337, 331, 48, 347, 50, 36],⟨areaIndex (1,5,8),true,(193179/500000)⟩⟩, .regular ⟨.polynomial 22,[350, 336, 332, 53, 348, 22, 300],⟨areaIndex (2,3,7),true,(259727/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[50, 333, 339, 351, 48, 336, 262],⟨areaIndex (1,4,8),true,(64069/200000)⟩⟩, .regular ⟨.polynomial 52,[55, 334, 338, 352, 346, 344, 241],⟨areaIndex (1,2,8),true,(16637/40000)⟩⟩,
   .regular ⟨.polynomial 63,[327, 8, 329, 335, 43, 333, 27],⟨areaIndex (3,8,9),true,(250931/1000000)⟩⟩, .regular ⟨.polynomial 25,[340, 49, 348, 8, 1, 328, 34],⟨areaIndex (1,2,7),true,(235311/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 341, 9, 335, 346, 11, 266],⟨areaIndex (7,8,9),true,(20771/200000)⟩⟩, .regular ⟨.polynomial 29,[349, 330, 348, 332, 313, 42, 27],⟨areaIndex (2,4,5),true,(1271/6250)⟩⟩,
   .regular ⟨.polynomial 53,[4, 27, 40],⟨areaIndex (1,2,3),true,(279781/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 6, 40],⟨areaIndex (1,2,4),true,(361877/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(361877/1000000)⟩, ⟨areaIndex (1,2,3),true,(279781/1000000)⟩, ⟨areaIndex (2,4,5),true,(1271/6250)⟩,
   ⟨areaIndex (7,8,9),true,(20771/200000)⟩, ⟨areaIndex (1,2,7),true,(235311/1000000)⟩, ⟨areaIndex (3,8,9),true,(250931/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(16637/40000)⟩, ⟨areaIndex (1,4,8),true,(64069/200000)⟩, ⟨areaIndex (2,3,7),true,(259727/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(193179/500000)⟩, ⟨areaIndex (1,8,9),true,(123601/250000)⟩, ⟨areaIndex (1,5,7),true,(314827/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 55,[6, 9, 40],⟨areaIndex (1,2,5),true,(2947/10000)⟩⟩, .regular ⟨.polynomial 32,[5, 354, 346],⟨areaIndex (1,2,8),true,(421311/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 21, 19],⟨areaIndex (1,3,9),true,(34591/100000)⟩⟩, .regular ⟨.polynomial 60,[12, 13, 42],⟨areaIndex (1,5,9),true,(460899/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[352, 22, 339],⟨areaIndex (2,4,9),true,(61963/200000)⟩⟩, .regular ⟨.polynomial 34,[36, 350, 20],⟨areaIndex (2,5,8),true,(46861/125000)⟩⟩,
   .regular ⟨.polynomial 64,[351, 51, 44],⟨areaIndex (2,8,9),false,(35113/100000)⟩⟩, .regular ⟨.polynomial 35,[21, 346, 343],⟨areaIndex (3,4,7),true,(57803/200000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 343, 341],⟨areaIndex (4,5,9),true,(81973/250000)⟩⟩, .regular ⟨.polynomial 38,[24, 342, 12],⟨areaIndex (5,8,9),true,(78363/250000)⟩⟩,
   .regular ⟨.polynomial 42,[12],⟨areaIndex (2,3,4),false,(4979/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[47, 356, 364, 15, 339, 4],⟨areaIndex (2,7,9),false,(66933/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(66933/250000)⟩, ⟨areaIndex (2,3,4),false,(4979/6250)⟩, ⟨areaIndex (5,8,9),true,(78363/250000)⟩,
   ⟨areaIndex (4,5,9),true,(81973/250000)⟩, ⟨areaIndex (3,4,7),true,(57803/200000)⟩, ⟨areaIndex (2,8,9),false,(35113/100000)⟩,
   ⟨areaIndex (2,5,8),true,(46861/125000)⟩, ⟨areaIndex (2,4,9),true,(61963/200000)⟩, ⟨areaIndex (1,5,9),true,(460899/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(34591/100000)⟩, ⟨areaIndex (1,2,8),true,(421311/1000000)⟩, ⟨areaIndex (1,2,5),true,(2947/10000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[48, 357, 365, 16, 371, 363, 353],⟨areaIndex (3,5,7),true,(152651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[49, 358, 366, 17, 22, 7],⟨areaIndex (5,7,8),true,(23393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[340, 355, 23, 371, 15, 365],⟨areaIndex (2,3,8),true,(268229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[341, 356, 24, 372, 15, 4, 17],⟨areaIndex (2,4,8),false,(372743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[342, 357, 25, 373, 15, 286],⟨areaIndex (2,5,8),false,(507141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[343, 358, 26, 374, 13, 332],⟨areaIndex (5,8,9),false,(209533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, true⟩,[344, 359, 27, 375, 37, 48, 351],⟨areaIndex (7,8,9),false,(86773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 33, 366, 4, 39, 44, 386],⟨areaIndex (0,5,8),true,(215037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 34, 367, 5, 351, 41],⟨areaIndex (1,2,8),false,(604523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 35, 368, 6, 10],⟨areaIndex (2,3,8),false,(3317/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[292, 9, 53, 30, 395, 48, 393],⟨areaIndex (0,1,7),true,(134417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 359, 368, 371, 292, 55],⟨areaIndex (4,5,7),false,(193473/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(193473/1000000)⟩, ⟨areaIndex (0,1,7),true,(134417/1000000)⟩, ⟨areaIndex (2,3,8),false,(3317/8000)⟩,
   ⟨areaIndex (1,2,8),false,(604523/1000000)⟩, ⟨areaIndex (0,5,8),true,(215037/1000000)⟩, ⟨areaIndex (7,8,9),false,(86773/500000)⟩,
   ⟨areaIndex (5,8,9),false,(209533/500000)⟩, ⟨areaIndex (2,5,8),false,(507141/1000000)⟩, ⟨areaIndex (2,4,8),false,(372743/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(268229/1000000)⟩, ⟨areaIndex (5,7,8),true,(23393/200000)⟩, ⟨areaIndex (3,5,7),true,(152651/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[272, 10, 363, 365, 340, 0],⟨areaIndex (4,5,8),false,(80433/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[340, 358, 42, 12, 376, 38],⟨areaIndex (2,5,7),true,(33531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[341, 359, 43, 13, 341],⟨areaIndex (3,7,9),false,(194297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[342, 17, 32, 368, 353, 24],⟨areaIndex (1,3,8),false,(80043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[343, 18, 33, 369, 343],⟨areaIndex (3,8,9),false,(95111/250000)⟩⟩, .regular ⟨.polynomial 0,[368, 32],⟨areaIndex (3,5,9),true,(140741/200000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 399, 388],⟨areaIndex (0,1,3),true,(320417/1000000)⟩⟩, .regular ⟨.polynomial 1,[399, 11, 372],⟨areaIndex (0,3,5),true,(401037/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 385, 371],⟨areaIndex (1,3,7),false,(42843/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 378, 19],⟨areaIndex (2,5,8),true,(18881/50000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 367, 37],⟨areaIndex (5,8,9),true,(15691/50000)⟩⟩, .regular ⟨.polynomial 61,[359, 304, 391, 30, 26],⟨areaIndex (1,2,4),false,(5649/8000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(5649/8000)⟩, ⟨areaIndex (5,8,9),true,(15691/50000)⟩, ⟨areaIndex (2,5,8),true,(18881/50000)⟩,
   ⟨areaIndex (1,3,7),false,(42843/200000)⟩, ⟨areaIndex (0,3,5),true,(401037/1000000)⟩, ⟨areaIndex (0,1,3),true,(320417/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(140741/200000)⟩, ⟨areaIndex (3,8,9),false,(95111/250000)⟩, ⟨areaIndex (1,3,8),false,(80043/200000)⟩,
   ⟨areaIndex (3,7,9),false,(194297/500000)⟩, ⟨areaIndex (2,5,7),true,(33531/200000)⟩, ⟨areaIndex (4,5,8),false,(80433/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 9,[407, 387, 4, 35, 362],⟨areaIndex (0,2,5),true,(209443/1000000)⟩⟩, .regular ⟨.polynomial 48,[49, 370, 48, 372, 13],⟨areaIndex (1,7,9),true,(35391/125000)⟩⟩,
   .regular ⟨.polynomial 49,[386, 371, 12, 373, 14],⟨areaIndex (2,7,9),true,(125293/1000000)⟩⟩, .regular ⟨.polynomial 12,[31, 372, 26, 374, 15],⟨areaIndex (3,7,9),true,(3571/12500)⟩⟩,
   .regular ⟨.polynomial 12,[32, 373, 27, 375, 13],⟨areaIndex (4,5,7),true,(71117/500000)⟩⟩, .regular ⟨.polynomial 50,[50, 386, 394, 7, 20],⟨areaIndex (5,7,8),true,(11753/100000)⟩⟩,
   .regular ⟨.polynomial 62,[399, 380, 49, 383, 351],⟨areaIndex (3,4,8),true,(51577/500000)⟩⟩, .regular ⟨.polynomial 13,[404, 34, 39, 38, 367],⟨areaIndex (2,5,9),true,(196447/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[396, 397, 1, 48, 391, 402, 22],⟨areaIndex (1,4,7),true,(55357/200000)⟩⟩, .regular ⟨.polynomial 19,[386, 7, 10, 403, 15, 398, 16],⟨areaIndex (1,5,7),true,(158973/500000)⟩⟩,
   .regular ⟨.polynomial 59,[379, 53, 381, 55, 37, 399, 22],⟨areaIndex (1,8,9),true,(124329/250000)⟩⟩, .regular ⟨.polynomial 21,[406, 394, 388, 47, 404, 49, 36],⟨areaIndex (1,5,8),true,(48499/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(48499/125000)⟩, ⟨areaIndex (1,8,9),true,(124329/250000)⟩, ⟨areaIndex (1,5,7),true,(158973/500000)⟩,
   ⟨areaIndex (1,4,7),true,(55357/200000)⟩, ⟨areaIndex (2,5,9),true,(196447/1000000)⟩, ⟨areaIndex (3,4,8),true,(51577/500000)⟩,
   ⟨areaIndex (5,7,8),true,(11753/100000)⟩, ⟨areaIndex (4,5,7),true,(71117/500000)⟩, ⟨areaIndex (3,7,9),true,(3571/12500)⟩,
   ⟨areaIndex (2,7,9),true,(125293/1000000)⟩, ⟨areaIndex (1,7,9),true,(35391/125000)⟩, ⟨areaIndex (0,2,5),true,(209443/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[407, 393, 389, 52, 405, 22, 357],⟨areaIndex (2,3,7),true,(261977/1000000)⟩⟩, .regular ⟨.polynomial 23,[49, 390, 396, 408, 47, 393, 319],⟨areaIndex (1,4,8),true,(321427/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[383, 7, 385, 391, 41, 389, 26],⟨areaIndex (3,8,9),true,(125951/500000)⟩⟩, .regular ⟨.polynomial 25,[396, 47, 404, 7, 49, 384, 33],⟨areaIndex (1,2,7),true,(239377/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 397, 8, 391, 402, 10, 322],⟨areaIndex (7,8,9),true,(26087/250000)⟩⟩, .regular ⟨.polynomial 29,[405, 386, 404, 388, 369, 41, 26],⟨areaIndex (2,4,5),true,(102389/500000)⟩⟩,
   .regular ⟨.polynomial 53,[52, 26, 39],⟨areaIndex (1,2,3),true,(11573/40000)⟩⟩, .regular ⟨.polynomial 54,[53, 5, 39],⟨areaIndex (1,2,4),true,(73999/200000)⟩⟩,
   .regular ⟨.polynomial 55,[54, 8, 39],⟨areaIndex (1,2,5),true,(151081/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 410, 402],⟨areaIndex (1,2,8),true,(425377/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 20, 18],⟨areaIndex (1,3,9),true,(354593/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 12, 41],⟨areaIndex (1,5,9),true,(233121/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(233121/500000)⟩, ⟨areaIndex (1,3,9),true,(354593/1000000)⟩, ⟨areaIndex (1,2,8),true,(425377/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(151081/500000)⟩, ⟨areaIndex (1,2,4),true,(73999/200000)⟩, ⟨areaIndex (1,2,3),true,(11573/40000)⟩,
   ⟨areaIndex (2,4,5),true,(102389/500000)⟩, ⟨areaIndex (7,8,9),true,(26087/250000)⟩, ⟨areaIndex (1,2,7),true,(239377/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(125951/500000)⟩, ⟨areaIndex (1,4,8),true,(321427/1000000)⟩, ⟨areaIndex (2,3,7),true,(261977/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[408, 21, 395],⟨areaIndex (2,4,9),true,(311293/1000000)⟩⟩, .regular ⟨.polynomial 34,[35, 406, 19],⟨areaIndex (2,5,8),true,(75637/200000)⟩⟩,
   .regular ⟨.polynomial 64,[407, 50, 43],⟨areaIndex (2,8,9),false,(174139/500000)⟩⟩, .regular ⟨.polynomial 35,[20, 402, 399],⟨areaIndex (3,4,7),true,(144577/500000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 399, 397],⟨areaIndex (4,5,9),true,(164117/500000)⟩⟩, .regular ⟨.polynomial 38,[23, 398, 12],⟨areaIndex (5,8,9),true,(157439/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12],⟨areaIndex (2,3,4),false,(397611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[46, 412, 420, 15, 395, 4],⟨areaIndex (2,7,9),false,(265653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[47, 413, 421, 16, 427, 419, 409],⟨areaIndex (3,5,7),true,(152783/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[48, 414, 422, 17, 21, 7],⟨areaIndex (5,7,8),true,(29467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[396, 411, 22, 427, 15, 421],⟨areaIndex (2,3,8),true,(269201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[397, 412, 23, 428, 15, 4, 17],⟨areaIndex (2,4,8),false,(185321/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(185321/500000)⟩, ⟨areaIndex (2,3,8),true,(269201/1000000)⟩, ⟨areaIndex (5,7,8),true,(29467/250000)⟩,
   ⟨areaIndex (3,5,7),true,(152783/500000)⟩, ⟨areaIndex (2,7,9),false,(265653/1000000)⟩, ⟨areaIndex (2,3,4),false,(397611/500000)⟩,
   ⟨areaIndex (5,8,9),true,(157439/500000)⟩, ⟨areaIndex (4,5,9),true,(164117/500000)⟩, ⟨areaIndex (3,4,7),true,(144577/500000)⟩,
   ⟨areaIndex (2,8,9),false,(174139/500000)⟩, ⟨areaIndex (2,5,8),true,(75637/200000)⟩, ⟨areaIndex (2,4,9),true,(311293/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[398, 413, 24, 429, 15, 342],⟨areaIndex (2,5,8),false,(25319/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[399, 414, 25, 430, 13, 388],⟨areaIndex (5,8,9),false,(418521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, true⟩,[400, 415, 26, 431, 36, 47, 407],⟨areaIndex (7,8,9),false,(172849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 32, 422, 4, 38, 43, 442],⟨areaIndex (0,5,8),true,(108089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 33, 423, 5, 407, 40],⟨areaIndex (1,2,8),false,(603603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 34, 424, 6, 10],⟨areaIndex (2,3,8),false,(103267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[348, 9, 52, 29, 451, 47, 449],⟨areaIndex (0,1,7),true,(135037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 415, 424, 427, 348, 54],⟨areaIndex (4,5,7),false,(48201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[328, 10, 419, 421, 396, 0],⟨areaIndex (4,5,8),false,(160711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[396, 414, 41, 12, 432, 37],⟨areaIndex (2,5,7),true,(84463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[397, 415, 42, 13, 397],⟨areaIndex (3,7,9),false,(38833/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[398, 17, 32, 424, 409, 24],⟨areaIndex (1,3,8),false,(79507/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(79507/200000)⟩, ⟨areaIndex (3,7,9),false,(38833/100000)⟩, ⟨areaIndex (2,5,7),true,(84463/500000)⟩,
   ⟨areaIndex (4,5,8),false,(160711/1000000)⟩, ⟨areaIndex (4,5,7),false,(48201/250000)⟩, ⟨areaIndex (0,1,7),true,(135037/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(103267/250000)⟩, ⟨areaIndex (1,2,8),false,(603603/1000000)⟩, ⟨areaIndex (0,5,8),true,(108089/500000)⟩,
   ⟨areaIndex (7,8,9),false,(172849/1000000)⟩, ⟨areaIndex (5,8,9),false,(418521/1000000)⟩, ⟨areaIndex (2,5,8),false,(25319/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[399, 18, 33, 425, 399],⟨areaIndex (3,8,9),false,(189509/500000)⟩⟩, .regular ⟨.polynomial 0,[424, 32],⟨areaIndex (3,5,9),true,(352099/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 455, 444],⟨areaIndex (0,1,3),true,(321037/1000000)⟩⟩, .regular ⟨.polynomial 1,[455, 11, 428],⟨areaIndex (0,3,5),true,(201089/500000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 433, 18],⟨areaIndex (2,5,8),true,(189897/500000)⟩⟩, .regular ⟨.polynomial 57,[19, 422, 36],⟨areaIndex (5,8,9),true,(19701/62500)⟩⟩,
   .regular ⟨.polynomial 61,[414, 359, 446, 29, 25],⟨areaIndex (1,2,4),false,(704831/1000000)⟩⟩, .regular ⟨.polynomial 9,[462, 442, 3, 34, 417],⟨areaIndex (0,2,5),true,(213101/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 425, 46, 427, 12],⟨areaIndex (1,7,9),true,(286871/1000000)⟩⟩, .regular ⟨.polynomial 49,[441, 426, 11, 428, 13],⟨areaIndex (2,7,9),true,(126341/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[30, 427, 25, 429, 14],⟨areaIndex (3,7,9),true,(143433/500000)⟩⟩, .regular ⟨.polynomial 65,[37, 436, 452, 6, 404],⟨areaIndex (2,3,8),true,(4208/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(4208/15625)⟩, ⟨areaIndex (3,7,9),true,(143433/500000)⟩, ⟨areaIndex (2,7,9),true,(126341/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(286871/1000000)⟩, ⟨areaIndex (0,2,5),true,(213101/1000000)⟩, ⟨areaIndex (1,2,4),false,(704831/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(19701/62500)⟩, ⟨areaIndex (2,5,8),true,(189897/500000)⟩, ⟨areaIndex (0,3,5),true,(201089/500000)⟩,
   ⟨areaIndex (0,1,3),true,(321037/1000000)⟩, ⟨areaIndex (3,5,9),true,(352099/500000)⟩, ⟨areaIndex (3,8,9),false,(189509/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 50,[48, 441, 449, 7, 19],⟨areaIndex (5,7,8),true,(14787/125000)⟩⟩, .regular ⟨.polynomial 62,[454, 435, 47, 438, 406],⟨areaIndex (3,4,8),true,(5167/50000)⟩⟩,
   .regular ⟨.polynomial 13,[459, 33, 38, 37, 422],⟨areaIndex (2,5,9),true,(199141/1000000)⟩⟩, .regular ⟨.polynomial 18,[451, 452, 1, 47, 446, 457, 21],⟨areaIndex (1,4,7),true,(34869/125000)⟩⟩,
   .regular ⟨.polynomial 19,[441, 7, 10, 458, 14, 453, 15],⟨areaIndex (1,5,7),true,(80131/250000)⟩⟩, .regular ⟨.polynomial 59,[434, 51, 436, 53, 36, 454, 424],⟨areaIndex (4,5,7),true,(71227/500000)⟩⟩,
   .regular ⟨.polynomial 59,[435, 52, 437, 54, 37, 455, 22],⟨areaIndex (1,8,9),true,(500517/1000000)⟩⟩, .regular ⟨.polynomial 21,[462, 450, 444, 47, 460, 49, 36],⟨areaIndex (1,5,8),true,(390131/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[463, 449, 445, 52, 461, 22, 413],⟨areaIndex (2,3,7),true,(263333/1000000)⟩⟩, .regular ⟨.polynomial 23,[49, 446, 452, 464, 47, 449, 375],⟨areaIndex (1,4,8),true,(322677/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[439, 8, 441, 447, 41, 445, 26],⟨areaIndex (3,8,9),true,(25303/100000)⟩⟩, .regular ⟨.polynomial 25,[452, 47, 460, 8, 49, 440, 33],⟨areaIndex (1,2,7),true,(121189/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121189/500000)⟩, ⟨areaIndex (3,8,9),true,(25303/100000)⟩, ⟨areaIndex (1,4,8),true,(322677/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(263333/1000000)⟩, ⟨areaIndex (1,5,8),true,(390131/1000000)⟩, ⟨areaIndex (1,8,9),true,(500517/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(71227/500000)⟩, ⟨areaIndex (1,5,7),true,(80131/250000)⟩, ⟨areaIndex (1,4,7),true,(34869/125000)⟩,
   ⟨areaIndex (2,5,9),true,(199141/1000000)⟩, ⟨areaIndex (3,4,8),true,(5167/50000)⟩, ⟨areaIndex (5,7,8),true,(14787/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 28,[22, 453, 9, 447, 458, 11, 378],⟨areaIndex (7,8,9),true,(52377/500000)⟩⟩, .regular ⟨.polynomial 29,[461, 442, 460, 444, 425, 41, 26],⟨areaIndex (2,4,5),true,(103037/500000)⟩⟩,
   .regular ⟨.polynomial 53,[52, 26, 14],⟨areaIndex (1,2,3),true,(148577/500000)⟩⟩, .regular ⟨.polynomial 54,[53, 5, 39],⟨areaIndex (1,2,4),true,(94353/250000)⟩⟩,
   .regular ⟨.polynomial 55,[54, 8, 39],⟨areaIndex (1,2,5),true,(38641/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 466, 458],⟨areaIndex (1,2,8),true,(214189/500000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 11, 40],⟨areaIndex (1,5,9),true,(472127/1000000)⟩⟩, .regular ⟨.polynomial 33,[463, 21, 450],⟨areaIndex (2,4,9),true,(312341/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 461, 19],⟨areaIndex (2,5,8),true,(190111/500000)⟩⟩, .regular ⟨.polynomial 64,[462, 49, 42],⟨areaIndex (2,8,9),false,(172751/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 457, 454],⟨areaIndex (3,4,7),true,(14467/50000)⟩⟩, .regular ⟨.polynomial 37,[17, 454, 452],⟨areaIndex (4,5,9),true,(164227/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(164227/500000)⟩, ⟨areaIndex (3,4,7),true,(14467/50000)⟩, ⟨areaIndex (2,8,9),false,(172751/500000)⟩,
   ⟨areaIndex (2,5,8),true,(190111/500000)⟩, ⟨areaIndex (2,4,9),true,(312341/1000000)⟩, ⟨areaIndex (1,5,9),true,(472127/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(214189/500000)⟩, ⟨areaIndex (1,2,5),true,(38641/125000)⟩, ⟨areaIndex (1,2,4),true,(94353/250000)⟩,
   ⟨areaIndex (1,2,3),true,(148577/500000)⟩, ⟨areaIndex (2,4,5),true,(103037/500000)⟩, ⟨areaIndex (7,8,9),true,(52377/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 38,[23, 453, 11],⟨areaIndex (5,8,9),true,(6321/20000)⟩⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (2,3,4),false,(396963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[45, 467, 475, 14, 450, 4],⟨areaIndex (2,7,9),false,(263607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[46, 468, 476, 15, 482, 474, 464],⟨areaIndex (3,5,7),true,(30589/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[47, 469, 477, 16, 20, 7],⟨areaIndex (5,7,8),true,(118691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[451, 466, 21, 482, 14, 476],⟨areaIndex (2,3,8),true,(27/100)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[452, 467, 22, 483, 14, 4, 16],⟨areaIndex (2,4,8),false,(184361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[453, 468, 23, 484, 12, 442],⟨areaIndex (5,8,9),false,(417921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[6, 30, 475, 2, 36, 40, 495],⟨areaIndex (0,5,8),true,(217283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 31, 476, 3, 460, 38],⟨areaIndex (1,2,8),false,(3013/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 32, 477, 4, 8],⟨areaIndex (2,3,8),false,(205793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[401, 7, 49, 26, 504, 44, 502],⟨areaIndex (0,1,7),true,(135471/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(135471/1000000)⟩, ⟨areaIndex (2,3,8),false,(205793/500000)⟩, ⟨areaIndex (1,2,8),false,(3013/5000)⟩,
   ⟨areaIndex (0,5,8),true,(217283/1000000)⟩, ⟨areaIndex (5,8,9),false,(417921/1000000)⟩, ⟨areaIndex (2,4,8),false,(184361/500000)⟩,
   ⟨areaIndex (2,3,8),true,(27/100)⟩, ⟨areaIndex (5,7,8),true,(118691/1000000)⟩, ⟨areaIndex (3,5,7),true,(30589/100000)⟩,
   ⟨areaIndex (2,7,9),false,(263607/1000000)⟩, ⟨areaIndex (2,3,4),false,(396963/500000)⟩, ⟨areaIndex (5,8,9),true,(6321/20000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[5, 468, 477, 480, 401, 51],⟨areaIndex (4,5,7),false,(7687/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[381, 8, 472, 474, 449, 0],⟨areaIndex (4,5,8),false,(80283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[449, 467, 39, 10, 485, 35],⟨areaIndex (2,5,7),true,(85027/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[450, 468, 40, 11, 450],⟨areaIndex (3,7,9),false,(194003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[451, 15, 29, 477, 451],⟨areaIndex (3,8,9),false,(188923/500000)⟩⟩, .regular ⟨.polynomial 0,[476, 28],⟨areaIndex (3,5,9),true,(176151/250000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 507, 496],⟨areaIndex (0,1,3),true,(321471/1000000)⟩⟩, .regular ⟨.polynomial 1,[507, 10, 480],⟨areaIndex (0,3,5),true,(403283/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 485, 15],⟨areaIndex (2,5,8),true,(76349/200000)⟩⟩, .regular ⟨.polynomial 57,[16, 474, 32],⟨areaIndex (5,8,9),true,(63289/200000)⟩⟩,
   .regular ⟨.polynomial 61,[466, 411, 498, 26, 22],⟨areaIndex (1,2,4),false,(703963/1000000)⟩⟩, .regular ⟨.polynomial 9,[514, 494, 3, 30, 469],⟨areaIndex (0,2,5),true,(108273/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(108273/500000)⟩, ⟨areaIndex (1,2,4),false,(703963/1000000)⟩, ⟨areaIndex (5,8,9),true,(63289/200000)⟩,
   ⟨areaIndex (2,5,8),true,(76349/200000)⟩, ⟨areaIndex (0,3,5),true,(403283/1000000)⟩, ⟨areaIndex (0,1,3),true,(321471/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(176151/250000)⟩, ⟨areaIndex (3,8,9),false,(188923/500000)⟩, ⟨areaIndex (3,7,9),false,(194003/500000)⟩,
   ⟨areaIndex (2,5,7),true,(85027/500000)⟩, ⟨areaIndex (4,5,8),false,(80283/500000)⟩, ⟨areaIndex (4,5,7),false,(7687/40000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 48,[44, 477, 43, 479, 11],⟨areaIndex (1,7,9),true,(145053/500000)⟩⟩, .regular ⟨.polynomial 49,[493, 478, 10, 480, 12],⟨areaIndex (2,7,9),true,(1273/10000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 479, 22, 481, 13],⟨areaIndex (3,7,9),true,(288051/1000000)⟩⟩, .regular ⟨.polynomial 65,[33, 488, 504, 6, 456],⟨areaIndex (2,3,8),true,(67709/250000)⟩⟩,
   .regular ⟨.polynomial 50,[44, 493, 501, 7, 18],⟨areaIndex (5,7,8),true,(29781/250000)⟩⟩, .regular ⟨.polynomial 62,[506, 487, 43, 490, 458],⟨areaIndex (3,4,8),true,(20711/200000)⟩⟩,
   .regular ⟨.polynomial 13,[511, 30, 35, 34, 474],⟨areaIndex (2,5,9),true,(100901/500000)⟩⟩, .regular ⟨.polynomial 18,[503, 504, 1, 43, 498, 509, 20],⟨areaIndex (1,4,7),true,(70209/250000)⟩⟩,
   .regular ⟨.polynomial 19,[493, 7, 10, 510, 14, 505, 15],⟨areaIndex (1,5,7),true,(322717/1000000)⟩⟩, .regular ⟨.polynomial 59,[486, 47, 488, 49, 33, 506, 476],⟨areaIndex (4,5,7),true,(2859/20000)⟩⟩,
   .regular ⟨.polynomial 59,[487, 48, 489, 50, 34, 507, 21],⟨areaIndex (1,8,9),true,(503901/1000000)⟩⟩, .regular ⟨.polynomial 21,[514, 502, 496, 43, 512, 45, 33],⟨areaIndex (1,5,8),true,(98023/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(98023/250000)⟩, ⟨areaIndex (1,8,9),true,(503901/1000000)⟩, ⟨areaIndex (4,5,7),true,(2859/20000)⟩,
   ⟨areaIndex (1,5,7),true,(322717/1000000)⟩, ⟨areaIndex (1,4,7),true,(70209/250000)⟩, ⟨areaIndex (2,5,9),true,(100901/500000)⟩,
   ⟨areaIndex (3,4,8),true,(20711/200000)⟩, ⟨areaIndex (5,7,8),true,(29781/250000)⟩, ⟨areaIndex (2,3,8),true,(67709/250000)⟩,
   ⟨areaIndex (3,7,9),true,(288051/1000000)⟩, ⟨areaIndex (2,7,9),true,(1273/10000)⟩, ⟨areaIndex (1,7,9),true,(145053/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 22,[515, 501, 497, 48, 513, 21, 465],⟨areaIndex (2,3,7),true,(16527/62500)⟩⟩, .regular ⟨.polynomial 23,[45, 498, 504, 516, 43, 501, 427],⟨areaIndex (1,4,8),true,(64749/200000)⟩⟩,
   .regular ⟨.polynomial 25,[503, 43, 511, 7, 44, 491, 30],⟨areaIndex (1,2,7),true,(15331/62500)⟩⟩, .regular ⟨.polynomial 28,[21, 504, 8, 498, 509, 10, 429],⟨areaIndex (7,8,9),true,(105153/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[512, 493, 511, 495, 476, 37, 24],⟨areaIndex (2,4,5),true,(103693/500000)⟩⟩, .regular ⟨.polynomial 54,[47, 3, 34],⟨areaIndex (1,2,4),true,(383401/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 515, 507],⟨areaIndex (1,2,8),true,(6739/15625)⟩⟩, .regular ⟨.polynomial 60,[7, 8, 35],⟨areaIndex (1,5,9),true,(59759/125000)⟩⟩,
   .regular ⟨.polynomial 33,[512, 18, 499],⟨areaIndex (2,4,9),true,(3133/10000)⟩⟩, .regular ⟨.polynomial 34,[30, 510, 16],⟨areaIndex (2,5,8),true,(191089/500000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 501, 499],⟨areaIndex (4,5,9),true,(6579/20000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(396307/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(396307/500000)⟩, ⟨areaIndex (4,5,9),true,(6579/20000)⟩, ⟨areaIndex (2,5,8),true,(191089/500000)⟩,
   ⟨areaIndex (2,4,9),true,(3133/10000)⟩, ⟨areaIndex (1,5,9),true,(59759/125000)⟩, ⟨areaIndex (1,2,8),true,(6739/15625)⟩,
   ⟨areaIndex (1,2,4),true,(383401/1000000)⟩, ⟨areaIndex (2,4,5),true,(103693/500000)⟩, ⟨areaIndex (7,8,9),true,(105153/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(15331/62500)⟩, ⟨areaIndex (1,4,8),true,(64749/200000)⟩, ⟨areaIndex (2,3,7),true,(16527/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[38, 513, 521, 9, 528, 520, 18],⟨areaIndex (3,4,7),true,(289587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,5, false⟩,[39, 514, 522, 10, 528, 520, 510],⟨areaIndex (3,5,7),true,(76561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[40, 515, 523, 11, 12, 517],⟨areaIndex (4,7,8),true,(46511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[41, 516, 524, 12, 15, 5],⟨areaIndex (5,7,8),true,(59747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[498, 513, 16, 529, 10, 4, 11],⟨areaIndex (2,4,8),false,(366933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[499, 514, 17, 530, 9, 488],⟨areaIndex (5,8,9),false,(83463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[6, 24, 521, 26, 30, 34, 541],⟨areaIndex (0,5,8),true,(5459/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 25, 522, 27, 506, 32],⟨areaIndex (1,2,8),false,(60179/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 26, 523, 28, 8],⟨areaIndex (2,3,8),false,(410059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[447, 7, 42, 20, 550, 38, 548],⟨areaIndex (0,1,7),true,(33959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[5, 7, 523, 526, 447, 44],⟨areaIndex (4,5,7),false,(5987/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[494, 512, 32, 9, 530, 28],⟨areaIndex (2,5,7),true,(171179/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(171179/1000000)⟩, ⟨areaIndex (4,5,7),false,(5987/31250)⟩, ⟨areaIndex (0,1,7),true,(33959/250000)⟩,
   ⟨areaIndex (2,3,8),false,(410059/1000000)⟩, ⟨areaIndex (1,2,8),false,(60179/100000)⟩, ⟨areaIndex (0,5,8),true,(5459/25000)⟩,
   ⟨areaIndex (5,8,9),false,(83463/200000)⟩, ⟨areaIndex (2,4,8),false,(366933/1000000)⟩, ⟨areaIndex (5,7,8),true,(59747/500000)⟩,
   ⟨areaIndex (4,7,8),true,(46511/500000)⟩, ⟨areaIndex (3,5,7),true,(76561/250000)⟩, ⟨areaIndex (3,4,7),true,(289587/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 0,[519, 20],⟨areaIndex (3,5,9),true,(705003/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 550, 539],⟨areaIndex (0,1,3),true,(80459/250000)⟩⟩,
   .regular ⟨.polynomial 1,[550, 7, 523],⟨areaIndex (0,3,5),true,(10109/25000)⟩⟩, .regular ⟨.polynomial 66,[531, 528, 12],⟨areaIndex (2,4,8),true,(139511/500000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 529, 12],⟨areaIndex (2,5,8),true,(383673/1000000)⟩⟩, .regular ⟨.polynomial 61,[509, 454, 541, 20, 18],⟨areaIndex (1,2,4),false,(702541/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 519, 33, 521, 7],⟨areaIndex (1,7,9),true,(14649/50000)⟩⟩, .regular ⟨.polynomial 49,[535, 520, 7, 522, 8],⟨areaIndex (2,7,9),true,(128239/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 521, 18, 523, 9],⟨areaIndex (3,7,9),true,(18077/62500)⟩⟩, .regular ⟨.polynomial 67,[31, 534, 542, 5, 13],⟨areaIndex (4,7,8),true,(1863/20000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 535, 543, 5, 14],⟨areaIndex (5,7,8),true,(23977/200000)⟩⟩, .regular ⟨.polynomial 62,[548, 529, 33, 532, 500],⟨areaIndex (3,4,8),true,(103739/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(103739/1000000)⟩, ⟨areaIndex (5,7,8),true,(23977/200000)⟩, ⟨areaIndex (4,7,8),true,(1863/20000)⟩,
   ⟨areaIndex (3,7,9),true,(18077/62500)⟩, ⟨areaIndex (2,7,9),true,(128239/1000000)⟩, ⟨areaIndex (1,7,9),true,(14649/50000)⟩,
   ⟨areaIndex (1,2,4),false,(702541/1000000)⟩, ⟨areaIndex (2,5,8),true,(383673/1000000)⟩, ⟨areaIndex (2,4,8),true,(139511/500000)⟩,
   ⟨areaIndex (0,3,5),true,(10109/25000)⟩, ⟨areaIndex (0,1,3),true,(80459/250000)⟩, ⟨areaIndex (3,5,9),true,(705003/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 13,[553, 25, 28, 27, 516],⟨areaIndex (2,5,9),true,(204479/1000000)⟩⟩, .regular ⟨.polynomial 18,[545, 546, 1, 34, 9, 551, 16],⟨areaIndex (1,4,7),true,(141367/500000)⟩⟩,
   .regular ⟨.polynomial 59,[527, 36, 529, 38, 27, 547, 517],⟨areaIndex (4,5,7),true,(71717/500000)⟩⟩, .regular ⟨.polynomial 59,[528, 37, 530, 39, 28, 548, 16],⟨areaIndex (1,8,9),true,(507167/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[555, 12, 537, 34, 553, 35, 28],⟨areaIndex (1,5,8),true,(393927/1000000)⟩⟩, .regular ⟨.polynomial 23,[35, 538, 13, 556, 34, 541, 467],⟨areaIndex (1,4,8),true,(324677/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[531, 6, 533, 539, 31, 537, 19],⟨areaIndex (3,8,9),true,(255183/1000000)⟩⟩, .regular ⟨.polynomial 25,[544, 35, 552, 6, 36, 532, 25],⟨areaIndex (1,2,7),true,(7757/31250)⟩⟩,
   .regular ⟨.polynomial 28,[19, 545, 7, 539, 550, 9, 470],⟨areaIndex (7,8,9),true,(105547/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 554, 546],⟨areaIndex (1,2,8),true,(27139/62500)⟩⟩,
   .regular ⟨.polynomial 68,[8, 15, 537],⟨areaIndex (1,4,9),true,(334357/500000)⟩⟩, .regular ⟨.polynomial 69,[551, 548, 13],⟨areaIndex (2,4,8),true,(5583/20000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5583/20000)⟩, ⟨areaIndex (1,4,9),true,(334357/500000)⟩, ⟨areaIndex (1,2,8),true,(27139/62500)⟩,
   ⟨areaIndex (7,8,9),true,(105547/1000000)⟩, ⟨areaIndex (1,2,7),true,(7757/31250)⟩, ⟨areaIndex (3,8,9),true,(255183/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(324677/1000000)⟩, ⟨areaIndex (1,5,8),true,(393927/1000000)⟩, ⟨areaIndex (1,8,9),true,(507167/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(71717/500000)⟩, ⟨areaIndex (1,4,7),true,(141367/500000)⟩, ⟨areaIndex (2,5,9),true,(204479/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 33,[552, 16, 539],⟨areaIndex (2,4,9),true,(314239/1000000)⟩⟩, .regular ⟨.polynomial 34,[25, 550, 14],⟨areaIndex (2,5,8),true,(6001/15625)⟩⟩,
   .regular ⟨.polynomial 37,[11, 541, 539],⟨areaIndex (4,5,9),true,(164717/500000)⟩⟩, .regular ⟨.polynomial 38,[16, 540, 6],⟨areaIndex (5,8,9),true,(9951/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[32, 553, 561, 8, 11, 2],⟨areaIndex (5,7,8),true,(120229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[536, 17, 11, 566, 570, 559, 4],⟨areaIndex (2,8,9),true,(2554/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[458, 1, 549, 551, 458],⟨areaIndex (3,5,8),false,(18859/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(18859/100000)⟩, ⟨areaIndex (2,8,9),true,(2554/15625)⟩, ⟨areaIndex (5,7,8),true,(120229/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(9951/31250)⟩, ⟨areaIndex (4,5,9),true,(164717/500000)⟩, ⟨areaIndex (2,5,8),true,(6001/15625)⟩,
   ⟨areaIndex (2,4,9),true,(314239/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(80459/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(10109/25000)⟩, ⟨areaIndex (1,2,4),false,(702541/1000000)⟩, ⟨areaIndex (1,2,7),true,(7757/31250)⟩,
   ⟨areaIndex (1,2,8),true,(27139/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(141367/500000)⟩, ⟨areaIndex (1,4,9),true,(334357/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(507167/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(5583/20000)⟩, ⟨areaIndex (2,4,9),true,(314239/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(2554/15625)⟩, ⟨areaIndex (3,5,7),false,(401819/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(18859/100000)⟩, ⟨areaIndex (3,5,9),true,(705003/1000000)⟩, ⟨areaIndex (3,7,9),true,(18077/62500)⟩,
   ⟨areaIndex (3,8,9),true,(255183/1000000)⟩, ⟨areaIndex (4,5,9),true,(164717/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(9951/31250)⟩]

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
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmmStage1
