module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((34393/250000),(93689/250000)), ((21567/200000),(201211/500000)), ((287609/500000),(97587/125000)), ((121503/200000),(907/1000)), ((287609/500000),(672651/1000000)), ((801747/1000000),(1)), ((21567/200000),(546619/1000000)), ((27643/200000),(281847/500000)), ((66727/100000),(797201/1000000)), ((125083/500000),(466633/1000000)), ((750337/2000000),(228491/500000)), ((378423/500000),(430871/500000)), ((217503/250000),(1)), ((27519/200000),(170023/500000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (1,6,7) false, Bracket.fact (0,2,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(81778890627/500000000000)⟩, ⟨areaIndex (3,4,8),false,(392707275517/2000000000000)⟩, ⟨areaIndex (2,5,9),false,(155095645007/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(212391/500000)⟩, ⟨areaIndex (2,4,5),false,(138814249077/200000000000)⟩, ⟨areaIndex (2,3,5),false,(473252363/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(212391/500000)⟩, ⟨areaIndex (1,5,9),false,(92883386041/100000000000)⟩, ⟨areaIndex (1,4,5),false,(672651/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(672861/1000000)⟩, ⟨areaIndex (1,2,3),false,(610284927/1000000000)⟩, ⟨areaIndex (0,5,9),false,(215607/250000)⟩,
   ⟨areaIndex (0,4,5),false,(145028264157/250000000000)⟩, ⟨areaIndex (0,3,9),false,(153881/200000)⟩, ⟨areaIndex (0,3,5),false,(215607/250000)⟩,
   ⟨areaIndex (0,2,3),false,(24696148807/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(94904354993/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(153401149503/500000000000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(72620240721/500000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(21357127869/200000000000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(125713147333/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(287609/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(69329495253/250000000000)⟩, ⟨areaIndex (1,4,5),true,(482557918101/1000000000000)⟩,
   ⟨areaIndex (1,3,8),true,(35855518259/100000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(320387145967/2000000000000)⟩, ⟨areaIndex (0,5,7),true,(28491828457/100000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(140983899927/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(66807385289/250000000000)⟩,
   ⟨areaIndex (0,2,8),true,(180190846003/500000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(287609/500000)⟩,
   ⟨areaIndex (0,2,3),true,(203945836287/500000000000)⟩, ⟨areaIndex (0,1,8),true,(57808639/488281250)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(43033453519/250000000000)⟩, ⟨areaIndex (0,1,3),true,(37649660681/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (81778890627/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (392707275517/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (155095645007/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (212391/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (138814249077/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473252363/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (212391/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (92883386041/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (672651/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (672861/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (610284927/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (215607/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (145028264157/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (153881/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (215607/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (24696148807/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (94904354993/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (153401149503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (72620240721/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,7,8) false true
      [((1),[8, 11]), ((-1),[3, 8]), ((-1),[11]), ((-1),[9, 10]), ((1),[9]), ((1),[3, 10])] (21357127869/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (125713147333/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (287609/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (69329495253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (482557918101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (35855518259/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (320387145967/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (28491828457/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (140983899927/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (66807385289/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (180190846003/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (287609/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (203945836287/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (57808639/488281250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (43033453519/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37649660681/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,5,7) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (3,5,9) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 5 0 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 3 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 0 1 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 7 0 1 2 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 6 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,6,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,5,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,5,6,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,6) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,6) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 8 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 3 4 5 7 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 0 1 3 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,4,5,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (4,5,6,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (3,5,6) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 3 5 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,5) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 51, 23],⟨areaIndex (0,4,5),true,(346193/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 51, 19],⟨areaIndex (0,5,9),true,(235459/500000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 45, 32],⟨areaIndex (1,3,5),true,(728873/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 40, 35],⟨areaIndex (2,3,4),true,(311713/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 38, 22],⟨areaIndex (2,5,7),false,(434383/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 33, 24],⟨areaIndex (3,5,7),true,(58557/200000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 32, 23],⟨areaIndex (3,5,9),true,(8281/25000)⟩⟩, .regular ⟨.polynomial 7,[72, 3, 66, 56, 22],⟨areaIndex (1,2,4),true,(239757/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 45, 67, 48, 14],⟨areaIndex (0,2,7),true,(215237/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 46, 1, 49, 15],⟨areaIndex (1,2,7),true,(56787/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 46, 51, 48, 15],⟨areaIndex (2,4,6),true,(25023/125000)⟩⟩, .regular ⟨.polynomial 11,[53, 48, 51, 49, 17],⟨areaIndex (2,5,7),true,(277877/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(277877/1000000)⟩, ⟨areaIndex (2,4,6),true,(25023/125000)⟩, ⟨areaIndex (1,2,7),true,(56787/500000)⟩,
   ⟨areaIndex (0,2,7),true,(215237/1000000)⟩, ⟨areaIndex (1,2,4),true,(239757/1000000)⟩, ⟨areaIndex (3,5,9),true,(8281/25000)⟩,
   ⟨areaIndex (3,5,7),true,(58557/200000)⟩, ⟨areaIndex (2,5,7),false,(434383/1000000)⟩, ⟨areaIndex (2,3,4),true,(311713/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(728873/1000000)⟩, ⟨areaIndex (0,5,9),true,(235459/500000)⟩, ⟨areaIndex (0,4,5),true,(346193/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 49, 52, 1, 18],⟨areaIndex (2,6,7),true,(10491/100000)⟩⟩, .regular ⟨.polynomial 13,[72, 36, 68, 51, 25],⟨areaIndex (2,4,8),true,(18443/100000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 38, 51, 8, 9],⟨areaIndex (3,4,7),true,(128369/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 33, 65, 37, 26],⟨areaIndex (4,7,9),true,(25437/250000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 70, 33, 72, 9, 71, 28],⟨areaIndex (3,8,9),true,(186349/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 60, 48, 79, 72, 14, 25],⟨areaIndex (0,3,8),true,(223803/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 77, 68, 56, 16, 55, 21],⟨areaIndex (0,5,7),true,(88743/250000)⟩⟩, .regular ⟨.polynomial 19,[35, 15, 2, 56, 46, 5, 22],⟨areaIndex (3,7,8),true,(149421/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[83, 50, 75, 17, 81, 53, 34],⟨areaIndex (1,4,8),true,(54963/500000)⟩⟩, .regular ⟨.polynomial 21,[86, 6, 80, 67, 84, 61, 30],⟨areaIndex (0,3,7),true,(60519/500000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 40, 59, 15, 62, 44, 24],⟨areaIndex (3,4,7),true,(15329/100000)⟩⟩, .regular ⟨.polynomial 23,[19, 43, 56, 58, 65, 44, 27],⟨areaIndex (3,6,8),true,(73609/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(73609/500000)⟩, ⟨areaIndex (3,4,7),true,(15329/100000)⟩, ⟨areaIndex (0,3,7),true,(60519/500000)⟩,
   ⟨areaIndex (1,4,8),true,(54963/500000)⟩, ⟨areaIndex (3,7,8),true,(149421/1000000)⟩, ⟨areaIndex (0,5,7),true,(88743/250000)⟩,
   ⟨areaIndex (0,3,8),true,(223803/1000000)⟩, ⟨areaIndex (3,8,9),true,(186349/1000000)⟩, ⟨areaIndex (4,7,9),true,(25437/250000)⟩,
   ⟨areaIndex (3,4,7),true,(128369/1000000)⟩, ⟨areaIndex (2,4,8),true,(18443/100000)⟩, ⟨areaIndex (2,6,7),true,(10491/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 2, 64],⟨areaIndex (0,2,3),true,(17171/40000)⟩⟩, .regular ⟨.polynomial 25,[7, 76, 55],⟨areaIndex (0,3,5),true,(119249/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 76, 44],⟨areaIndex (0,5,9),true,(135243/250000)⟩⟩, .regular ⟨.polynomial 27,[17, 73, 67],⟨areaIndex (1,2,3),true,(149787/500000)⟩⟩,
   .regular ⟨.polynomial 28,[68, 65, 5],⟨areaIndex (2,3,4),true,(33929/100000)⟩⟩, .regular ⟨.polynomial 29,[69, 16, 58],⟨areaIndex (2,3,6),true,(29091/100000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 60, 30],⟨areaIndex (3,4,5),false,(8341/31250)⟩⟩, .regular ⟨.polynomial 31,[61, 7, 51],⟨areaIndex (3,5,6),true,(166609/500000)⟩⟩,
   .regular ⟨.polynomial 32,[62, 12, 51],⟨areaIndex (3,5,7),true,(335421/1000000)⟩⟩, .regular ⟨.polynomial 33,[63, 16, 50],⟨areaIndex (3,5,9),true,(372349/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(149787/500000)⟩⟩, .regular ⟨.polynomial 35,[34],⟨areaIndex (0,2,5),true,(346193/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(346193/1000000)⟩, ⟨areaIndex (1,2,5),true,(149787/500000)⟩, ⟨areaIndex (3,5,9),true,(372349/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(335421/1000000)⟩, ⟨areaIndex (3,5,6),true,(166609/500000)⟩, ⟨areaIndex (3,4,5),false,(8341/31250)⟩,
   ⟨areaIndex (2,3,6),true,(29091/100000)⟩, ⟨areaIndex (2,3,4),true,(33929/100000)⟩, ⟨areaIndex (1,2,3),true,(149787/500000)⟩,
   ⟨areaIndex (0,5,9),true,(135243/250000)⟩, ⟨areaIndex (0,3,5),true,(119249/250000)⟩, ⟨areaIndex (0,2,3),true,(17171/40000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(66071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[51, 65, 88, 16, 103, 10, 85],⟨areaIndex (1,2,7),true,(117969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[51, 62, 90, 94, 30, 76, 27],⟨areaIndex (2,7,8),true,(71117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[52, 63, 91, 95, 18, 17, 7],⟨areaIndex (3,7,8),true,(20539/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[51, 81, 87, 2, 20, 27, 72],⟨areaIndex (4,7,8),true,(13689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[48, 19, 79, 82, 107, 106, 105],⟨areaIndex (0,1,7),true,(65589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[49, 20, 80, 83, 18, 102],⟨areaIndex (0,2,7),true,(219919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[50, 21, 81, 84, 9, 41, 88],⟨areaIndex (1,5,7),true,(54203/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[51, 22, 82, 85, 15, 34],⟨areaIndex (2,6,7),true,(53759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[52, 23, 83, 86, 9, 79],⟨areaIndex (3,5,7),false,(48949/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[53, 24, 84, 87, 9, 16],⟨areaIndex (4,5,7),false,(429841/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(429841/1000000)⟩, ⟨areaIndex (3,5,7),false,(48949/100000)⟩, ⟨areaIndex (2,6,7),true,(53759/500000)⟩,
   ⟨areaIndex (1,5,7),true,(54203/125000)⟩, ⟨areaIndex (0,2,7),true,(219919/1000000)⟩, ⟨areaIndex (0,1,7),true,(65589/500000)⟩,
   ⟨areaIndex (4,7,8),true,(13689/125000)⟩, ⟨areaIndex (3,7,8),true,(20539/125000)⟩, ⟨areaIndex (2,7,8),true,(71117/500000)⟩,
   ⟨areaIndex (1,2,7),true,(117969/1000000)⟩, ⟨areaIndex (2,4,5),false,(66071/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[54, 25, 85, 88, 84, 16, 73],⟨areaIndex (5,6,7),true,(93157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 16, 37, 89, 21, 14],⟨areaIndex (1,2,7),true,(122497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[53, 34, 84, 87, 14, 49, 23],⟨areaIndex (0,5,7),true,(388837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[4, 70, 10, 81, 25, 0],⟨areaIndex (0,5,8),true,(82251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[5, 71, 11, 82, 22, 88, 6],⟨areaIndex (2,6,8),true,(133359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[5, 72, 11, 76, 78, 4],⟨areaIndex (5,6,8),true,(50337/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 73],⟨areaIndex (2,3,5),true,(185521/250000)⟩⟩, .regular ⟨.polynomial 39,[11, 33, 95],⟨areaIndex (0,2,3),true,(433957/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 4, 86],⟨areaIndex (0,3,5),true,(96261/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 107, 75],⟨areaIndex (0,5,9),true,(574837/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 104, 98],⟨areaIndex (1,2,3),true,(308497/1000000)⟩⟩, .regular ⟨.polynomial 42,[99, 13, 88],⟨areaIndex (2,3,6),true,(146759/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(146759/500000)⟩, ⟨areaIndex (1,2,3),true,(308497/1000000)⟩, ⟨areaIndex (0,5,9),true,(574837/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(96261/200000)⟩, ⟨areaIndex (0,2,3),true,(433957/1000000)⟩, ⟨areaIndex (2,3,5),true,(185521/250000)⟩,
   ⟨areaIndex (5,6,8),true,(50337/500000)⟩, ⟨areaIndex (2,6,8),true,(133359/1000000)⟩, ⟨areaIndex (0,5,8),true,(82251/500000)⟩,
   ⟨areaIndex (0,5,7),true,(388837/1000000)⟩, ⟨areaIndex (1,2,7),true,(122497/1000000)⟩, ⟨areaIndex (5,6,7),true,(93157/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[90, 19, 79],⟨areaIndex (3,5,7),true,(43789/125000)⟩⟩, .regular ⟨.polynomial 43,[84, 82, 7],⟨areaIndex (4,5,6),true,(143337/500000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 99, 121, 102, 68],⟨areaIndex (0,2,7),true,(13809/62500)⟩⟩, .regular ⟨.polynomial 44,[4, 101, 28, 34, 26],⟨areaIndex (1,2,4),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 10,[35, 100, 4, 102, 27],⟨areaIndex (2,4,6),true,(110469/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 102, 105, 103, 71],⟨areaIndex (2,5,7),true,(72101/250000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 103, 106, 1, 72],⟨areaIndex (2,6,7),true,(14079/125000)⟩⟩, .regular ⟨.polynomial 45,[10, 86, 16, 97, 20],⟨areaIndex (0,5,8),true,(165321/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 87, 91, 19, 20],⟨areaIndex (5,6,8),true,(20467/200000)⟩⟩, .regular ⟨.polynomial 47,[115, 3, 24, 109, 22],⟨areaIndex (1,2,7),true,(6859/50000)⟩⟩,
   .regular ⟨.polynomial 16,[100, 124, 87, 126, 36, 125, 82],⟨areaIndex (3,8,9),true,(192939/1000000)⟩⟩, .regular ⟨.polynomial 48,[42, 3, 104, 128, 16, 126, 33],⟨areaIndex (0,3,8),true,(60019/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(60019/250000)⟩, ⟨areaIndex (3,8,9),true,(192939/1000000)⟩, ⟨areaIndex (1,2,7),true,(6859/50000)⟩,
   ⟨areaIndex (5,6,8),true,(20467/200000)⟩, ⟨areaIndex (0,5,8),true,(165321/1000000)⟩, ⟨areaIndex (2,6,7),true,(14079/125000)⟩,
   ⟨areaIndex (2,5,7),true,(72101/250000)⟩, ⟨areaIndex (2,4,6),true,(110469/500000)⟩, ⟨areaIndex (1,2,4),true,(4808/15625)⟩,
   ⟨areaIndex (0,2,7),true,(13809/62500)⟩, ⟨areaIndex (4,5,6),true,(143337/500000)⟩, ⟨areaIndex (3,5,7),true,(43789/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[96, 111, 90, 43, 94, 112, 35],⟨areaIndex (4,7,9),true,(105171/1000000)⟩⟩, .regular ⟨.polynomial 50,[137, 91, 119, 15, 30, 39, 80],⟨areaIndex (0,3,7),true,(12899/100000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 92, 111, 40, 114, 96, 76],⟨areaIndex (3,4,7),true,(163587/1000000)⟩⟩, .regular ⟨.polynomial 23,[46, 6, 108, 22, 20, 96, 37],⟨areaIndex (3,6,8),true,(5493/31250)⟩⟩,
   .regular ⟨.polynomial 24,[13, 2, 116],⟨areaIndex (0,2,3),true,(221467/500000)⟩⟩, .regular ⟨.polynomial 25,[5, 9, 107],⟨areaIndex (0,3,5),true,(498397/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[133, 10, 101],⟨areaIndex (0,4,5),true,(351321/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 125, 119],⟨areaIndex (1,2,3),true,(16159/50000)⟩⟩,
   .regular ⟨.polynomial 28,[120, 117, 5],⟨areaIndex (2,3,4),true,(349587/1000000)⟩⟩, .regular ⟨.polynomial 29,[121, 14, 110],⟨areaIndex (2,3,6),true,(37329/125000)⟩⟩,
   .regular ⟨.polynomial 52,[119, 116, 9],⟨areaIndex (2,4,9),true,(291171/1000000)⟩⟩, .regular ⟨.polynomial 31,[113, 7, 14],⟨areaIndex (3,5,6),true,(371111/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(371111/1000000)⟩, ⟨areaIndex (2,4,9),true,(291171/1000000)⟩, ⟨areaIndex (2,3,6),true,(37329/125000)⟩,
   ⟨areaIndex (2,3,4),true,(349587/1000000)⟩, ⟨areaIndex (1,2,3),true,(16159/50000)⟩, ⟨areaIndex (0,4,5),true,(351321/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(498397/1000000)⟩, ⟨areaIndex (0,2,3),true,(221467/500000)⟩, ⟨areaIndex (3,6,8),true,(5493/31250)⟩,
   ⟨areaIndex (3,4,7),true,(163587/1000000)⟩, ⟨areaIndex (0,3,7),true,(12899/100000)⟩, ⟨areaIndex (4,7,9),true,(105171/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[114, 13, 101],⟨areaIndex (3,5,9),true,(378939/1000000)⟩⟩, .regular ⟨.polynomial 53,[108, 106, 16],⟨areaIndex (4,5,6),true,(57667/200000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(16159/50000)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (0,2,5),true,(351321/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(650413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[101, 112, 21, 144, 26, 126, 23],⟨areaIndex (2,7,8),true,(144837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[102, 113, 22, 145, 16, 15, 29],⟨areaIndex (3,7,8),true,(17433/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[97, 16, 128, 131, 14, 150],⟨areaIndex (0,2,7),true,(222909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[98, 17, 129, 132, 12, 28],⟨areaIndex (1,2,7),true,(34531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[99, 18, 130, 133, 11, 28],⟨areaIndex (2,6,7),true,(14219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[100, 19, 131, 134, 130, 10, 8],⟨areaIndex (5,6,7),true,(98327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[98, 22, 129, 132, 7, 16, 37],⟨areaIndex (0,5,7),true,(6254/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(6254/15625)⟩, ⟨areaIndex (5,6,7),true,(98327/500000)⟩, ⟨areaIndex (2,6,7),true,(14219/125000)⟩,
   ⟨areaIndex (1,2,7),true,(34531/250000)⟩, ⟨areaIndex (0,2,7),true,(222909/1000000)⟩, ⟨areaIndex (3,7,8),true,(17433/100000)⟩,
   ⟨areaIndex (2,7,8),true,(144837/1000000)⟩, ⟨areaIndex (2,4,5),false,(650413/1000000)⟩, ⟨areaIndex (0,2,5),true,(351321/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(16159/50000)⟩, ⟨areaIndex (4,5,6),true,(57667/200000)⟩, ⟨areaIndex (3,5,9),true,(378939/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[49, 115, 5, 126, 18, 0],⟨areaIndex (0,5,8),true,(85369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[50, 116, 6, 127, 15, 133, 3],⟨areaIndex (2,6,8),true,(136011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[51, 117, 7, 128, 14, 3],⟨areaIndex (5,6,8),true,(107871/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 118],⟨areaIndex (2,3,5),true,(744687/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 26, 140],⟨areaIndex (0,2,3),true,(444899/1000000)⟩⟩, .regular ⟨.polynomial 40,[29, 4, 131],⟨areaIndex (0,3,5),true,(251907/500000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 152, 120],⟨areaIndex (0,5,9),true,(36641/62500)⟩⟩, .regular ⟨.polynomial 41,[10, 149, 143],⟨areaIndex (1,2,3),true,(81031/250000)⟩⟩,
   .regular ⟨.polynomial 42,[144, 10, 133],⟨areaIndex (2,3,6),true,(37469/125000)⟩⟩, .regular ⟨.polynomial 54,[135, 29, 6],⟨areaIndex (3,5,6),true,(376647/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[136, 15, 125],⟨areaIndex (3,5,7),true,(36033/100000)⟩⟩, .regular ⟨.polynomial 8,[6, 144, 166, 147, 113],⟨areaIndex (0,2,7),true,(11167/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(11167/50000)⟩, ⟨areaIndex (3,5,7),true,(36033/100000)⟩, ⟨areaIndex (3,5,6),true,(376647/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(37469/125000)⟩, ⟨areaIndex (1,2,3),true,(81031/250000)⟩, ⟨areaIndex (0,5,9),true,(36641/62500)⟩,
   ⟨areaIndex (0,3,5),true,(251907/500000)⟩, ⟨areaIndex (0,2,3),true,(444899/1000000)⟩, ⟨areaIndex (2,3,5),true,(744687/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(107871/1000000)⟩, ⟨areaIndex (2,6,8),true,(136011/1000000)⟩, ⟨areaIndex (0,5,8),true,(85369/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[4, 146, 21, 27, 71],⟨areaIndex (1,2,4),true,(165061/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 146, 0, 149, 115],⟨areaIndex (1,2,7),true,(143237/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 146, 5, 148, 73],⟨areaIndex (2,4,6),true,(225947/1000000)⟩⟩, .regular ⟨.polynomial 11,[11, 148, 151, 149, 117],⟨areaIndex (2,5,7),true,(144487/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 149, 152, 1, 118],⟨areaIndex (2,6,7),true,(57547/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 132, 17, 143, 66],⟨areaIndex (0,5,8),true,(171767/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 133, 144, 19, 67],⟨areaIndex (5,6,8),true,(108923/1000000)⟩⟩, .regular ⟨.polynomial 48,[34, 1, 148, 172, 15, 170, 26],⟨areaIndex (0,3,8),true,(250331/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[140, 155, 134, 35, 138, 156, 79],⟨areaIndex (4,7,9),true,(106227/1000000)⟩⟩, .regular ⟨.polynomial 56,[147, 34, 134, 36, 32, 103, 28],⟨areaIndex (3,8,9),true,(19907/100000)⟩⟩,
   .regular ⟨.polynomial 50,[182, 136, 164, 15, 75, 33, 125],⟨areaIndex (0,3,7),true,(16383/125000)⟩⟩, .regular ⟨.polynomial 22,[38, 137, 156, 34, 159, 141, 121],⟨areaIndex (3,4,7),true,(166119/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(166119/1000000)⟩, ⟨areaIndex (0,3,7),true,(16383/125000)⟩, ⟨areaIndex (3,8,9),true,(19907/100000)⟩,
   ⟨areaIndex (4,7,9),true,(106227/1000000)⟩, ⟨areaIndex (0,3,8),true,(250331/1000000)⟩, ⟨areaIndex (5,6,8),true,(108923/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(171767/1000000)⟩, ⟨areaIndex (2,6,7),true,(57547/500000)⟩, ⟨areaIndex (2,5,7),true,(144487/500000)⟩,
   ⟨areaIndex (2,4,6),true,(225947/1000000)⟩, ⟨areaIndex (1,2,7),true,(143237/1000000)⟩, ⟨areaIndex (1,2,4),true,(165061/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[39, 5, 153, 22, 20, 141, 31],⟨areaIndex (3,6,8),true,(184471/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 2, 161],⟨areaIndex (0,2,3),true,(111851/250000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 8, 152],⟨areaIndex (0,3,5),true,(257549/500000)⟩⟩, .regular ⟨.polynomial 51,[178, 9, 146],⟨areaIndex (0,4,5),true,(357767/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 170, 164],⟨areaIndex (1,2,3),true,(329237/1000000)⟩⟩, .regular ⟨.polynomial 28,[165, 162, 5],⟨areaIndex (2,3,4),true,(352119/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[166, 13, 155],⟨areaIndex (2,3,6),true,(150547/500000)⟩⟩, .regular ⟨.polynomial 52,[164, 161, 10],⟨areaIndex (2,4,9),true,(292227/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[158, 7, 13],⟨areaIndex (3,5,6),true,(193197/500000)⟩⟩, .regular ⟨.polynomial 33,[159, 11, 146],⟨areaIndex (3,5,9),true,(38507/100000)⟩⟩,
   .regular ⟨.polynomial 53,[153, 151, 15],⟨areaIndex (4,5,6),true,(294923/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(329237/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(329237/1000000)⟩, ⟨areaIndex (4,5,6),true,(294923/1000000)⟩, ⟨areaIndex (3,5,9),true,(38507/100000)⟩,
   ⟨areaIndex (3,5,6),true,(193197/500000)⟩, ⟨areaIndex (2,4,9),true,(292227/1000000)⟩, ⟨areaIndex (2,3,6),true,(150547/500000)⟩,
   ⟨areaIndex (2,3,4),true,(352119/1000000)⟩, ⟨areaIndex (1,2,3),true,(329237/1000000)⟩, ⟨areaIndex (0,4,5),true,(357767/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(257549/500000)⟩, ⟨areaIndex (0,2,3),true,(111851/250000)⟩, ⟨areaIndex (3,6,8),true,(184471/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 35,[8],⟨areaIndex (0,2,5),true,(357767/1000000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(647881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[146, 157, 20, 189, 26, 171, 22],⟨areaIndex (2,7,8),true,(4541/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[147, 158, 21, 190, 16, 15, 28],⟨areaIndex (3,7,8),true,(178197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[142, 16, 173, 176, 14, 195],⟨areaIndex (0,2,7),true,(13993/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[143, 17, 174, 177, 12, 28],⟨areaIndex (1,2,7),true,(144357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[144, 18, 175, 178, 11, 27],⟨areaIndex (2,6,7),true,(28847/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[145, 19, 176, 179, 175, 10, 8],⟨areaIndex (5,6,7),true,(100721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[143, 23, 174, 177, 7, 16, 37],⟨areaIndex (0,5,7),true,(407791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[94, 160, 5, 171, 18, 0],⟨areaIndex (0,5,8),true,(175343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[95, 161, 6, 172, 15, 178, 3],⟨areaIndex (2,6,8),true,(13679/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[96, 162, 7, 173, 14, 3],⟨areaIndex (5,6,8),true,(22337/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(22337/200000)⟩, ⟨areaIndex (2,6,8),true,(13679/100000)⟩, ⟨areaIndex (0,5,8),true,(175343/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(407791/1000000)⟩, ⟨areaIndex (5,6,7),true,(100721/500000)⟩, ⟨areaIndex (2,6,7),true,(28847/250000)⟩,
   ⟨areaIndex (1,2,7),true,(144357/1000000)⟩, ⟨areaIndex (0,2,7),true,(13993/62500)⟩, ⟨areaIndex (3,7,8),true,(178197/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(4541/31250)⟩, ⟨areaIndex (2,4,5),false,(647881/1000000)⟩, ⟨areaIndex (0,2,5),true,(357767/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[9, 163],⟨areaIndex (2,3,5),true,(372581/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 26, 185],⟨areaIndex (0,2,3),true,(27997/62500)⟩⟩,
   .regular ⟨.polynomial 40,[30, 4, 176],⟨areaIndex (0,3,5),true,(259337/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 197, 165],⟨areaIndex (0,5,9),true,(593791/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 194, 188],⟨areaIndex (1,2,3),true,(330357/1000000)⟩⟩, .regular ⟨.polynomial 42,[189, 10, 178],⟨areaIndex (2,3,6),true,(75347/250000)⟩⟩,
   .regular ⟨.polynomial 54,[180, 29, 6],⟨areaIndex (3,5,6),true,(97289/250000)⟩⟩, .regular ⟨.polynomial 5,[181, 15, 170],⟨areaIndex (3,5,7),true,(364197/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 189, 211, 192, 158],⟨areaIndex (0,2,7),true,(28001/125000)⟩⟩, .regular ⟨.polynomial 44,[4, 191, 21, 27, 116],⟨areaIndex (1,2,4),true,(337329/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 191, 0, 194, 160],⟨areaIndex (1,2,7),true,(7309/50000)⟩⟩, .regular ⟨.polynomial 10,[29, 191, 5, 193, 118],⟨areaIndex (2,4,6),true,(56811/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(56811/250000)⟩, ⟨areaIndex (1,2,7),true,(7309/50000)⟩, ⟨areaIndex (1,2,4),true,(337329/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(28001/125000)⟩, ⟨areaIndex (3,5,7),true,(364197/1000000)⟩, ⟨areaIndex (3,5,6),true,(97289/250000)⟩,
   ⟨areaIndex (2,3,6),true,(75347/250000)⟩, ⟨areaIndex (1,2,3),true,(330357/1000000)⟩, ⟨areaIndex (0,5,9),true,(593791/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(259337/500000)⟩, ⟨areaIndex (0,2,3),true,(27997/62500)⟩, ⟨areaIndex (2,3,5),true,(372581/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[11, 193, 196, 194, 162],⟨areaIndex (2,5,7),true,(144539/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 194, 197, 1, 163],⟨areaIndex (2,6,7),true,(14467/125000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 177, 17, 188, 111],⟨areaIndex (0,5,8),true,(88011/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 178, 189, 19, 112],⟨areaIndex (5,6,8),true,(112209/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 1, 193, 217, 15, 215, 26],⟨areaIndex (0,3,8),true,(254361/1000000)⟩⟩, .regular ⟨.polynomial 49,[185, 200, 179, 35, 183, 201, 124],⟨areaIndex (4,7,9),true,(106487/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[192, 34, 179, 36, 32, 148, 28],⟨areaIndex (3,8,9),true,(202109/1000000)⟩⟩, .regular ⟨.polynomial 50,[227, 181, 209, 15, 120, 33, 170],⟨areaIndex (0,3,7),true,(26537/200000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 182, 201, 34, 204, 186, 166],⟨areaIndex (3,4,7),true,(167417/1000000)⟩⟩, .regular ⟨.polynomial 23,[39, 5, 198, 22, 20, 186, 31],⟨areaIndex (3,6,8),true,(2931/15625)⟩⟩,
   .regular ⟨.polynomial 24,[13, 2, 206],⟨areaIndex (0,2,3),true,(449693/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 8, 197],⟨areaIndex (0,3,5),true,(523383/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(523383/1000000)⟩, ⟨areaIndex (0,2,3),true,(449693/1000000)⟩, ⟨areaIndex (3,6,8),true,(2931/15625)⟩,
   ⟨areaIndex (3,4,7),true,(167417/1000000)⟩, ⟨areaIndex (0,3,7),true,(26537/200000)⟩, ⟨areaIndex (3,8,9),true,(202109/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(106487/1000000)⟩, ⟨areaIndex (0,3,8),true,(254361/1000000)⟩, ⟨areaIndex (5,6,8),true,(112209/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(88011/500000)⟩, ⟨areaIndex (2,6,7),true,(14467/125000)⟩, ⟨areaIndex (2,5,7),true,(144539/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[223, 9, 191],⟨areaIndex (0,4,5),true,(181011/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 215, 209],⟨areaIndex (1,2,3),true,(16609/50000)⟩⟩,
   .regular ⟨.polynomial 28,[210, 207, 5],⟨areaIndex (2,3,4),true,(353417/1000000)⟩⟩, .regular ⟨.polynomial 57,[211, 14, 19],⟨areaIndex (2,3,5),true,(29851/40000)⟩⟩,
   .regular ⟨.polynomial 29,[212, 14, 201],⟨areaIndex (2,3,6),true,(37717/125000)⟩⟩, .regular ⟨.polynomial 52,[210, 207, 11],⟨areaIndex (2,4,9),true,(292487/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[204, 8, 14],⟨areaIndex (3,5,6),true,(392793/1000000)⟩⟩, .regular ⟨.polynomial 33,[205, 12, 192],⟨areaIndex (3,5,9),true,(388109/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[199, 197, 16],⟨areaIndex (4,5,6),true,(298209/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(16609/50000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(181011/500000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(646583/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(646583/1000000)⟩, ⟨areaIndex (0,2,5),true,(181011/500000)⟩, ⟨areaIndex (1,2,5),true,(16609/50000)⟩,
   ⟨areaIndex (4,5,6),true,(298209/1000000)⟩, ⟨areaIndex (3,5,9),true,(388109/1000000)⟩, ⟨areaIndex (3,5,6),true,(392793/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(292487/1000000)⟩, ⟨areaIndex (2,3,6),true,(37717/125000)⟩, ⟨areaIndex (2,3,5),true,(29851/40000)⟩,
   ⟨areaIndex (2,3,4),true,(353417/1000000)⟩, ⟨areaIndex (1,2,3),true,(16609/50000)⟩, ⟨areaIndex (0,4,5),true,(181011/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[192, 203, 21, 235, 16, 15, 28],⟨areaIndex (3,7,8),true,(90169/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[187, 16, 218, 221, 14, 240],⟨areaIndex (0,2,7),true,(224389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[188, 17, 219, 222, 12, 28],⟨areaIndex (1,2,7),true,(146579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[189, 18, 220, 223, 11, 221],⟨areaIndex (2,5,7),true,(144661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[190, 19, 221, 224, 11, 28],⟨areaIndex (2,6,7),true,(28953/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[191, 20, 222, 225, 221, 10, 8],⟨areaIndex (5,6,7),true,(203563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[189, 24, 220, 223, 7, 17, 38],⟨areaIndex (0,5,7),true,(103191/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[140, 206, 6, 217, 19, 0],⟨areaIndex (0,5,8),true,(88931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[141, 207, 7, 218, 15, 224, 3],⟨areaIndex (2,6,8),true,(4281/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[142, 208, 8, 219, 14, 3],⟨areaIndex (5,6,8),true,(113303/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 26, 230],⟨areaIndex (0,2,3),true,(225037/500000)⟩⟩, .regular ⟨.polynomial 40,[30, 3, 221],⟨areaIndex (0,3,5),true,(525223/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(525223/1000000)⟩, ⟨areaIndex (0,2,3),true,(225037/500000)⟩, ⟨areaIndex (5,6,8),true,(113303/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(4281/31250)⟩, ⟨areaIndex (0,5,8),true,(88931/500000)⟩, ⟨areaIndex (0,5,7),true,(103191/250000)⟩,
   ⟨areaIndex (5,6,7),true,(203563/1000000)⟩, ⟨areaIndex (2,6,7),true,(28953/250000)⟩, ⟨areaIndex (2,5,7),true,(144661/500000)⟩,
   ⟨areaIndex (1,2,7),true,(146579/1000000)⟩, ⟨areaIndex (0,2,7),true,(224389/1000000)⟩, ⟨areaIndex (3,7,8),true,(90169/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 1,[5, 242, 210],⟨areaIndex (0,5,9),true,(149691/250000)⟩⟩, .regular ⟨.polynomial 41,[10, 239, 233],⟨areaIndex (1,2,3),true,(332579/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[234, 10, 42],⟨areaIndex (2,3,5),true,(746519/1000000)⟩⟩, .regular ⟨.polynomial 42,[235, 10, 224],⟨areaIndex (2,3,6),true,(75453/250000)⟩⟩,
   .regular ⟨.polynomial 54,[226, 30, 6],⟨areaIndex (3,5,6),true,(393887/1000000)⟩⟩, .regular ⟨.polynomial 5,[227, 16, 216],⟨areaIndex (3,5,7),true,(183169/500000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 235, 257, 238, 204],⟨areaIndex (0,2,7),true,(224473/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 237, 21, 28, 162],⟨areaIndex (1,2,4),true,(85089/250000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 237, 0, 240, 206],⟨areaIndex (1,2,7),true,(147329/1000000)⟩⟩, .regular ⟨.polynomial 10,[30, 237, 5, 239, 164],⟨areaIndex (2,4,6),true,(113823/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 239, 242, 240, 208],⟨areaIndex (2,5,7),true,(463/1600)⟩⟩, .regular ⟨.polynomial 12,[7, 240, 243, 1, 209],⟨areaIndex (2,6,7),true,(115917/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(115917/1000000)⟩, ⟨areaIndex (2,5,7),true,(463/1600)⟩, ⟨areaIndex (2,4,6),true,(113823/500000)⟩,
   ⟨areaIndex (1,2,7),true,(147329/1000000)⟩, ⟨areaIndex (1,2,4),true,(85089/250000)⟩, ⟨areaIndex (0,2,7),true,(224473/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(183169/500000)⟩, ⟨areaIndex (3,5,6),true,(393887/1000000)⟩, ⟨areaIndex (2,3,6),true,(75453/250000)⟩,
   ⟨areaIndex (2,3,5),true,(746519/1000000)⟩, ⟨areaIndex (1,2,3),true,(332579/1000000)⟩, ⟨areaIndex (0,5,9),true,(149691/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 45,[12, 223, 17, 234, 157],⟨areaIndex (0,5,8),true,(178211/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 224, 235, 19, 158],⟨areaIndex (5,6,8),true,(113511/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 1, 239, 263, 11, 261, 26],⟨areaIndex (0,3,8),true,(256617/1000000)⟩⟩, .regular ⟨.polynomial 49,[231, 246, 225, 36, 229, 247, 170],⟨areaIndex (4,7,9),true,(5331/50000)⟩⟩,
   .regular ⟨.polynomial 56,[238, 34, 225, 37, 32, 194, 28],⟨areaIndex (3,8,9),true,(40721/200000)⟩⟩, .regular ⟨.polynomial 50,[273, 227, 255, 16, 166, 33, 216],⟨areaIndex (0,3,7),true,(33403/250000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 228, 247, 34, 250, 232, 212],⟨areaIndex (3,4,7),true,(168067/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 5, 244, 22, 16, 232, 31],⟨areaIndex (3,6,8),true,(94561/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 2, 252],⟨areaIndex (0,2,3),true,(90217/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 8, 243],⟨areaIndex (0,3,5),true,(131957/250000)⟩⟩,
   .regular ⟨.polynomial 51,[269, 9, 237],⟨areaIndex (0,4,5),true,(364211/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 261, 255],⟨areaIndex (1,2,3),true,(333329/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(333329/1000000)⟩, ⟨areaIndex (0,4,5),true,(364211/1000000)⟩, ⟨areaIndex (0,3,5),true,(131957/250000)⟩,
   ⟨areaIndex (0,2,3),true,(90217/200000)⟩, ⟨areaIndex (3,6,8),true,(94561/500000)⟩, ⟨areaIndex (3,4,7),true,(168067/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(33403/250000)⟩, ⟨areaIndex (3,8,9),true,(40721/200000)⟩, ⟨areaIndex (4,7,9),true,(5331/50000)⟩,
   ⟨areaIndex (0,3,8),true,(256617/1000000)⟩, ⟨areaIndex (5,6,8),true,(113511/1000000)⟩, ⟨areaIndex (0,5,8),true,(178211/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[256, 253, 5],⟨areaIndex (2,3,4),true,(354067/1000000)⟩⟩, .regular ⟨.polynomial 57,[257, 14, 19],⟨areaIndex (2,3,5),true,(748713/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[258, 14, 247],⟨areaIndex (2,3,6),true,(301917/1000000)⟩⟩, .regular ⟨.polynomial 52,[256, 253, 11],⟨areaIndex (2,4,9),true,(14631/50000)⟩⟩,
   .regular ⟨.polynomial 31,[250, 8, 14],⟨areaIndex (3,5,6),true,(395633/1000000)⟩⟩, .regular ⟨.polynomial 33,[251, 12, 238],⟨areaIndex (3,5,9),true,(77921/200000)⟩⟩,
   .regular ⟨.polynomial 53,[245, 243, 16],⟨areaIndex (4,5,6),true,(299511/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(333329/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(364211/1000000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(645933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[238, 249, 21, 281, 16, 15, 28],⟨areaIndex (3,7,8),true,(36301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[233, 16, 264, 267, 14, 286],⟨areaIndex (0,2,7),true,(112347/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(112347/500000)⟩, ⟨areaIndex (3,7,8),true,(36301/200000)⟩, ⟨areaIndex (2,4,5),false,(645933/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(364211/1000000)⟩, ⟨areaIndex (1,2,5),true,(333329/1000000)⟩, ⟨areaIndex (4,5,6),true,(299511/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(77921/200000)⟩, ⟨areaIndex (3,5,6),true,(395633/1000000)⟩, ⟨areaIndex (2,4,9),true,(14631/50000)⟩,
   ⟨areaIndex (2,3,6),true,(301917/1000000)⟩, ⟨areaIndex (2,3,5),true,(748713/1000000)⟩, ⟨areaIndex (2,3,4),true,(354067/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[234, 17, 265, 268, 12, 28],⟨areaIndex (1,2,7),true,(147493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[235, 18, 266, 269, 11, 267],⟨areaIndex (2,5,7),true,(57971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[236, 19, 267, 270, 11, 28],⟨areaIndex (2,6,7),true,(5797/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[237, 20, 268, 271, 267, 10, 8],⟨areaIndex (5,6,7),true,(204469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[235, 24, 266, 269, 7, 17, 39],⟨areaIndex (0,5,7),true,(415563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[186, 252, 6, 263, 19, 0],⟨areaIndex (0,5,8),true,(89619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[187, 253, 7, 264, 15, 270, 3],⟨areaIndex (2,6,8),true,(137051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[188, 254, 8, 265, 14, 3],⟨areaIndex (5,6,8),true,(22803/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 26, 276],⟨areaIndex (0,2,3),true,(225653/500000)⟩⟩, .regular ⟨.polynomial 40,[30, 3, 267],⟨areaIndex (0,3,5),true,(105771/200000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 288, 256],⟨areaIndex (0,5,9),true,(601563/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 285, 279],⟨areaIndex (1,2,3),true,(333493/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(333493/1000000)⟩, ⟨areaIndex (0,5,9),true,(601563/1000000)⟩, ⟨areaIndex (0,3,5),true,(105771/200000)⟩,
   ⟨areaIndex (0,2,3),true,(225653/500000)⟩, ⟨areaIndex (5,6,8),true,(22803/200000)⟩, ⟨areaIndex (2,6,8),true,(137051/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(89619/500000)⟩, ⟨areaIndex (0,5,7),true,(415563/1000000)⟩, ⟨areaIndex (5,6,7),true,(204469/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(5797/50000)⟩, ⟨areaIndex (2,5,7),true,(57971/200000)⟩, ⟨areaIndex (1,2,7),true,(147493/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 58,[280, 10, 42],⟨areaIndex (2,3,5),true,(749193/1000000)⟩⟩, .regular ⟨.polynomial 42,[281, 10, 270],⟨areaIndex (2,3,6),true,(15097/50000)⟩⟩,
   .regular ⟨.polynomial 54,[272, 30, 6],⟨areaIndex (3,5,6),true,(396137/1000000)⟩⟩, .regular ⟨.polynomial 5,[273, 16, 262],⟨areaIndex (3,5,7),true,(73501/200000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 281, 303, 284, 250],⟨areaIndex (0,2,7),true,(112371/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 283, 21, 28, 208],⟨areaIndex (1,2,4),true,(170811/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 283, 0, 286, 252],⟨areaIndex (1,2,7),true,(73903/500000)⟩⟩, .regular ⟨.polynomial 10,[30, 283, 5, 285, 210],⟨areaIndex (2,4,6),true,(113897/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 285, 288, 286, 254],⟨areaIndex (2,5,7),true,(289961/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 286, 289, 1, 255],⟨areaIndex (2,6,7),true,(115977/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 269, 17, 280, 203],⟨areaIndex (0,5,8),true,(179433/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 270, 281, 19, 204],⟨areaIndex (5,6,8),true,(114111/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(114111/1000000)⟩, ⟨areaIndex (0,5,8),true,(179433/1000000)⟩, ⟨areaIndex (2,6,7),true,(115977/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(289961/1000000)⟩, ⟨areaIndex (2,4,6),true,(113897/500000)⟩, ⟨areaIndex (1,2,7),true,(73903/500000)⟩,
   ⟨areaIndex (1,2,4),true,(170811/500000)⟩, ⟨areaIndex (0,2,7),true,(112371/500000)⟩, ⟨areaIndex (3,5,7),true,(73501/200000)⟩,
   ⟨areaIndex (3,5,6),true,(396137/1000000)⟩, ⟨areaIndex (2,3,6),true,(15097/50000)⟩, ⟨areaIndex (2,3,5),true,(749193/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[35, 1, 285, 309, 11, 307, 26],⟨areaIndex (0,3,8),true,(258109/1000000)⟩⟩, .regular ⟨.polynomial 49,[277, 292, 271, 36, 275, 293, 216],⟨areaIndex (4,7,9),true,(106687/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[284, 34, 271, 37, 32, 240, 28],⟨areaIndex (3,8,9),true,(4087/20000)⟩⟩, .regular ⟨.polynomial 50,[319, 273, 301, 16, 212, 33, 262],⟨areaIndex (0,3,7),true,(134103/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 274, 293, 34, 296, 278, 258],⟨areaIndex (3,4,7),true,(168389/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 5, 290, 22, 16, 278, 31],⟨areaIndex (3,6,8),true,(190149/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 2, 298],⟨areaIndex (0,2,3),true,(90369/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 8, 289],⟨areaIndex (0,3,5),true,(265271/500000)⟩⟩,
   .regular ⟨.polynomial 51,[315, 9, 283],⟨areaIndex (0,4,5),true,(365433/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 307, 301],⟨areaIndex (1,2,3),true,(166903/500000)⟩⟩,
   .regular ⟨.polynomial 28,[302, 299, 5],⟨areaIndex (2,3,4),true,(354389/1000000)⟩⟩, .regular ⟨.polynomial 57,[303, 14, 19],⟨areaIndex (2,3,5),true,(375233/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(375233/500000)⟩, ⟨areaIndex (2,3,4),true,(354389/1000000)⟩, ⟨areaIndex (1,2,3),true,(166903/500000)⟩,
   ⟨areaIndex (0,4,5),true,(365433/1000000)⟩, ⟨areaIndex (0,3,5),true,(265271/500000)⟩, ⟨areaIndex (0,2,3),true,(90369/200000)⟩,
   ⟨areaIndex (3,6,8),true,(190149/1000000)⟩, ⟨areaIndex (3,4,7),true,(168389/1000000)⟩, ⟨areaIndex (0,3,7),true,(134103/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(4087/20000)⟩, ⟨areaIndex (4,7,9),true,(106687/1000000)⟩, ⟨areaIndex (0,3,8),true,(258109/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[304, 14, 293],⟨areaIndex (2,3,6),true,(301977/1000000)⟩⟩, .regular ⟨.polynomial 52,[302, 299, 11],⟨areaIndex (2,4,9),true,(292687/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[296, 8, 14],⟨areaIndex (3,5,6),true,(19863/50000)⟩⟩, .regular ⟨.polynomial 33,[297, 12, 284],⟨areaIndex (3,5,9),true,(7807/20000)⟩⟩,
   .regular ⟨.polynomial 53,[291, 289, 16],⟨areaIndex (4,5,6),true,(300111/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(166903/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(365433/1000000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(645611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[284, 295, 21, 327, 16, 15, 28],⟨areaIndex (3,7,8),true,(1457/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[279, 16, 310, 313, 14, 332],⟨areaIndex (0,2,7),true,(11243/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[280, 17, 311, 314, 12, 28],⟨areaIndex (1,2,7),true,(1183/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[281, 18, 312, 315, 11, 313],⟨areaIndex (2,5,7),true,(290239/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(290239/1000000)⟩, ⟨areaIndex (1,2,7),true,(1183/8000)⟩, ⟨areaIndex (0,2,7),true,(11243/50000)⟩,
   ⟨areaIndex (3,7,8),true,(1457/8000)⟩, ⟨areaIndex (2,4,5),false,(645611/1000000)⟩, ⟨areaIndex (0,2,5),true,(365433/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(166903/500000)⟩, ⟨areaIndex (4,5,6),true,(300111/1000000)⟩, ⟨areaIndex (3,5,9),true,(7807/20000)⟩,
   ⟨areaIndex (3,5,6),true,(19863/50000)⟩, ⟨areaIndex (2,4,9),true,(292687/1000000)⟩, ⟨areaIndex (2,3,6),true,(301977/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[282, 19, 313, 316, 11, 28],⟨areaIndex (2,6,7),true,(23197/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[283, 20, 314, 317, 313, 10, 8],⟨areaIndex (5,6,7),true,(204957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[281, 24, 312, 315, 7, 17, 39],⟨areaIndex (0,5,7),true,(41713/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[232, 298, 6, 309, 19, 0],⟨areaIndex (0,5,8),true,(180051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[233, 299, 7, 310, 15, 316, 3],⟨areaIndex (2,6,8),true,(137071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[234, 300, 8, 311, 14, 3],⟨areaIndex (5,6,8),true,(114417/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 26, 322],⟨areaIndex (0,2,3),true,(451963/1000000)⟩⟩, .regular ⟨.polynomial 40,[30, 3, 313],⟨areaIndex (0,3,5),true,(13279/25000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 334, 302],⟨areaIndex (0,5,9),true,(60313/100000)⟩⟩, .regular ⟨.polynomial 41,[10, 331, 325],⟨areaIndex (1,2,3),true,(2671/8000)⟩⟩,
   .regular ⟨.polynomial 58,[326, 10, 42],⟨areaIndex (2,3,5),true,(93843/125000)⟩⟩, .regular ⟨.polynomial 42,[327, 10, 316],⟨areaIndex (2,3,6),true,(60397/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(60397/200000)⟩, ⟨areaIndex (2,3,5),true,(93843/125000)⟩, ⟨areaIndex (1,2,3),true,(2671/8000)⟩,
   ⟨areaIndex (0,5,9),true,(60313/100000)⟩, ⟨areaIndex (0,3,5),true,(13279/25000)⟩, ⟨areaIndex (0,2,3),true,(451963/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(114417/1000000)⟩, ⟨areaIndex (2,6,8),true,(137071/1000000)⟩, ⟨areaIndex (0,5,8),true,(180051/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(41713/100000)⟩, ⟨areaIndex (5,6,7),true,(204957/1000000)⟩, ⟨areaIndex (2,6,7),true,(23197/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 54,[318, 30, 6],⟨areaIndex (3,5,6),true,(198783/500000)⟩⟩, .regular ⟨.polynomial 5,[319, 16, 308],⟨areaIndex (3,5,7),true,(589/1600)⟩⟩,
   .regular ⟨.polynomial 8,[7, 327, 349, 330, 296],⟨areaIndex (0,2,7),true,(112443/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 329, 21, 28, 254],⟨areaIndex (1,2,4),true,(342169/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 329, 0, 332, 298],⟨areaIndex (1,2,7),true,(14801/100000)⟩⟩, .regular ⟨.polynomial 10,[30, 329, 5, 331, 256],⟨areaIndex (2,4,6),true,(45571/200000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 331, 334, 332, 300],⟨areaIndex (2,5,7),true,(2903/10000)⟩⟩, .regular ⟨.polynomial 12,[7, 332, 335, 1, 301],⟨areaIndex (2,6,7),true,(29/250)⟩⟩,
   .regular ⟨.polynomial 45,[12, 315, 17, 326, 249],⟨areaIndex (0,5,8),true,(180169/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 316, 327, 19, 250],⟨areaIndex (5,6,8),true,(4579/40000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 1, 331, 355, 11, 353, 26],⟨areaIndex (0,3,8),true,(51791/200000)⟩⟩, .regular ⟨.polynomial 49,[323, 338, 317, 36, 321, 339, 262],⟨areaIndex (4,7,9),true,(667/6250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(667/6250)⟩, ⟨areaIndex (0,3,8),true,(51791/200000)⟩, ⟨areaIndex (5,6,8),true,(4579/40000)⟩,
   ⟨areaIndex (0,5,8),true,(180169/1000000)⟩, ⟨areaIndex (2,6,7),true,(29/250)⟩, ⟨areaIndex (2,5,7),true,(2903/10000)⟩,
   ⟨areaIndex (2,4,6),true,(45571/200000)⟩, ⟨areaIndex (1,2,7),true,(14801/100000)⟩, ⟨areaIndex (1,2,4),true,(342169/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(112443/500000)⟩, ⟨areaIndex (3,5,7),true,(589/1600)⟩, ⟨areaIndex (3,5,6),true,(198783/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[330, 34, 317, 37, 32, 286, 28],⟨areaIndex (3,8,9),true,(204721/1000000)⟩⟩, .regular ⟨.polynomial 50,[365, 319, 347, 16, 258, 33, 308],⟨areaIndex (0,3,7),true,(26873/200000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 320, 339, 34, 342, 324, 304],⟨areaIndex (3,4,7),true,(168549/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 5, 336, 22, 16, 324, 31],⟨areaIndex (3,6,8),true,(190727/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 2, 344],⟨areaIndex (0,2,3),true,(452251/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 8, 335],⟨areaIndex (0,3,5),true,(133031/250000)⟩⟩,
   .regular ⟨.polynomial 51,[361, 9, 329],⟨areaIndex (0,4,5),true,(366169/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 353, 347],⟨areaIndex (1,2,3),true,(33401/100000)⟩⟩,
   .regular ⟨.polynomial 28,[348, 345, 5],⟨areaIndex (2,3,4),true,(354549/1000000)⟩⟩, .regular ⟨.polynomial 57,[349, 14, 19],⟨areaIndex (2,3,5),true,(30057/40000)⟩⟩,
   .regular ⟨.polynomial 29,[350, 14, 339],⟨areaIndex (2,3,6),true,(151/500)⟩⟩, .regular ⟨.polynomial 52,[348, 345, 11],⟨areaIndex (2,4,9),true,(3659/12500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(3659/12500)⟩, ⟨areaIndex (2,3,6),true,(151/500)⟩, ⟨areaIndex (2,3,5),true,(30057/40000)⟩,
   ⟨areaIndex (2,3,4),true,(354549/1000000)⟩, ⟨areaIndex (1,2,3),true,(33401/100000)⟩, ⟨areaIndex (0,4,5),true,(366169/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(133031/250000)⟩, ⟨areaIndex (0,2,3),true,(452251/1000000)⟩, ⟨areaIndex (3,6,8),true,(190727/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(168549/1000000)⟩, ⟨areaIndex (0,3,7),true,(26873/200000)⟩, ⟨areaIndex (3,8,9),true,(204721/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[342, 8, 14],⟨areaIndex (3,5,6),true,(199101/500000)⟩⟩, .regular ⟨.polynomial 33,[343, 12, 330],⟨areaIndex (3,5,9),true,(390721/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[337, 335, 16],⟨areaIndex (4,5,6),true,(12019/40000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(33401/100000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(366169/1000000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(645451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[330, 341, 21, 373, 16, 15, 28],⟨areaIndex (3,7,8),true,(22807/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[325, 16, 356, 359, 14, 378],⟨areaIndex (0,2,7),true,(224949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[326, 17, 357, 360, 12, 28],⟨areaIndex (1,2,7),true,(148039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[327, 18, 358, 361, 11, 359],⟨areaIndex (2,5,7),true,(290449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[328, 19, 359, 362, 11, 28],⟨areaIndex (2,6,7),true,(29001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[329, 20, 360, 363, 359, 10, 8],⟨areaIndex (5,6,7),true,(205243/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(205243/1000000)⟩, ⟨areaIndex (2,6,7),true,(29001/250000)⟩, ⟨areaIndex (2,5,7),true,(290449/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(148039/1000000)⟩, ⟨areaIndex (0,2,7),true,(224949/1000000)⟩, ⟨areaIndex (3,7,8),true,(22807/125000)⟩,
   ⟨areaIndex (2,4,5),false,(645451/1000000)⟩, ⟨areaIndex (0,2,5),true,(366169/1000000)⟩, ⟨areaIndex (1,2,5),true,(33401/100000)⟩,
   ⟨areaIndex (4,5,6),true,(12019/40000)⟩, ⟨areaIndex (3,5,9),true,(390721/1000000)⟩, ⟨areaIndex (3,5,6),true,(199101/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[327, 24, 358, 361, 7, 17, 39],⟨areaIndex (0,5,7),true,(6532/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[278, 344, 6, 355, 19, 0],⟨areaIndex (0,5,8),true,(90263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[279, 345, 7, 356, 15, 362, 3],⟨areaIndex (2,6,8),true,(137079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[280, 346, 8, 357, 14, 3],⟨areaIndex (5,6,8),true,(2293/20000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 26, 368],⟨areaIndex (0,2,3),true,(226157/500000)⟩⟩, .regular ⟨.polynomial 40,[30, 3, 359],⟨areaIndex (0,3,5),true,(532481/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 380, 348],⟨areaIndex (0,5,9),true,(37753/62500)⟩⟩, .regular ⟨.polynomial 41,[10, 377, 371],⟨areaIndex (1,2,3),true,(334039/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[372, 10, 42],⟨areaIndex (2,3,5),true,(375787/500000)⟩⟩, .regular ⟨.polynomial 42,[373, 10, 362],⟨areaIndex (2,3,6),true,(75501/250000)⟩⟩,
   .regular ⟨.polynomial 54,[364, 30, 6],⟨areaIndex (3,5,6),true,(398377/1000000)⟩⟩, .regular ⟨.polynomial 5,[365, 16, 354],⟨areaIndex (3,5,7),true,(46057/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(46057/125000)⟩, ⟨areaIndex (3,5,6),true,(398377/1000000)⟩, ⟨areaIndex (2,3,6),true,(75501/250000)⟩,
   ⟨areaIndex (2,3,5),true,(375787/500000)⟩, ⟨areaIndex (1,2,3),true,(334039/1000000)⟩, ⟨areaIndex (0,5,9),true,(37753/62500)⟩,
   ⟨areaIndex (0,3,5),true,(532481/1000000)⟩, ⟨areaIndex (0,2,3),true,(226157/500000)⟩, ⟨areaIndex (5,6,8),true,(2293/20000)⟩,
   ⟨areaIndex (2,6,8),true,(137079/1000000)⟩, ⟨areaIndex (0,5,8),true,(90263/500000)⟩, ⟨areaIndex (0,5,7),true,(6532/15625)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[7, 373, 395, 376, 342],⟨areaIndex (0,2,7),true,(224963/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 375, 21, 28, 300],⟨areaIndex (1,2,4),true,(85603/250000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 375, 0, 378, 344],⟨areaIndex (1,2,7),true,(148099/1000000)⟩⟩, .regular ⟨.polynomial 10,[30, 375, 5, 377, 302],⟨areaIndex (2,4,6),true,(56971/250000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 377, 380, 378, 346],⟨areaIndex (2,5,7),true,(145241/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 378, 381, 1, 347],⟨areaIndex (2,6,7),true,(116011/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 361, 17, 372, 295],⟨areaIndex (0,5,8),true,(90297/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 362, 373, 19, 296],⟨areaIndex (5,6,8),true,(114683/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 1, 377, 401, 11, 399, 26],⟨areaIndex (0,3,8),true,(259417/1000000)⟩⟩, .regular ⟨.polynomial 49,[369, 384, 363, 36, 367, 385, 308],⟨areaIndex (4,7,9),true,(6671/62500)⟩⟩,
   .regular ⟨.polynomial 56,[376, 34, 363, 37, 32, 332, 28],⟨areaIndex (3,8,9),true,(40981/200000)⟩⟩, .regular ⟨.polynomial 50,[411, 365, 393, 16, 304, 33, 354],⟨areaIndex (0,3,7),true,(13451/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(13451/100000)⟩, ⟨areaIndex (3,8,9),true,(40981/200000)⟩, ⟨areaIndex (4,7,9),true,(6671/62500)⟩,
   ⟨areaIndex (0,3,8),true,(259417/1000000)⟩, ⟨areaIndex (5,6,8),true,(114683/1000000)⟩, ⟨areaIndex (0,5,8),true,(90297/500000)⟩,
   ⟨areaIndex (2,6,7),true,(116011/1000000)⟩, ⟨areaIndex (2,5,7),true,(145241/500000)⟩, ⟨areaIndex (2,4,6),true,(56971/250000)⟩,
   ⟨areaIndex (1,2,7),true,(148099/1000000)⟩, ⟨areaIndex (1,2,4),true,(85603/250000)⟩, ⟨areaIndex (0,2,7),true,(224963/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[39, 366, 385, 34, 388, 370, 350],⟨areaIndex (3,4,7),true,(168629/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 5, 382, 22, 16, 370, 31],⟨areaIndex (3,6,8),true,(191037/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 2, 390],⟨areaIndex (0,2,3),true,(452473/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 8, 381],⟨areaIndex (0,3,5),true,(533011/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[407, 9, 375],⟨areaIndex (0,4,5),true,(183297/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 399, 393],⟨areaIndex (1,2,3),true,(334099/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[394, 391, 5],⟨areaIndex (2,3,4),true,(354629/1000000)⟩⟩, .regular ⟨.polynomial 57,[395, 14, 19],⟨areaIndex (2,3,5),true,(375969/500000)⟩⟩,
   .regular ⟨.polynomial 29,[396, 14, 385],⟨areaIndex (2,3,6),true,(302011/1000000)⟩⟩, .regular ⟨.polynomial 52,[394, 391, 11],⟨areaIndex (2,4,9),true,(4574/15625)⟩⟩,
   .regular ⟨.polynomial 31,[388, 8, 14],⟨areaIndex (3,5,6),true,(1246/3125)⟩⟩, .regular ⟨.polynomial 33,[389, 12, 376],⟨areaIndex (3,5,9),true,(78181/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(78181/200000)⟩, ⟨areaIndex (3,5,6),true,(1246/3125)⟩, ⟨areaIndex (2,4,9),true,(4574/15625)⟩,
   ⟨areaIndex (2,3,6),true,(302011/1000000)⟩, ⟨areaIndex (2,3,5),true,(375969/500000)⟩, ⟨areaIndex (2,3,4),true,(354629/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(334099/1000000)⟩, ⟨areaIndex (0,4,5),true,(183297/500000)⟩, ⟨areaIndex (0,3,5),true,(533011/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(452473/1000000)⟩, ⟨areaIndex (3,6,8),true,(191037/1000000)⟩, ⟨areaIndex (3,4,7),true,(168629/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 53,[383, 381, 16],⟨areaIndex (4,5,6),true,(300683/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(334099/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(183297/500000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(645371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[376, 387, 21, 419, 16, 15, 28],⟨areaIndex (3,7,8),true,(45659/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[371, 16, 402, 405, 14, 424],⟨areaIndex (0,2,7),true,(112499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[372, 17, 403, 406, 12, 28],⟨areaIndex (1,2,7),true,(9257/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[373, 18, 404, 407, 11, 405],⟨areaIndex (2,5,7),true,(145281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[374, 19, 405, 408, 11, 28],⟨areaIndex (2,6,7),true,(116013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[375, 20, 406, 409, 405, 10, 8],⟨areaIndex (5,6,7),true,(102701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[373, 24, 404, 407, 7, 17, 39],⟨areaIndex (0,5,7),true,(418581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[324, 390, 6, 401, 19, 0],⟨areaIndex (0,5,8),true,(45199/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(45199/250000)⟩, ⟨areaIndex (0,5,7),true,(418581/1000000)⟩, ⟨areaIndex (5,6,7),true,(102701/500000)⟩,
   ⟨areaIndex (2,6,7),true,(116013/1000000)⟩, ⟨areaIndex (2,5,7),true,(145281/500000)⟩, ⟨areaIndex (1,2,7),true,(9257/62500)⟩,
   ⟨areaIndex (0,2,7),true,(112499/500000)⟩, ⟨areaIndex (3,7,8),true,(45659/250000)⟩, ⟨areaIndex (2,4,5),false,(645371/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(183297/500000)⟩, ⟨areaIndex (1,2,5),true,(334099/1000000)⟩, ⟨areaIndex (4,5,6),true,(300683/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[325, 391, 7, 402, 15, 408, 3],⟨areaIndex (2,6,8),true,(137083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[326, 392, 8, 403, 14, 3],⟨areaIndex (5,6,8),true,(114779/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 26, 414],⟨areaIndex (0,2,3),true,(113127/250000)⟩⟩, .regular ⟨.polynomial 40,[30, 3, 405],⟨areaIndex (0,3,5),true,(533213/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 426, 394],⟨areaIndex (0,5,9),true,(604581/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 423, 417],⟨areaIndex (1,2,3),true,(10441/31250)⟩⟩,
   .regular ⟨.polynomial 58,[418, 10, 42],⟨areaIndex (2,3,5),true,(376009/500000)⟩⟩, .regular ⟨.polynomial 42,[419, 10, 408],⟨areaIndex (2,3,6),true,(302013/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[410, 30, 6],⟨areaIndex (3,5,6),true,(12463/31250)⟩⟩, .regular ⟨.polynomial 5,[411, 16, 400],⟨areaIndex (3,5,7),true,(92159/250000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 419, 441, 422, 388],⟨areaIndex (0,2,7),true,(112503/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 421, 21, 28, 346],⟨areaIndex (1,2,4),true,(342523/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(342523/1000000)⟩, ⟨areaIndex (0,2,7),true,(112503/500000)⟩, ⟨areaIndex (3,5,7),true,(92159/250000)⟩,
   ⟨areaIndex (3,5,6),true,(12463/31250)⟩, ⟨areaIndex (2,3,6),true,(302013/1000000)⟩, ⟨areaIndex (2,3,5),true,(376009/500000)⟩,
   ⟨areaIndex (1,2,3),true,(10441/31250)⟩, ⟨areaIndex (0,5,9),true,(604581/1000000)⟩, ⟨areaIndex (0,3,5),true,(533213/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(113127/250000)⟩, ⟨areaIndex (5,6,8),true,(114779/1000000)⟩, ⟨areaIndex (2,6,8),true,(137083/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 9,[6, 421, 0, 424, 390],⟨areaIndex (1,2,7),true,(148139/1000000)⟩⟩, .regular ⟨.polynomial 10,[30, 421, 5, 423, 348],⟨areaIndex (2,4,6),true,(113949/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 423, 426, 424, 392],⟨areaIndex (2,5,7),true,(290579/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 424, 427, 1, 393],⟨areaIndex (2,6,7),true,(7251/62500)⟩⟩,
   .regular ⟨.polynomial 45,[12, 407, 17, 418, 341],⟨areaIndex (0,5,8),true,(90417/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 408, 419, 19, 342],⟨areaIndex (5,6,8),true,(114797/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[420, 32, 407, 35, 30, 376, 26],⟨areaIndex (3,8,9),true,(204997/1000000)⟩⟩, .regular ⟨.polynomial 50,[455, 409, 437, 14, 348, 31, 398],⟨areaIndex (0,3,7),true,(134589/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 410, 429, 32, 432, 414, 394],⟨areaIndex (3,4,7),true,(42167/250000)⟩⟩, .regular ⟨.polynomial 23,[38, 3, 426, 20, 14, 414, 29],⟨areaIndex (3,6,8),true,(95601/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 440, 434],⟨areaIndex (1,2,3),true,(334139/1000000)⟩⟩, .regular ⟨.polynomial 28,[435, 432, 2],⟨areaIndex (2,3,4),true,(88667/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(88667/250000)⟩, ⟨areaIndex (1,2,3),true,(334139/1000000)⟩, ⟨areaIndex (3,6,8),true,(95601/500000)⟩,
   ⟨areaIndex (3,4,7),true,(42167/250000)⟩, ⟨areaIndex (0,3,7),true,(134589/1000000)⟩, ⟨areaIndex (3,8,9),true,(204997/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(114797/1000000)⟩, ⟨areaIndex (0,5,8),true,(90417/500000)⟩, ⟨areaIndex (2,6,7),true,(7251/62500)⟩,
   ⟨areaIndex (2,5,7),true,(290579/1000000)⟩, ⟨areaIndex (2,4,6),true,(113949/500000)⟩, ⟨areaIndex (1,2,7),true,(148139/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 57,[436, 9, 14],⟨areaIndex (2,3,5),true,(150443/200000)⟩⟩, .regular ⟨.polynomial 29,[437, 9, 426],⟨areaIndex (2,3,6),true,(4719/15625)⟩⟩,
   .regular ⟨.polynomial 31,[428, 4, 8],⟨areaIndex (3,5,6),true,(398999/1000000)⟩⟩, .regular ⟨.polynomial 33,[429, 8, 416],⟨areaIndex (3,5,9),true,(390997/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[423, 421, 10],⟨areaIndex (4,5,6),true,(300797/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(334139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[414, 425, 13, 457, 19, 439, 15],⟨areaIndex (2,7,8),true,(36459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[415, 426, 14, 458, 11, 10, 21],⟨areaIndex (3,7,8),true,(182733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[410, 11, 441, 444, 9, 20],⟨areaIndex (1,2,7),true,(29629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[411, 12, 442, 445, 8, 443],⟨areaIndex (2,5,7),true,(145311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[412, 13, 443, 446, 8, 20],⟨areaIndex (2,6,7),true,(116017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[413, 14, 444, 447, 443, 8, 6],⟨areaIndex (5,6,7),true,(12843/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(12843/62500)⟩, ⟨areaIndex (2,6,7),true,(116017/1000000)⟩, ⟨areaIndex (2,5,7),true,(145311/500000)⟩,
   ⟨areaIndex (1,2,7),true,(29629/200000)⟩, ⟨areaIndex (3,7,8),true,(182733/1000000)⟩, ⟨areaIndex (2,7,8),true,(36459/250000)⟩,
   ⟨areaIndex (1,2,5),true,(334139/1000000)⟩, ⟨areaIndex (4,5,6),true,(300797/1000000)⟩, ⟨areaIndex (3,5,9),true,(390997/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(398999/1000000)⟩, ⟨areaIndex (2,3,6),true,(4719/15625)⟩, ⟨areaIndex (2,3,5),true,(150443/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[361, 427, 4, 438, 9, 0],⟨areaIndex (5,6,8),true,(3589/31250)⟩⟩, .regular ⟨.polynomial 41,[4, 455, 449],⟨areaIndex (1,2,3),true,(66829/200000)⟩⟩,
   .regular ⟨.polynomial 58,[450, 4, 28],⟨areaIndex (2,3,5),true,(376129/500000)⟩⟩, .regular ⟨.polynomial 42,[451, 4, 440],⟨areaIndex (2,3,6),true,(302017/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 446, 428],⟨areaIndex (2,8,9),true,(82959/250000)⟩⟩, .regular ⟨.polynomial 54,[443, 19, 4],⟨areaIndex (3,5,6),true,(7981/20000)⟩⟩,
   .regular ⟨.polynomial 5,[444, 10, 433],⟨areaIndex (3,5,7),true,(368733/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 453, 13, 19, 378],⟨areaIndex (1,2,4),true,(171287/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 453, 0, 456, 422],⟨areaIndex (1,2,7),true,(74079/500000)⟩⟩, .regular ⟨.polynomial 10,[21, 453, 5, 455, 380],⟨areaIndex (2,4,6),true,(3561/15625)⟩⟩,
   .regular ⟨.polynomial 11,[7, 455, 458, 456, 424],⟨areaIndex (2,5,7),true,(36329/125000)⟩⟩, .regular ⟨.polynomial 55,[5, 438, 449, 11, 372],⟨areaIndex (5,6,8),true,(57429/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(57429/500000)⟩, ⟨areaIndex (2,5,7),true,(36329/125000)⟩, ⟨areaIndex (2,4,6),true,(3561/15625)⟩,
   ⟨areaIndex (1,2,7),true,(74079/500000)⟩, ⟨areaIndex (1,2,4),true,(171287/500000)⟩, ⟨areaIndex (3,5,7),true,(368733/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(7981/20000)⟩, ⟨areaIndex (2,8,9),true,(82959/250000)⟩, ⟨areaIndex (2,3,6),true,(302017/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(376129/500000)⟩, ⟨areaIndex (1,2,3),true,(66829/200000)⟩, ⟨areaIndex (5,6,8),true,(3589/31250)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[444, 459, 438, 24, 442, 460, 383],⟨areaIndex (4,7,9),true,(26687/250000)⟩⟩, .regular ⟨.polynomial 22,[25, 439, 458, 21, 461, 443, 423],⟨areaIndex (3,4,7),true,(10543/62500)⟩⟩,
   .regular ⟨.polynomial 27,[5, 468, 462],⟨areaIndex (1,2,3),true,(167079/500000)⟩⟩, .regular ⟨.polynomial 28,[463, 460, 1],⟨areaIndex (2,3,4),true,(5542/15625)⟩⟩,
   .regular ⟨.polynomial 57,[464, 5, 9],⟨areaIndex (2,3,5),true,(150473/200000)⟩⟩, .regular ⟨.polynomial 52,[462, 459, 4],⟨areaIndex (2,4,9),true,(73187/250000)⟩⟩,
   .regular ⟨.polynomial 53,[449, 447, 6],⟨areaIndex (4,5,6),true,(150429/500000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (3,4,5),false,(49527/200000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,5),false,(10083/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[435, 7, 466, 469, 0, 1],⟨areaIndex (4,5,7),false,(83393/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(83393/200000)⟩, ⟨areaIndex (2,4,5),false,(10083/15625)⟩, ⟨areaIndex (3,4,5),false,(49527/200000)⟩,
   ⟨areaIndex (4,5,6),true,(150429/500000)⟩, ⟨areaIndex (2,4,9),true,(73187/250000)⟩, ⟨areaIndex (2,3,5),true,(150473/200000)⟩,
   ⟨areaIndex (2,3,4),true,(5542/15625)⟩, ⟨areaIndex (1,2,3),true,(167079/500000)⟩, ⟨areaIndex (3,4,7),true,(10543/62500)⟩,
   ⟨areaIndex (4,7,9),true,(26687/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(167079/500000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(10083/15625)⟩, ⟨areaIndex (2,4,6),true,(3561/15625)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(73187/250000)⟩, ⟨areaIndex (2,8,9),true,(82959/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(150429/500000)⟩, ⟨areaIndex (4,5,7),false,(83393/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlStage1
