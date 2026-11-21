module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmmpmmpLHLLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlllStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((168001/1000000),(126053/500000)), ((120627/1000000),(85859/500000)), ((606841/1000000),(673943/1000000)), ((21397/25000),(907/1000)), ((120627/1000000),(137477/500000)), ((21397/25000),(232783/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((295719/500000),(621133/1000000)), ((190311/500000),(205237/500000)), ((727171/1000000),(195823/250000)), ((784187/1000000),(102573/125000)), ((856917/1000000),(91687/100000)), ((680741/2000000),(386649/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(91359083573/500000000000)⟩, ⟨areaIndex (3,5,7),false,(67029677273/125000000000)⟩, ⟨areaIndex (2,5,8),false,(165565796919/250000000000)⟩,
   ⟨areaIndex (2,3,7),false,(104334978009/500000000000)⟩, ⟨areaIndex (2,3,5),false,(229121928247/250000000000)⟩, ⟨areaIndex (1,2,8),false,(14188820517/31250000000)⟩,
   ⟨areaIndex (1,2,5),false,(32200639607/62500000000)⟩, ⟨areaIndex (1,2,4),false,(138329/250000)⟩, ⟨areaIndex (1,2,3),false,(125464403/250000000)⟩,
   ⟨areaIndex (0,8,9),false,(945983347051/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(25609408089/50000000000)⟩, ⟨areaIndex (0,3,5),false,(763131/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(290297190853/500000000000)⟩, ⟨areaIndex (0,2,3),false,(346733613521/500000000000)⟩, ⟨areaIndex (5,7,8),true,(279355438257/1000000000000)⟩,
   ⟨areaIndex (4,7,8),true,(38376750123/200000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(469231/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(771988206003/2000000000000)⟩, ⟨areaIndex (2,5,8),true,(574054119981/1000000000000)⟩,
   ⟨areaIndex (2,5,7),true,(89847243443/500000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(148269119733/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(21397/25000)⟩, ⟨areaIndex (1,5,7),true,(106147400549/250000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(21397/25000)⟩, ⟨areaIndex (1,3,4),true,(183661737/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(296206066143/2000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(219523471677/500000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(497127585333/2000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(496092383597/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(14193365399/62500000000)⟩, ⟨areaIndex (0,2,5),true,(183197408967/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(329510657187/2000000000000)⟩, ⟨areaIndex (0,1,8),true,(196494123793/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(25002001761/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(250977780133/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) true false
      [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12])] (91359083573/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (67029677273/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (165565796919/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (104334978009/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (229121928247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (14188820517/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (32200639607/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (138329/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (125464403/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (945983347051/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (25609408089/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (763131/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (290297190853/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (346733613521/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (279355438257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) true true
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (38376750123/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (469231/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (771988206003/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (574054119981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (89847243443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (148269119733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (21397/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (106147400549/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (21397/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (183661737/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (296206066143/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (219523471677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (497127585333/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (496092383597/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (14193365399/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (183197408967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (329510657187/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (196494123793/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (25002001761/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (250977780133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,8) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,7) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 2 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 3 0 1 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 8 0 1 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 9 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1319259/2000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 9 1 2 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 8 0 1 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 8 1 3 7 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 9 1 2 3 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,3,5,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,5,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,4,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[37, 35, 18],⟨areaIndex (0,3,5),true,(312523/500000)⟩⟩, .regular ⟨.polynomial 1,[26, 22, 16],⟨areaIndex (2,4,8),true,(377883/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 18, 16],⟨areaIndex (3,5,7),true,(93071/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 21, 19],⟨areaIndex (5,7,8),false,(175119/500000)⟩⟩,
   .regular ⟨.polynomial 3,[32, 25, 31, 28, 6],⟨areaIndex (2,3,7),true,(160419/1000000)⟩⟩, .regular ⟨.polynomial 4,[51, 23, 42, 36, 16],⟨areaIndex (1,3,8),true,(16861/125000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 23, 32, 3, 10],⟨areaIndex (3,7,9),true,(64677/500000)⟩⟩, .regular ⟨.polynomial 6,[25, 0, 24, 23, 8],⟨areaIndex (3,8,9),true,(25953/250000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 24, 29, 5, 4],⟨areaIndex (2,3,7),true,(85641/500000)⟩⟩, .regular ⟨.polynomial 8,[32, 25, 30, 27, 5],⟨areaIndex (2,3,8),true,(1417/8000)⟩⟩,
   .regular ⟨.polynomial 9,[50, 4, 31, 56, 49, 40, 18],⟨areaIndex (0,7,8),true,(99739/500000)⟩⟩, .regular ⟨.polynomial 10,[36, 5, 32, 43, 9, 41, 19],⟨areaIndex (4,7,8),true,(5779/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(5779/25000)⟩, ⟨areaIndex (0,7,8),true,(99739/500000)⟩, ⟨areaIndex (2,3,8),true,(1417/8000)⟩,
   ⟨areaIndex (2,3,7),true,(85641/500000)⟩, ⟨areaIndex (3,8,9),true,(25953/250000)⟩, ⟨areaIndex (3,7,9),true,(64677/500000)⟩,
   ⟨areaIndex (1,3,8),true,(16861/125000)⟩, ⟨areaIndex (2,3,7),true,(160419/1000000)⟩, ⟨areaIndex (5,7,8),false,(175119/500000)⟩,
   ⟨areaIndex (3,5,7),true,(93071/200000)⟩, ⟨areaIndex (2,4,8),true,(377883/1000000)⟩, ⟨areaIndex (0,3,5),true,(312523/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[36, 6, 33, 43, 35, 42, 20],⟨areaIndex (5,7,8),true,(313281/1000000)⟩⟩, .regular ⟨.polynomial 11,[37, 7, 34, 44, 36, 43, 9],⟨areaIndex (1,2,3),true,(448901/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[58, 40, 48, 0, 56, 5, 27],⟨areaIndex (1,7,9),true,(117659/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 36, 33, 55, 52, 39, 18],⟨areaIndex (0,5,8),true,(459867/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 37, 46, 55, 60, 6, 21],⟨areaIndex (0,3,7),true,(201787/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 9, 4, 43, 38, 34, 19],⟨areaIndex (3,7,9),true,(138053/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 1, 9],⟨areaIndex (0,2,3),true,(300081/500000)⟩⟩, .regular ⟨.polynomial 17,[59, 8, 40],⟨areaIndex (0,2,8),true,(519571/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 4, 38],⟨areaIndex (0,3,5),true,(645867/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 55, 3],⟨areaIndex (0,3,9),true,(10821/25000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 43, 10],⟨areaIndex (2,4,8),true,(10429/25000)⟩⟩, .regular ⟨.polynomial 21,[47, 44, 10],⟨areaIndex (2,5,8),true,(23439/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23439/40000)⟩, ⟨areaIndex (2,4,8),true,(10429/25000)⟩, ⟨areaIndex (0,3,9),true,(10821/25000)⟩,
   ⟨areaIndex (0,3,5),true,(645867/1000000)⟩, ⟨areaIndex (0,2,8),true,(519571/1000000)⟩, ⟨areaIndex (0,2,3),true,(300081/500000)⟩,
   ⟨areaIndex (3,7,9),true,(138053/1000000)⟩, ⟨areaIndex (0,3,7),true,(201787/1000000)⟩, ⟨areaIndex (0,5,8),true,(459867/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(117659/1000000)⟩, ⟨areaIndex (1,2,3),true,(448901/1000000)⟩, ⟨areaIndex (5,7,8),true,(313281/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[42, 40, 11],⟨areaIndex (3,5,7),true,(499281/1000000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (3,5,9),false,(56663/100000)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (1,2,5),true,(448901/1000000)⟩⟩, .regular ⟨.polynomial 25,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[40, 49, 17, 68, 6, 54, 20],⟨areaIndex (3,7,9),true,(9479/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[40, 47, 13, 66, 73, 59, 58],⟨areaIndex (1,7,8),true,(13731/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[41, 48, 14, 67, 11, 58],⟨areaIndex (2,3,8),true,(88721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[42, 49, 15, 68, 72, 3],⟨areaIndex (2,5,8),false,(160321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[43, 50, 16, 69, 70, 58, 54],⟨areaIndex (2,8,9),true,(9229/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[44, 51, 17, 70, 11, 50],⟨areaIndex (3,8,9),true,(27483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[44, 5, 68, 17, 81, 20, 67],⟨areaIndex (1,2,7),true,(179331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[43, 26, 65, 0, 78, 15, 72],⟨areaIndex (0,7,8),true,(20737/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20737/100000)⟩, ⟨areaIndex (1,2,7),true,(179331/1000000)⟩, ⟨areaIndex (3,8,9),true,(27483/250000)⟩,
   ⟨areaIndex (2,8,9),true,(9229/62500)⟩, ⟨areaIndex (2,5,8),false,(160321/250000)⟩, ⟨areaIndex (2,3,8),true,(88721/500000)⟩,
   ⟨areaIndex (1,7,8),true,(13731/100000)⟩, ⟨areaIndex (3,7,9),true,(9479/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(448901/1000000)⟩, ⟨areaIndex (3,5,9),false,(56663/100000)⟩, ⟨areaIndex (3,5,7),true,(499281/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[41, 57, 6, 1, 9, 4],⟨areaIndex (2,5,7),false,(4481/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[9, 55, 13, 6, 45, 43],⟨areaIndex (1,2,8),false,(453757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[10, 56, 14, 7, 10],⟨areaIndex (2,5,8),false,(318279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 26, 60, 63, 65, 56, 5],⟨areaIndex (3,7,9),true,(76373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[41, 27, 56, 58, 12, 3],⟨areaIndex (2,5,8),false,(315627/500000)⟩⟩, .regular ⟨.polynomial 26,[81, 5, 62],⟨areaIndex (0,2,8),true,(527463/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 76, 2],⟨areaIndex (0,3,9),true,(447533/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 13, 64],⟨areaIndex (1,2,8),true,(409641/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[74, 29, 4],⟨areaIndex (1,3,9),true,(72681/200000)⟩⟩, .regular ⟨.polynomial 30,[82, 62, 2, 63, 56],⟨areaIndex (3,8,9),true,(55861/500000)⟩⟩,
   .regular ⟨.polynomial 7,[70, 62, 67, 21, 42],⟨areaIndex (2,3,7),true,(18029/100000)⟩⟩, .regular ⟨.polynomial 8,[23, 63, 68, 65, 43],⟨areaIndex (2,3,8),true,(18029/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(18029/100000)⟩, ⟨areaIndex (2,3,7),true,(18029/100000)⟩, ⟨areaIndex (3,8,9),true,(55861/500000)⟩,
   ⟨areaIndex (1,3,9),true,(72681/200000)⟩, ⟨areaIndex (1,2,8),true,(409641/1000000)⟩, ⟨areaIndex (0,3,9),true,(447533/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(527463/1000000)⟩, ⟨areaIndex (2,5,8),false,(315627/500000)⟩, ⟨areaIndex (3,7,9),true,(76373/500000)⟩,
   ⟨areaIndex (2,5,8),false,(318279/500000)⟩, ⟨areaIndex (1,2,8),false,(453757/1000000)⟩, ⟨areaIndex (2,5,7),false,(4481/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[69, 90, 18, 86, 4, 82, 57],⟨areaIndex (1,2,7),true,(23137/125000)⟩⟩, .regular ⟨.polynomial 10,[74, 43, 70, 81, 26, 79, 57],⟨areaIndex (4,7,8),true,(238439/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[74, 44, 71, 81, 26, 80, 58],⟨areaIndex (5,7,8),true,(31549/100000)⟩⟩, .regular ⟨.polynomial 13,[30, 72, 69, 91, 88, 75, 54],⟨areaIndex (0,5,8),true,(469147/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[98, 73, 82, 10, 96, 4, 14],⟨areaIndex (0,3,7),true,(41843/200000)⟩⟩, .regular ⟨.polynomial 32,[97, 20, 87, 9, 95, 74, 65],⟨areaIndex (1,7,9),true,(123801/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[84, 21, 0, 6, 9, 75, 16],⟨areaIndex (3,7,9),true,(30787/200000)⟩⟩, .regular ⟨.polynomial 18,[92, 3, 73],⟨areaIndex (0,3,5),true,(655147/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 90, 1],⟨areaIndex (0,3,9),true,(9123/20000)⟩⟩, .regular ⟨.polynomial 34,[8, 87, 10],⟨areaIndex (1,2,3),true,(229193/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 28, 79],⟨areaIndex (1,2,8),true,(207703/500000)⟩⟩, .regular ⟨.polynomial 20,[84, 80, 9],⟨areaIndex (2,4,8),true,(424439/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(424439/1000000)⟩, ⟨areaIndex (1,2,8),true,(207703/500000)⟩, ⟨areaIndex (1,2,3),true,(229193/500000)⟩,
   ⟨areaIndex (0,3,9),true,(9123/20000)⟩, ⟨areaIndex (0,3,5),true,(655147/1000000)⟩, ⟨areaIndex (3,7,9),true,(30787/200000)⟩,
   ⟨areaIndex (1,7,9),true,(123801/1000000)⟩, ⟨areaIndex (0,3,7),true,(41843/200000)⟩, ⟨areaIndex (0,5,8),true,(469147/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31549/100000)⟩, ⟨areaIndex (4,7,8),true,(238439/1000000)⟩, ⟨areaIndex (1,2,7),true,(23137/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[84, 81, 9],⟨areaIndex (2,5,8),true,(73523/125000)⟩⟩, .regular ⟨.polynomial 22,[79, 77, 10],⟨areaIndex (3,5,7),true,(50149/100000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 7, 62],⟨areaIndex (3,5,9),true,(236353/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(229193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[76, 85, 28, 104, 7, 90, 18],⟨areaIndex (3,7,9),true,(39623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[73, 18, 95, 16, 108, 23, 102],⟨areaIndex (0,7,8),true,(21069/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[28, 87, 36, 17, 2, 25],⟨areaIndex (2,5,7),false,(43381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[39, 85, 6, 19, 75, 73],⟨areaIndex (1,2,8),false,(113431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[27, 17, 89, 92, 4, 9],⟨areaIndex (1,2,7),true,(92891/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[70, 18, 85, 87, 41, 2],⟨areaIndex (2,5,8),false,(126003/200000)⟩⟩,
   .regular ⟨.polynomial 26,[110, 4, 91],⟨areaIndex (0,2,8),true,(530783/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 105, 6],⟨areaIndex (0,3,9),true,(460707/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(460707/1000000)⟩, ⟨areaIndex (0,2,8),true,(530783/1000000)⟩, ⟨areaIndex (2,5,8),false,(126003/200000)⟩,
   ⟨areaIndex (1,2,7),true,(92891/500000)⟩, ⟨areaIndex (1,2,8),false,(113431/250000)⟩, ⟨areaIndex (2,5,7),false,(43381/200000)⟩,
   ⟨areaIndex (0,7,8),true,(21069/100000)⟩, ⟨areaIndex (3,7,9),true,(39623/250000)⟩, ⟨areaIndex (1,2,5),true,(229193/500000)⟩,
   ⟨areaIndex (3,5,9),true,(236353/500000)⟩, ⟨areaIndex (3,5,7),true,(50149/100000)⟩, ⟨areaIndex (2,5,8),true,(73523/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 37,[3, 102, 25],⟨areaIndex (1,2,3),true,(7173/15625)⟩⟩, .regular ⟨.polynomial 30,[110, 10, 1, 91, 84],⟨areaIndex (3,8,9),true,(113751/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[98, 90, 95, 12, 70],⟨areaIndex (2,3,7),true,(180877/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 91, 96, 93, 71],⟨areaIndex (2,3,8),true,(180877/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 110, 1, 118, 106, 114, 86],⟨areaIndex (1,2,7),true,(18667/100000)⟩⟩, .regular ⟨.polynomial 10,[102, 71, 98, 109, 17, 107, 85],⟨areaIndex (4,7,8),true,(59947/250000)⟩⟩,
   .regular ⟨.polynomial 11,[102, 72, 99, 109, 17, 108, 86],⟨areaIndex (5,7,8),true,(315899/1000000)⟩⟩, .regular ⟨.polynomial 13,[23, 100, 97, 119, 116, 103, 82],⟨areaIndex (0,5,8),true,(473283/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[126, 101, 110, 9, 124, 4, 12],⟨areaIndex (0,3,7),true,(210073/1000000)⟩⟩, .regular ⟨.polynomial 18,[118, 1, 99],⟨areaIndex (0,3,5),true,(659283/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 116, 17],⟨areaIndex (0,3,9),true,(92313/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 113, 8],⟨areaIndex (1,2,3),true,(460547/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(460547/1000000)⟩, ⟨areaIndex (0,3,9),true,(92313/200000)⟩, ⟨areaIndex (0,3,5),true,(659283/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(210073/1000000)⟩, ⟨areaIndex (0,5,8),true,(473283/1000000)⟩, ⟨areaIndex (5,7,8),true,(315899/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59947/250000)⟩, ⟨areaIndex (1,2,7),true,(18667/100000)⟩, ⟨areaIndex (2,3,8),true,(180877/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(180877/1000000)⟩, ⟨areaIndex (3,8,9),true,(113751/1000000)⟩, ⟨areaIndex (1,2,3),true,(7173/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[7, 54, 105],⟨areaIndex (1,2,8),true,(20849/50000)⟩⟩, .regular ⟨.polynomial 20,[110, 106, 7],⟨areaIndex (2,4,8),true,(106447/250000)⟩⟩,
   .regular ⟨.polynomial 21,[110, 107, 7],⟨areaIndex (2,5,8),true,(588593/1000000)⟩⟩, .regular ⟨.polynomial 22,[105, 103, 8],⟨areaIndex (3,5,7),true,(501899/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 23, 88],⟨areaIndex (3,5,9),true,(59709/125000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(460547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[102, 111, 24, 130, 7, 116, 16],⟨areaIndex (3,7,9),true,(160153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[99, 16, 121, 14, 134, 20, 128],⟨areaIndex (0,7,8),true,(211427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[24, 113, 62, 15, 2, 22],⟨areaIndex (2,5,7),false,(107911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[65, 111, 6, 17, 101, 99],⟨areaIndex (1,2,8),false,(226859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[24, 15, 115, 118, 4, 9],⟨areaIndex (1,2,7),true,(37383/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[96, 16, 111, 113, 67, 2],⟨areaIndex (2,5,8),false,(629827/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(629827/1000000)⟩, ⟨areaIndex (1,2,7),true,(37383/200000)⟩, ⟨areaIndex (1,2,8),false,(226859/500000)⟩,
   ⟨areaIndex (2,5,7),false,(107911/500000)⟩, ⟨areaIndex (0,7,8),true,(211427/1000000)⟩, ⟨areaIndex (3,7,9),true,(160153/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(460547/1000000)⟩, ⟨areaIndex (3,5,9),true,(59709/125000)⟩, ⟨areaIndex (3,5,7),true,(501899/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(588593/1000000)⟩, ⟨areaIndex (2,4,8),true,(106447/250000)⟩, ⟨areaIndex (1,2,8),true,(20849/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[136, 4, 117],⟨areaIndex (0,2,8),true,(1661/3125)⟩⟩, .regular ⟨.polynomial 27,[16, 131, 6],⟨areaIndex (0,3,9),true,(231613/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 68, 119],⟨areaIndex (1,2,8),true,(16689/40000)⟩⟩, .regular ⟨.polynomial 39,[9, 120, 0, 123, 3],⟨areaIndex (1,2,7),true,(187041/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 11, 2, 118, 111],⟨areaIndex (3,8,9),true,(114663/1000000)⟩⟩, .regular ⟨.polynomial 7,[125, 117, 122, 13, 97],⟨areaIndex (2,3,7),true,(90493/500000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 118, 123, 120, 98],⟨areaIndex (2,3,8),true,(36197/200000)⟩⟩, .regular ⟨.polynomial 10,[128, 97, 124, 135, 17, 133, 111],⟨areaIndex (4,7,8),true,(120019/500000)⟩⟩,
   .regular ⟨.polynomial 11,[128, 98, 125, 135, 17, 134, 112],⟨areaIndex (5,7,8),true,(12639/40000)⟩⟩, .regular ⟨.polynomial 13,[23, 126, 123, 145, 142, 129, 108],⟨areaIndex (0,5,8),true,(237563/500000)⟩⟩,
   .regular ⟨.polynomial 14,[152, 127, 136, 9, 150, 3, 12],⟨areaIndex (0,3,7),true,(13141/62500)⟩⟩, .regular ⟨.polynomial 18,[144, 1, 125],⟨areaIndex (0,3,5),true,(330563/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(330563/500000)⟩, ⟨areaIndex (0,3,7),true,(13141/62500)⟩, ⟨areaIndex (0,5,8),true,(237563/500000)⟩,
   ⟨areaIndex (5,7,8),true,(12639/40000)⟩, ⟨areaIndex (4,7,8),true,(120019/500000)⟩, ⟨areaIndex (2,3,8),true,(36197/200000)⟩,
   ⟨areaIndex (2,3,7),true,(90493/500000)⟩, ⟨areaIndex (3,8,9),true,(114663/1000000)⟩, ⟨areaIndex (1,2,7),true,(187041/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(16689/40000)⟩, ⟨areaIndex (0,3,9),true,(231613/500000)⟩, ⟨areaIndex (0,2,8),true,(1661/3125)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[1, 142, 17],⟨areaIndex (0,3,9),true,(463409/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 139, 7],⟨areaIndex (1,2,3),true,(461027/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 80, 131],⟨areaIndex (1,2,8),true,(417351/1000000)⟩⟩, .regular ⟨.polynomial 20,[136, 132, 7],⟨areaIndex (2,4,8),true,(213019/500000)⟩⟩,
   .regular ⟨.polynomial 21,[136, 133, 7],⟨areaIndex (2,5,8),true,(588669/1000000)⟩⟩, .regular ⟨.polynomial 22,[131, 129, 8],⟨areaIndex (3,5,7),true,(20079/40000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 23, 114],⟨areaIndex (3,5,9),true,(479409/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(461027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[128, 137, 24, 156, 7, 142, 15],⟨areaIndex (3,7,9),true,(32161/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[125, 15, 147, 17, 160, 20, 154],⟨areaIndex (0,7,8),true,(105793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[24, 139, 88, 18, 2, 22],⟨areaIndex (2,5,7),false,(69/320)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[91, 5, 143, 17, 3, 150],⟨areaIndex (1,5,7),true,(424719/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(424719/1000000)⟩, ⟨areaIndex (2,5,7),false,(69/320)⟩, ⟨areaIndex (0,7,8),true,(105793/500000)⟩,
   ⟨areaIndex (3,7,9),true,(32161/200000)⟩, ⟨areaIndex (1,2,5),true,(461027/1000000)⟩, ⟨areaIndex (3,5,9),true,(479409/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(20079/40000)⟩, ⟨areaIndex (2,5,8),true,(588669/1000000)⟩, ⟨areaIndex (2,4,8),true,(213019/500000)⟩,
   ⟨areaIndex (1,2,8),true,(417351/1000000)⟩, ⟨areaIndex (1,2,3),true,(461027/1000000)⟩, ⟨areaIndex (0,3,9),true,(463409/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[92, 138, 7, 17, 128, 126],⟨areaIndex (1,2,8),false,(453717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[25, 16, 142, 145, 5, 10],⟨areaIndex (1,2,7),true,(46787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[123, 17, 138, 140, 94, 3],⟨areaIndex (2,5,8),false,(629793/1000000)⟩⟩, .regular ⟨.polynomial 26,[163, 5, 144],⟨areaIndex (0,2,8),true,(531679/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 158, 7],⟨areaIndex (0,3,9),true,(464061/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 95, 146],⟨areaIndex (1,2,8),true,(208729/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 147, 0, 150, 3],⟨areaIndex (1,2,7),true,(187189/1000000)⟩⟩, .regular ⟨.polynomial 30,[164, 12, 2, 145, 138],⟨areaIndex (3,8,9),true,(114977/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[152, 144, 149, 14, 124],⟨areaIndex (2,3,7),true,(90503/500000)⟩⟩, .regular ⟨.polynomial 8,[16, 145, 150, 147, 125],⟨areaIndex (2,3,8),true,(90503/500000)⟩⟩,
   .regular ⟨.polynomial 10,[155, 124, 151, 162, 18, 160, 138],⟨areaIndex (4,7,8),true,(60021/250000)⟩⟩, .regular ⟨.polynomial 11,[155, 125, 152, 162, 18, 161, 139],⟨areaIndex (5,7,8),true,(315989/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(315989/1000000)⟩, ⟨areaIndex (4,7,8),true,(60021/250000)⟩, ⟨areaIndex (2,3,8),true,(90503/500000)⟩,
   ⟨areaIndex (2,3,7),true,(90503/500000)⟩, ⟨areaIndex (3,8,9),true,(114977/1000000)⟩, ⟨areaIndex (1,2,7),true,(187189/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(208729/500000)⟩, ⟨areaIndex (0,3,9),true,(464061/1000000)⟩, ⟨areaIndex (0,2,8),true,(531679/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(629793/1000000)⟩, ⟨areaIndex (1,2,7),true,(46787/250000)⟩, ⟨areaIndex (1,2,8),false,(453717/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[24, 153, 150, 172, 169, 156, 135],⟨areaIndex (0,5,8),true,(475947/1000000)⟩⟩, .regular ⟨.polynomial 14,[179, 154, 163, 9, 177, 3, 12],⟨areaIndex (0,3,7),true,(42059/200000)⟩⟩,
   .regular ⟨.polynomial 18,[171, 1, 152],⟨areaIndex (0,3,5),true,(661947/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 169, 18],⟨areaIndex (0,3,9),true,(4641/10000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 166, 7],⟨areaIndex (1,2,3),true,(92239/200000)⟩⟩, .regular ⟨.polynomial 35,[10, 107, 158],⟨areaIndex (1,2,8),true,(417499/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[163, 159, 7],⟨areaIndex (2,4,8),true,(106521/250000)⟩⟩, .regular ⟨.polynomial 21,[163, 160, 7],⟨areaIndex (2,5,8),true,(588683/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[158, 156, 8],⟨areaIndex (3,5,7),true,(501989/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 24, 141],⟨areaIndex (3,5,9),true,(19203/40000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(92239/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[155, 164, 25, 183, 7, 169, 15],⟨areaIndex (3,7,9),true,(161039/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(161039/1000000)⟩, ⟨areaIndex (1,2,5),true,(92239/200000)⟩, ⟨areaIndex (3,5,9),true,(19203/40000)⟩,
   ⟨areaIndex (3,5,7),true,(501989/1000000)⟩, ⟨areaIndex (2,5,8),true,(588683/1000000)⟩, ⟨areaIndex (2,4,8),true,(106521/250000)⟩,
   ⟨areaIndex (1,2,8),true,(417499/1000000)⟩, ⟨areaIndex (1,2,3),true,(92239/200000)⟩, ⟨areaIndex (0,3,9),true,(4641/10000)⟩,
   ⟨areaIndex (0,3,5),true,(661947/1000000)⟩, ⟨areaIndex (0,3,7),true,(42059/200000)⟩, ⟨areaIndex (0,5,8),true,(475947/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[155, 162, 11, 181, 188, 174, 24],⟨areaIndex (1,7,8),true,(68663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[153, 16, 175, 18, 188, 21, 182],⟨areaIndex (0,7,8),true,(211619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[25, 167, 1, 19, 3, 23],⟨areaIndex (2,5,7),false,(215551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[119, 6, 171, 18, 4, 178],⟨areaIndex (1,5,7),true,(424819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[25, 16, 169, 172, 5, 10],⟨areaIndex (1,2,7),true,(7489/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[150, 17, 165, 167, 121, 2],⟨areaIndex (2,5,8),false,(31489/50000)⟩⟩,
   .regular ⟨.polynomial 26,[190, 4, 171],⟨areaIndex (0,2,8),true,(8308/15625)⟩⟩, .regular ⟨.polynomial 27,[17, 185, 7],⟨areaIndex (0,3,9),true,(232167/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 7, 173],⟨areaIndex (1,2,8),true,(417551/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 174, 0, 177, 3],⟨areaIndex (1,2,7),true,(46811/250000)⟩⟩,
   .regular ⟨.polynomial 30,[191, 12, 2, 172, 165],⟨areaIndex (3,8,9),true,(115091/1000000)⟩⟩, .regular ⟨.polynomial 7,[179, 171, 176, 14, 151],⟨areaIndex (2,3,7),true,(181009/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(181009/1000000)⟩, ⟨areaIndex (3,8,9),true,(115091/1000000)⟩, ⟨areaIndex (1,2,7),true,(46811/250000)⟩,
   ⟨areaIndex (1,2,8),true,(417551/1000000)⟩, ⟨areaIndex (0,3,9),true,(232167/500000)⟩, ⟨areaIndex (0,2,8),true,(8308/15625)⟩,
   ⟨areaIndex (2,5,8),false,(31489/50000)⟩, ⟨areaIndex (1,2,7),true,(7489/40000)⟩, ⟨areaIndex (1,5,7),true,(424819/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(215551/1000000)⟩, ⟨areaIndex (0,7,8),true,(211619/1000000)⟩, ⟨areaIndex (1,7,8),true,(68663/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[16, 172, 177, 174, 152],⟨areaIndex (2,3,8),true,(181009/1000000)⟩⟩, .regular ⟨.polynomial 10,[182, 151, 178, 189, 18, 187, 165],⟨areaIndex (4,7,8),true,(240093/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[182, 152, 179, 189, 18, 188, 166],⟨areaIndex (5,7,8),true,(315991/1000000)⟩⟩, .regular ⟨.polynomial 13,[24, 180, 177, 199, 196, 183, 162],⟨areaIndex (0,5,8),true,(476313/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[206, 181, 190, 9, 204, 3, 39],⟨areaIndex (0,3,7),true,(210303/1000000)⟩⟩, .regular ⟨.polynomial 18,[198, 1, 179],⟨areaIndex (0,3,5),true,(662313/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 196, 18],⟨areaIndex (0,3,9),true,(232171/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 193, 7],⟨areaIndex (1,2,3),true,(461253/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 19, 185],⟨areaIndex (1,2,8),true,(41757/100000)⟩⟩, .regular ⟨.polynomial 20,[190, 186, 7],⟨areaIndex (2,4,8),true,(426093/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[190, 187, 7],⟨areaIndex (2,5,8),true,(117737/200000)⟩⟩, .regular ⟨.polynomial 22,[185, 183, 8],⟨areaIndex (3,5,7),true,(501991/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(501991/1000000)⟩, ⟨areaIndex (2,5,8),true,(117737/200000)⟩, ⟨areaIndex (2,4,8),true,(426093/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(41757/100000)⟩, ⟨areaIndex (1,2,3),true,(461253/1000000)⟩, ⟨areaIndex (0,3,9),true,(232171/500000)⟩,
   ⟨areaIndex (0,3,5),true,(662313/1000000)⟩, ⟨areaIndex (0,3,7),true,(210303/1000000)⟩, ⟨areaIndex (0,5,8),true,(476313/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(315991/1000000)⟩, ⟨areaIndex (4,7,8),true,(240093/1000000)⟩, ⟨areaIndex (2,3,8),true,(181009/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[0, 24, 168],⟨areaIndex (3,5,9),true,(480311/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(461253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[182, 191, 24, 210, 7, 196, 15],⟨areaIndex (3,7,9),true,(80561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[182, 189, 11, 208, 215, 201, 23],⟨areaIndex (1,7,8),true,(68669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[180, 16, 202, 18, 215, 21, 209],⟨areaIndex (0,7,8),true,(105813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[52, 194, 1, 19, 3, 23],⟨areaIndex (2,5,7),false,(53879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[146, 6, 198, 18, 4, 205],⟨areaIndex (1,5,7),true,(424853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[25, 16, 196, 199, 5, 10],⟨areaIndex (1,2,7),true,(93629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[177, 17, 192, 194, 148, 2],⟨areaIndex (2,5,8),false,(314887/500000)⟩⟩, .regular ⟨.polynomial 26,[217, 4, 198],⟨areaIndex (0,2,8),true,(531719/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 212, 7],⟨areaIndex (0,3,9),true,(18577/40000)⟩⟩, .regular ⟨.polynomial 28,[3, 7, 200],⟨areaIndex (1,2,8),true,(104399/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(104399/250000)⟩, ⟨areaIndex (0,3,9),true,(18577/40000)⟩, ⟨areaIndex (0,2,8),true,(531719/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(314887/500000)⟩, ⟨areaIndex (1,2,7),true,(93629/500000)⟩, ⟨areaIndex (1,5,7),true,(424853/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(53879/250000)⟩, ⟨areaIndex (0,7,8),true,(105813/500000)⟩, ⟨areaIndex (1,7,8),true,(68669/500000)⟩,
   ⟨areaIndex (3,7,9),true,(80561/500000)⟩, ⟨areaIndex (1,2,5),true,(461253/1000000)⟩, ⟨areaIndex (3,5,9),true,(480311/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[24, 204, 12],⟨areaIndex (2,3,5),true,(431347/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 202, 1, 205, 4],⟨areaIndex (1,2,7),true,(187267/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[219, 13, 3, 200, 193],⟨areaIndex (3,8,9),true,(115131/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 199, 27, 201, 184],⟨areaIndex (2,3,8),true,(18101/100000)⟩⟩,
   .regular ⟨.polynomial 7,[208, 200, 205, 16, 180],⟨areaIndex (2,3,7),true,(18101/100000)⟩⟩, .regular ⟨.polynomial 10,[210, 179, 206, 217, 19, 215, 193],⟨areaIndex (4,7,8),true,(120047/500000)⟩⟩,
   .regular ⟨.polynomial 11,[210, 180, 207, 217, 19, 216, 194],⟨areaIndex (5,7,8),true,(39499/125000)⟩⟩, .regular ⟨.polynomial 13,[25, 208, 205, 227, 224, 211, 190],⟨areaIndex (0,5,8),true,(119119/250000)⟩⟩,
   .regular ⟨.polynomial 14,[234, 209, 218, 10, 232, 4, 67],⟨areaIndex (0,3,7),true,(3286/15625)⟩⟩, .regular ⟨.polynomial 18,[226, 1, 207],⟨areaIndex (0,3,5),true,(165619/250000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 224, 19],⟨areaIndex (0,3,9),true,(232213/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 221, 6],⟨areaIndex (1,2,3),true,(461277/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(461277/1000000)⟩, ⟨areaIndex (0,3,9),true,(232213/500000)⟩, ⟨areaIndex (0,3,5),true,(165619/250000)⟩,
   ⟨areaIndex (0,3,7),true,(3286/15625)⟩, ⟨areaIndex (0,5,8),true,(119119/250000)⟩, ⟨areaIndex (5,7,8),true,(39499/125000)⟩,
   ⟨areaIndex (4,7,8),true,(120047/500000)⟩, ⟨areaIndex (2,3,7),true,(18101/100000)⟩, ⟨areaIndex (2,3,8),true,(18101/100000)⟩,
   ⟨areaIndex (3,8,9),true,(115131/1000000)⟩, ⟨areaIndex (1,2,7),true,(187267/1000000)⟩, ⟨areaIndex (2,3,5),true,(431347/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[10, 20, 213],⟨areaIndex (1,2,8),true,(83521/200000)⟩⟩, .regular ⟨.polynomial 42,[8, 217, 25],⟨areaIndex (2,3,5),true,(172539/200000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 220, 168],⟨areaIndex (2,5,9),true,(77813/200000)⟩⟩, .regular ⟨.polynomial 44,[214, 211, 9],⟨areaIndex (3,4,7),true,(213047/500000)⟩⟩,
   .regular ⟨.polynomial 22,[214, 212, 9],⟨areaIndex (3,5,7),true,(62749/125000)⟩⟩, .regular ⟨.polynomial 36,[0, 26, 197],⟨areaIndex (3,5,9),true,(96079/200000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (1,2,5),true,(461277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[211, 220, 26, 239, 8, 225, 16],⟨areaIndex (3,7,9),true,(161151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[211, 218, 12, 237, 244, 230, 25],⟨areaIndex (1,7,8),true,(68671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[212, 219, 13, 238, 239, 227, 6],⟨areaIndex (2,8,9),true,(74019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[210, 17, 232, 20, 245, 24, 239],⟨areaIndex (0,7,8),true,(211627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[82, 224, 2, 21, 4, 26],⟨areaIndex (2,5,7),false,(215503/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(215503/1000000)⟩, ⟨areaIndex (0,7,8),true,(211627/1000000)⟩, ⟨areaIndex (2,8,9),true,(74019/500000)⟩,
   ⟨areaIndex (1,7,8),true,(68671/500000)⟩, ⟨areaIndex (3,7,9),true,(161151/1000000)⟩, ⟨areaIndex (1,2,5),true,(461277/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(96079/200000)⟩, ⟨areaIndex (3,5,7),true,(62749/125000)⟩, ⟨areaIndex (3,4,7),true,(213047/500000)⟩,
   ⟨areaIndex (2,5,9),true,(77813/200000)⟩, ⟨areaIndex (2,3,5),true,(172539/200000)⟩, ⟨areaIndex (1,2,8),true,(83521/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[176, 7, 228, 19, 5, 235],⟨areaIndex (1,5,7),true,(212433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[28, 18, 226, 229, 6, 12],⟨areaIndex (1,2,7),true,(187273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[207, 19, 222, 224, 178, 2],⟨areaIndex (2,5,8),false,(157443/250000)⟩⟩, .regular ⟨.polynomial 26,[247, 4, 228],⟨areaIndex (0,2,8),true,(13293/25000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 242, 8],⟨areaIndex (0,3,9),true,(92891/200000)⟩⟩, .regular ⟨.polynomial 28,[3, 8, 230],⟨areaIndex (1,2,8),true,(83523/200000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 235, 14],⟨areaIndex (2,3,4),true,(87513/125000)⟩⟩, .regular ⟨.polynomial 39,[12, 232, 1, 235, 4],⟨areaIndex (1,2,7),true,(187277/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[249, 14, 3, 230, 223],⟨areaIndex (3,8,9),true,(23029/200000)⟩⟩, .regular ⟨.polynomial 13,[23, 234, 231, 253, 250, 237, 216],⟨areaIndex (0,5,8),true,(476549/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[260, 235, 244, 6, 258, 30, 93],⟨areaIndex (0,3,7),true,(42061/200000)⟩⟩, .regular ⟨.polynomial 18,[252, 1, 233],⟨areaIndex (0,3,5),true,(662549/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(662549/1000000)⟩, ⟨areaIndex (0,3,7),true,(42061/200000)⟩, ⟨areaIndex (0,5,8),true,(476549/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(23029/200000)⟩, ⟨areaIndex (1,2,7),true,(187277/1000000)⟩, ⟨areaIndex (2,3,4),true,(87513/125000)⟩,
   ⟨areaIndex (1,2,8),true,(83523/200000)⟩, ⟨areaIndex (0,3,9),true,(92891/200000)⟩, ⟨areaIndex (0,2,8),true,(13293/25000)⟩,
   ⟨areaIndex (2,5,8),false,(157443/250000)⟩, ⟨areaIndex (1,2,7),true,(187273/1000000)⟩, ⟨areaIndex (1,5,7),true,(212433/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[1, 250, 16],⟨areaIndex (0,3,9),true,(58057/125000)⟩⟩, .regular ⟨.polynomial 34,[5, 247, 32],⟨areaIndex (1,2,3),true,(461287/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 17, 239],⟨areaIndex (1,2,8),true,(417619/1000000)⟩⟩, .regular ⟨.polynomial 36,[22, 19, 219],⟨areaIndex (3,5,9),true,(60053/125000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(461287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[233, 242, 18, 261, 4, 247, 8],⟨areaIndex (3,7,9),true,(161161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[233, 240, 8, 259, 266, 252, 17],⟨areaIndex (1,7,8),true,(2146/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[231, 38, 253, 11, 266, 15, 260],⟨areaIndex (0,7,8),true,(52907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[103, 245, 1, 12, 3, 17],⟨areaIndex (2,5,7),false,(215497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[18, 38, 246, 249, 4, 6],⟨areaIndex (1,2,7),true,(187279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[227, 39, 242, 244, 198, 1],⟨areaIndex (2,5,8),false,(629771/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 261, 5],⟨areaIndex (0,3,9),true,(232233/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(232233/500000)⟩, ⟨areaIndex (2,5,8),false,(629771/1000000)⟩, ⟨areaIndex (1,2,7),true,(187279/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(215497/1000000)⟩, ⟨areaIndex (0,7,8),true,(52907/250000)⟩, ⟨areaIndex (1,7,8),true,(2146/15625)⟩,
   ⟨areaIndex (3,7,9),true,(161161/1000000)⟩, ⟨areaIndex (1,2,5),true,(461287/1000000)⟩, ⟨areaIndex (3,5,9),true,(60053/125000)⟩,
   ⟨areaIndex (1,2,8),true,(417619/1000000)⟩, ⟨areaIndex (1,2,3),true,(461287/1000000)⟩, ⟨areaIndex (0,3,9),true,(58057/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[2, 5, 249],⟨areaIndex (1,2,8),true,(417623/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 250, 0, 253, 2],⟨areaIndex (1,2,7),true,(187281/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[267, 10, 2, 248, 241],⟨areaIndex (3,8,9),true,(2303/20000)⟩⟩, .regular ⟨.polynomial 13,[15, 252, 249, 271, 268, 255, 234],⟨areaIndex (0,5,8),true,(238291/500000)⟩⟩,
   .regular ⟨.polynomial 32,[276, 30, 266, 3, 274, 253, 244],⟨areaIndex (1,7,9),true,(3129/25000)⟩⟩, .regular ⟨.polynomial 18,[270, 1, 251],⟨areaIndex (0,3,5),true,(331291/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 264, 49],⟨areaIndex (1,2,3),true,(461291/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 12, 256],⟨areaIndex (1,2,8),true,(3341/8000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(461291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[249, 258, 13, 277, 9, 263, 6],⟨areaIndex (3,7,9),true,(32233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[210, 41, 262, 53, 1, 269],⟨areaIndex (1,5,7),true,(212437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 52, 260, 263, 2, 3],⟨areaIndex (1,2,7),true,(93641/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93641/500000)⟩, ⟨areaIndex (1,5,7),true,(212437/500000)⟩, ⟨areaIndex (3,7,9),true,(32233/200000)⟩,
   ⟨areaIndex (1,2,5),true,(461291/1000000)⟩, ⟨areaIndex (1,2,8),true,(3341/8000)⟩, ⟨areaIndex (1,2,3),true,(461291/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(331291/500000)⟩, ⟨areaIndex (1,7,9),true,(3129/25000)⟩, ⟨areaIndex (0,5,8),true,(238291/500000)⟩,
   ⟨areaIndex (3,8,9),true,(2303/20000)⟩, ⟨areaIndex (1,2,7),true,(187281/1000000)⟩, ⟨areaIndex (1,2,8),true,(417623/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[0, 270, 55],⟨areaIndex (1,2,3),true,(115323/250000)⟩⟩, .regular ⟨.polynomial 28,[1, 18, 262],⟨areaIndex (1,2,8),true,(208813/500000)⟩⟩,
   .regular ⟨.polynomial 29,[272, 9, 4],⟨areaIndex (1,3,9),true,(15173/40000)⟩⟩, .regular ⟨.polynomial 13,[9, 264, 261, 283, 280, 267, 246],⟨areaIndex (0,5,8),true,(119149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[255, 262, 0, 281, 288, 274, 5],⟨areaIndex (1,7,8),true,(27469/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(27469/200000)⟩, ⟨areaIndex (0,5,8),true,(119149/250000)⟩, ⟨areaIndex (1,3,9),true,(15173/40000)⟩,
   ⟨areaIndex (1,2,8),true,(208813/500000)⟩, ⟨areaIndex (1,2,3),true,(115323/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(115323/250000)⟩, ⟨areaIndex (1,2,4),false,(138329/250000)⟩,
   ⟨areaIndex (1,2,8),true,(208813/500000)⟩, ⟨areaIndex (1,2,9),true,(296206066143/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(15173/40000)⟩, ⟨areaIndex (1,7,8),true,(27469/200000)⟩, ⟨areaIndex (2,3,4),true,(87513/125000)⟩,
   ⟨areaIndex (2,3,8),true,(18101/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(213047/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlllStage1
