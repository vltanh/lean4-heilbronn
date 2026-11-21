module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/r-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((843510/7199441),(8033/8963)), ((930/8963),(6452372/8129441)), ((93/250),(814/907)), ((3720/8963),(907/1000)), ((1037/10000),(907/1000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((107601/226750),(1)), ((756038013/6452372000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(28979305443853328917/41010831218332000000)⟩, ⟨areaIndex (4,5,9),false,(49454181198439267/57832610236000000)⟩, ⟨areaIndex (3,5,9),false,(613537767676027/731537675500000)⟩,
   ⟨areaIndex (3,4,5),false,(5243/8963)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,9),false,(800113352387/1613093000000)⟩, ⟨areaIndex (1,8,9),false,(298733934966854264233253/367580080209909716000000)⟩, ⟨areaIndex (1,5,9),false,(137198957/140719100)⟩,
   ⟨areaIndex (1,4,9),false,(12612449710981/14071910000000)⟩, ⟨areaIndex (1,4,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),false,(40938283819903/57832610236000)⟩,
   ⟨areaIndex (1,3,8),false,(414731111997568163/510606062223539000)⟩, ⟨areaIndex (1,3,5),false,(887651/896300)⟩, ⟨areaIndex (1,2,9),false,(192198417857/319080559250)⟩,
   ⟨areaIndex (1,2,5),false,(6452372/8129441)⟩, ⟨areaIndex (1,2,4),false,(6452372/8129441)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(6355931/7199441)⟩, ⟨areaIndex (0,4,9),false,(410107886222471929879/464534715240520000000)⟩, ⟨areaIndex (0,3,9),false,(5096263391/6452372000)⟩,
   ⟨areaIndex (0,3,5),false,(6355931/7199441)⟩, ⟨areaIndex (0,3,4),false,(54974935814557/64528589683000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(5173727834/6529892987)⟩, ⟨areaIndex (0,2,4),false,(7365359417/8129441000)⟩, ⟨areaIndex (0,2,3),false,(3682216987/4064720500)⟩,
   ⟨areaIndex (0,1,9),false,(1112424418591/1261265293300)⟩, ⟨areaIndex (0,1,5),false,(41010831218332/58527430842481)⟩, ⟨areaIndex (0,1,4),false,(65231252154571/72864179683000)⟩,
   ⟨areaIndex (0,1,3),false,(16481518190263/18216044920750)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(3720/8963)⟩, ⟨areaIndex (2,3,4),true,(85155357/907000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(3720/8963)⟩,
   ⟨areaIndex (1,3,4),true,(841693894791/8129441000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(842528013/8963000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(367769828877/1613214742075)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(85639719667890/578369749328729)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (7,8,9) false false
      [((-1),[10, 13]), ((1),[9, 10]), ((1),[8, 13]), ((1),[11, 12]), ((-1),[8, 11]), ((-1),[9, 12])] (28979305443853328917/41010831218332000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (49454181198439267/57832610236000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (613537767676027/731537675500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (5243/8963) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (907/1000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (800113352387/1613093000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (298733934966854264233253/367580080209909716000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (137198957/140719100) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (12612449710981/14071910000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (907/1000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (40938283819903/57832610236000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (414731111997568163/510606062223539000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (887651/896300) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (192198417857/319080559250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (6452372/8129441) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (6452372/8129441) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (6355931/7199441) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (410107886222471929879/464534715240520000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (5096263391/6452372000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (6355931/7199441) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (54974935814557/64528589683000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (5173727834/6529892987) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (7365359417/8129441000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (3682216987/4064720500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1112424418591/1261265293300) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (41010831218332/58527430842481) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (65231252154571/72864179683000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (16481518190263/18216044920750) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (3720/8963) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (85155357/907000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (3720/8963) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (841693894791/8129441000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (842528013/8963000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (367769828877/1613214742075) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85639719667890/578369749328729) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (1,3,4,5)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (1,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,5,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[(1,4,5),(4,5,9)]), ((-105741/100000),[(1,4,5)]), ((-105741/100000),[(1,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,5,8) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 3 1 4 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 0 3 4 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 34],⟨areaIndex (1,7,8),false,(6143/20000)⟩⟩, .regular ⟨.polynomial 1,[11, 59, 57],⟨areaIndex (4,5,7),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 59, 37],⟨areaIndex (1,5,8),false,(721/1000)⟩⟩, .regular ⟨.polynomial 3,[8, 52, 38],⟨areaIndex (2,5,8),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 4,[89, 63, 88, 67, 17],⟨areaIndex (0,1,4),true,(22697/200000)⟩⟩, .regular ⟨.polynomial 5,[64, 60, 62, 61, 2],⟨areaIndex (1,4,7),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 42, 0, 56, 16],⟨areaIndex (2,4,7),true,(106281/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 41, 1, 42, 5],⟨areaIndex (1,4,8),true,(102611/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 42, 1, 43, 6],⟨areaIndex (2,4,8),true,(51613/500000)⟩⟩, .regular ⟨.polynomial 9,[76, 45, 68, 56, 14],⟨areaIndex (1,5,7),true,(99767/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 77, 65, 60, 2, 57, 6],⟨areaIndex (1,4,7),true,(28687/250000)⟩⟩, .regular ⟨.polynomial 11,[24, 70, 14],⟨areaIndex (1,3,4),false,(881311/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(881311/1000000)⟩, ⟨areaIndex (1,4,7),true,(28687/250000)⟩, ⟨areaIndex (1,5,7),true,(99767/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(51613/500000)⟩, ⟨areaIndex (1,4,8),true,(102611/1000000)⟩, ⟨areaIndex (2,4,7),true,(106281/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(101513/1000000)⟩, ⟨areaIndex (0,1,4),true,(22697/200000)⟩, ⟨areaIndex (2,5,8),false,(721/1000)⟩,
   ⟨areaIndex (1,5,8),false,(721/1000)⟩, ⟨areaIndex (4,5,7),false,(721/1000)⟩, ⟨areaIndex (1,7,8),false,(6143/20000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22, 4, 47],⟨areaIndex (1,5,8),false,(711389/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 68, 45],⟨areaIndex (1,5,8),true,(285767/1000000)⟩⟩,
   .support 14 ⟨areaIndex (1,4,5), areaIndex (4,5,9), areaIndex (1,5,9), (105741/100000)⟩ [73, 15] ⟨areaIndex (1,5,9),true,(132763/1000000)⟩, .regular ⟨.polynomial 15,[32],⟨areaIndex (0,1,2),false,(347/500)⟩⟩,
   .regular ⟨.polynomial 16,[40],⟨areaIndex (0,4,5),false,(158463/200000)⟩⟩, .regular ⟨.polynomial 17,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 18,[71],⟨areaIndex (2,4,5),false,(453057/500000)⟩⟩, .regular ⟨.polynomial 18,[69],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,5, false⟩,[30, 55, 6, 12, 48, 3],⟨areaIndex (0,5,8),false,(346643/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[31, 56, 7, 13, 90, 74, 73],⟨areaIndex (2,3,8),true,(8107/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[32, 57, 8, 14, 89, 3],⟨areaIndex (2,5,8),false,(701159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[10, 55, 78, 13, 51, 2],⟨areaIndex (0,5,7),false,(304033/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(304033/500000)⟩, ⟨areaIndex (2,5,8),false,(701159/1000000)⟩, ⟨areaIndex (2,3,8),true,(8107/62500)⟩,
   ⟨areaIndex (0,5,8),false,(346643/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(453057/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,5),false,(158463/200000)⟩, ⟨areaIndex (0,1,2),false,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(132763/1000000)⟩, ⟨areaIndex (1,5,8),true,(285767/1000000)⟩, ⟨areaIndex (1,5,8),false,(711389/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 56, 79, 14, 93, 76, 2],⟨areaIndex (2,3,7),true,(17531/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[12, 57, 80, 15, 93, 75, 16],⟨areaIndex (2,4,7),true,(86501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, true⟩,[7, 62, 73, 0, 42, 41],⟨areaIndex (1,2,7),false,(549317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, true⟩,[8, 63, 74, 1, 96, 15, 40],⟨areaIndex (1,3,7),false,(645587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[9, 64, 75, 2, 96, 38],⟨areaIndex (1,4,7),false,(506001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[10, 65, 76, 3, 96, 88],⟨areaIndex (1,5,7),true,(12483/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[11, 66, 77, 4, 94, 39, 38],⟨areaIndex (1,7,9),false,(319033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[12, 67, 78, 5, 11, 13],⟨areaIndex (2,3,7),false,(566043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[13, 68, 79, 6, 13],⟨areaIndex (2,4,7),false,(267057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 69, 80, 7, 13, 36],⟨areaIndex (3,4,7),false,(439029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 70, 81, 8, 15],⟨areaIndex (4,5,7),false,(40007/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[16, 70, 81, 26, 51, 50],⟨areaIndex (1,2,8),false,(356121/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(356121/500000)⟩, ⟨areaIndex (4,5,7),false,(40007/62500)⟩, ⟨areaIndex (3,4,7),false,(439029/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(267057/500000)⟩, ⟨areaIndex (2,3,7),false,(566043/1000000)⟩, ⟨areaIndex (1,7,9),false,(319033/500000)⟩,
   ⟨areaIndex (1,5,7),true,(12483/125000)⟩, ⟨areaIndex (1,4,7),false,(506001/1000000)⟩, ⟨areaIndex (1,3,7),false,(645587/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(549317/1000000)⟩, ⟨areaIndex (2,4,7),true,(86501/500000)⟩, ⟨areaIndex (2,3,7),true,(17531/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[17, 71, 82, 27, 104, 46],⟨areaIndex (1,4,8),false,(131273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[18, 72, 83, 28, 17, 19],⟨areaIndex (2,3,8),false,(628857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[19, 73, 84, 29, 19],⟨areaIndex (2,4,8),false,(267057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[20, 74, 85, 30, 19, 42],⟨areaIndex (3,4,8),false,(75243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[17, 72, 84, 87, 126, 124, 123],⟨areaIndex (0,1,7),true,(11767/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[6, 73, 75, 76, 24, 17],⟨areaIndex (0,5,8),false,(650433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[7, 74, 76, 77, 101, 31],⟨areaIndex (1,4,8),true,(47/400)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[8, 75, 77, 78, 96, 95, 18],⟨areaIndex (2,3,8),true,(147281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[9, 76, 78, 79, 94, 18],⟨areaIndex (2,4,8),true,(31491/250000)⟩⟩, .regular ⟨.polynomial 19,[26, 79],⟨areaIndex (2,7,8),false,(38283/125000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 90],⟨areaIndex (4,7,8),false,(38283/125000)⟩⟩, .regular ⟨.polynomial 20,[6, 117, 102],⟨areaIndex (0,1,8),true,(30367/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(30367/100000)⟩, ⟨areaIndex (4,7,8),false,(38283/125000)⟩, ⟨areaIndex (2,7,8),false,(38283/125000)⟩,
   ⟨areaIndex (2,4,8),true,(31491/250000)⟩, ⟨areaIndex (2,3,8),true,(147281/1000000)⟩, ⟨areaIndex (1,4,8),true,(47/400)⟩,
   ⟨areaIndex (0,5,8),false,(650433/1000000)⟩, ⟨areaIndex (0,1,7),true,(11767/100000)⟩, ⟨areaIndex (3,4,8),false,(75243/200000)⟩,
   ⟨areaIndex (2,4,8),false,(267057/500000)⟩, ⟨areaIndex (2,3,8),false,(628857/1000000)⟩, ⟨areaIndex (1,4,8),false,(131273/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[58, 5, 83],⟨areaIndex (1,5,8),false,(1393/2000)⟩⟩, .regular ⟨.polynomial 21,[19, 104, 81],⟨areaIndex (1,5,8),true,(35733/125000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 5, 85],⟨areaIndex (2,5,8),false,(13743/20000)⟩⟩, .regular ⟨.polynomial 22,[132, 101, 131, 104, 33],⟨areaIndex (0,2,4),true,(92031/500000)⟩⟩,
   .regular ⟨.polynomial 23,[133, 91, 128, 103, 32],⟨areaIndex (0,3,9),true,(48927/500000)⟩⟩, .regular ⟨.polynomial 24,[105, 92, 104, 94, 33],⟨areaIndex (3,5,9),true,(38601/250000)⟩⟩,
   .regular ⟨.polynomial 25,[104, 93, 102, 95, 34],⟨areaIndex (4,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 25,[35, 56, 103, 96, 105],⟨areaIndex (3,4,9),false,(182291/500000)⟩⟩,
   .regular ⟨.polynomial 26,[115, 107, 1, 125, 41, 109, 38],⟨areaIndex (1,4,9),true,(109427/1000000)⟩⟩, .regular ⟨.polynomial 27,[133, 102, 96, 137, 4, 107, 39],⟨areaIndex (0,4,9),true,(2939/31250)⟩⟩,
   .regular ⟨.polynomial 10,[92, 125, 113, 108, 15, 105, 7],⟨areaIndex (1,4,7),true,(7651/62500)⟩⟩, .regular ⟨.polynomial 28,[39, 65, 98],⟨areaIndex (2,4,9),false,(177253/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(177253/250000)⟩, ⟨areaIndex (1,4,7),true,(7651/62500)⟩, ⟨areaIndex (0,4,9),true,(2939/31250)⟩,
   ⟨areaIndex (1,4,9),true,(109427/1000000)⟩, ⟨areaIndex (3,4,9),false,(182291/500000)⟩, ⟨areaIndex (4,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (3,5,9),true,(38601/250000)⟩, ⟨areaIndex (0,3,9),true,(48927/500000)⟩, ⟨areaIndex (0,2,4),true,(92031/500000)⟩,
   ⟨areaIndex (2,5,8),false,(13743/20000)⟩, ⟨areaIndex (1,5,8),true,(35733/125000)⟩, ⟨areaIndex (1,5,8),false,(1393/2000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[70, 95, 10, 17, 127, 41],⟨areaIndex (2,5,8),false,(171571/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[12, 93, 116, 31, 89, 19],⟨areaIndex (0,5,7),false,(599941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 94, 117, 32, 131, 114, 18],⟨areaIndex (2,3,7),true,(143783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[14, 95, 118, 33, 131, 113, 18],⟨areaIndex (2,4,7),true,(88987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[45, 100, 111, 0, 4, 68],⟨areaIndex (2,7,9),false,(609361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, false⟩,[46, 101, 112, 1, 71, 9, 67],⟨areaIndex (3,7,9),false,(17113/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[47, 102, 113, 2, 47],⟨areaIndex (4,5,7),false,(31757/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[48, 103, 114, 3, 7, 68],⟨areaIndex (4,7,9),false,(72237/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[49, 103, 114, 23, 8, 72],⟨areaIndex (2,8,9),false,(754901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, false⟩,[50, 104, 115, 24, 75, 13, 71],⟨areaIndex (3,8,9),false,(657541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[51, 105, 116, 25, 10, 71],⟨areaIndex (4,8,9),false,(57683/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 103, 115, 118, 157, 155, 23],⟨areaIndex (0,1,7),true,(30387/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30387/250000)⟩, ⟨areaIndex (4,8,9),false,(57683/100000)⟩, ⟨areaIndex (3,8,9),false,(657541/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(754901/1000000)⟩, ⟨areaIndex (4,7,9),false,(72237/100000)⟩, ⟨areaIndex (4,5,7),false,(31757/50000)⟩,
   ⟨areaIndex (3,7,9),false,(17113/25000)⟩, ⟨areaIndex (2,7,9),false,(609361/1000000)⟩, ⟨areaIndex (2,4,7),true,(88987/500000)⟩,
   ⟨areaIndex (2,3,7),true,(143783/1000000)⟩, ⟨areaIndex (0,5,7),false,(599941/1000000)⟩, ⟨areaIndex (2,5,8),false,(171571/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[5, 104, 106, 107, 55, 10],⟨areaIndex (0,5,8),false,(648133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[6, 105, 107, 108, 132, 14],⟨areaIndex (1,4,8),true,(119543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[7, 106, 108, 109, 127, 126, 11],⟨areaIndex (2,3,8),true,(148217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[8, 107, 109, 110, 125, 11],⟨areaIndex (2,4,8),true,(63839/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 146, 131],⟨areaIndex (0,1,8),true,(76887/250000)⟩⟩, .regular ⟨.polynomial 2,[87, 3, 112],⟨areaIndex (1,5,8),false,(694457/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[59, 2, 113],⟨areaIndex (2,5,8),false,(171359/250000)⟩⟩, .regular ⟨.polynomial 10,[113, 146, 134, 129, 5, 126, 0],⟨areaIndex (1,4,7),true,(122999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[90, 115, 30, 6, 147, 61],⟨areaIndex (2,5,8),false,(684243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 113, 136, 51, 109, 8],⟨areaIndex (0,5,7),false,(599313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[4, 114, 137, 52, 151, 134, 7],⟨areaIndex (2,3,7),true,(144067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[5, 115, 138, 53, 151, 133, 7],⟨areaIndex (2,4,7),true,(178471/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(178471/1000000)⟩, ⟨areaIndex (2,3,7),true,(144067/1000000)⟩, ⟨areaIndex (0,5,7),false,(599313/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(684243/1000000)⟩, ⟨areaIndex (1,4,7),true,(122999/1000000)⟩, ⟨areaIndex (2,5,8),false,(171359/250000)⟩,
   ⟨areaIndex (1,5,8),false,(694457/1000000)⟩, ⟨areaIndex (0,1,8),true,(76887/250000)⟩, ⟨areaIndex (2,4,8),true,(63839/500000)⟩,
   ⟨areaIndex (2,3,8),true,(148217/1000000)⟩, ⟨areaIndex (1,4,8),true,(119543/1000000)⟩, ⟨areaIndex (0,5,8),false,(648133/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[6, 116, 139, 54, 147, 125, 124],⟨areaIndex (3,4,7),true,(94411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[66, 121, 132, 1, 66],⟨areaIndex (4,5,7),false,(634643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 118, 130, 133, 172, 170, 9],⟨areaIndex (0,1,7),true,(1527/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 119, 121, 122, 70, 5],⟨areaIndex (0,5,8),false,(80991/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 120, 122, 123, 147, 8],⟨areaIndex (1,4,8),true,(59861/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 121, 123, 124, 32, 74, 143],⟨areaIndex (1,8,9),true,(50617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 122, 124, 125, 143, 142, 7],⟨areaIndex (2,3,8),true,(148301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[5, 123, 125, 126, 141, 7],⟨areaIndex (2,4,8),true,(127851/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 162, 147],⟨areaIndex (0,1,8),true,(963/3125)⟩⟩, .regular ⟨.polynomial 2,[103, 4, 128],⟨areaIndex (1,5,8),false,(347139/500000)⟩⟩,
   .regular ⟨.polynomial 10,[128, 161, 149, 144, 5, 141, 13],⟨areaIndex (1,4,7),true,(61619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[105, 130, 45, 6, 162, 76],⟨areaIndex (2,5,8),false,(21377/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(21377/31250)⟩, ⟨areaIndex (1,4,7),true,(61619/500000)⟩, ⟨areaIndex (1,5,8),false,(347139/500000)⟩,
   ⟨areaIndex (0,1,8),true,(963/3125)⟩, ⟨areaIndex (2,4,8),true,(127851/1000000)⟩, ⟨areaIndex (2,3,8),true,(148301/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(50617/500000)⟩, ⟨areaIndex (1,4,8),true,(59861/500000)⟩, ⟨areaIndex (0,5,8),false,(80991/125000)⟩,
   ⟨areaIndex (0,1,7),true,(1527/12500)⟩, ⟨areaIndex (4,5,7),false,(634643/1000000)⟩, ⟨areaIndex (3,4,7),true,(94411/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[2, 128, 151, 66, 124, 8],⟨areaIndex (0,5,7),false,(299629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 129, 152, 67, 166, 149, 6],⟨areaIndex (2,3,7),true,(36023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 130, 153, 68, 166, 148, 6],⟨areaIndex (2,4,7),true,(89259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[80, 135, 146, 0, 150, 138, 45],⟨areaIndex (3,7,9),true,(105097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[81, 136, 147, 1, 81],⟨areaIndex (4,5,7),false,(158649/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 133, 145, 148, 187, 185, 8],⟨areaIndex (0,1,7),true,(122251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 134, 136, 137, 85, 5],⟨areaIndex (0,5,8),false,(647909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 135, 137, 138, 166, 165, 164],⟨areaIndex (1,3,8),true,(141739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 136, 138, 139, 163, 9],⟨areaIndex (1,4,8),true,(59883/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 137, 139, 140, 158, 157, 7],⟨areaIndex (2,3,8),true,(148309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[5, 138, 140, 141, 156, 7],⟨areaIndex (2,4,8),true,(127867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 139, 141, 142, 146, 53, 7],⟨areaIndex (3,8,9),true,(103771/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(103771/1000000)⟩, ⟨areaIndex (2,4,8),true,(127867/1000000)⟩, ⟨areaIndex (2,3,8),true,(148309/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(59883/500000)⟩, ⟨areaIndex (1,3,8),true,(141739/1000000)⟩, ⟨areaIndex (0,5,8),false,(647909/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122251/1000000)⟩, ⟨areaIndex (4,5,7),false,(158649/250000)⟩, ⟨areaIndex (3,7,9),true,(105097/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(89259/500000)⟩, ⟨areaIndex (2,3,7),true,(36023/250000)⟩, ⟨areaIndex (0,5,7),false,(299629/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[6, 178, 163],⟨areaIndex (0,1,8),true,(308251/1000000)⟩⟩, .regular ⟨.polynomial 2,[119, 4, 144],⟨areaIndex (1,5,8),false,(347117/500000)⟩⟩,
   .regular ⟨.polynomial 10,[144, 177, 165, 160, 5, 157, 14],⟨areaIndex (1,4,7),true,(30819/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[121, 146, 61, 6, 178, 92],⟨areaIndex (2,5,8),false,(684021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[2, 144, 167, 82, 140, 9],⟨areaIndex (0,5,7),false,(599249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 145, 168, 83, 182, 165, 7],⟨areaIndex (2,3,7),true,(4503/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[4, 146, 169, 84, 182, 164, 7],⟨areaIndex (2,4,7),true,(7141/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[96, 151, 162, 0, 96],⟨areaIndex (4,5,7),false,(634589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 148, 160, 163, 202, 200, 7],⟨areaIndex (0,1,7),true,(24453/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 149, 151, 152, 100, 4],⟨areaIndex (0,5,8),false,(323953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 150, 152, 153, 177, 7],⟨areaIndex (1,4,8),true,(119773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 151, 153, 154, 172, 171, 5],⟨areaIndex (2,3,8),true,(14831/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14831/100000)⟩, ⟨areaIndex (1,4,8),true,(119773/1000000)⟩, ⟨areaIndex (0,5,8),false,(323953/500000)⟩,
   ⟨areaIndex (0,1,7),true,(24453/200000)⟩, ⟨areaIndex (4,5,7),false,(634589/1000000)⟩, ⟨areaIndex (2,4,7),true,(7141/40000)⟩,
   ⟨areaIndex (2,3,7),true,(4503/31250)⟩, ⟨areaIndex (0,5,7),false,(599249/1000000)⟩, ⟨areaIndex (2,5,8),false,(684021/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(30819/250000)⟩, ⟨areaIndex (1,5,8),false,(347117/500000)⟩, ⟨areaIndex (0,1,8),true,(308251/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[4, 152, 154, 155, 170, 5],⟨areaIndex (2,4,8),true,(127869/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 191, 176],⟨areaIndex (0,1,8),true,(61653/200000)⟩⟩,
   .regular ⟨.polynomial 2,[132, 3, 157],⟨areaIndex (1,5,8),false,(694227/1000000)⟩⟩, .regular ⟨.polynomial 10,[157, 190, 178, 173, 4, 170, 11],⟨areaIndex (1,4,7),true,(24657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,1, true⟩,[134, 159, 74, 5, 153, 152],⟨areaIndex (0,1,8),false,(777761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[135, 160, 75, 6, 192, 106],⟨areaIndex (2,5,8),false,(342007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 158, 181, 96, 154, 8],⟨areaIndex (0,5,7),false,(599247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,8, false⟩,[4, 159, 182, 97, 2, 199],⟨areaIndex (0,7,8),false,(34327/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[5, 160, 183, 98, 197, 180, 8],⟨areaIndex (2,3,7),true,(144097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[6, 161, 184, 99, 197, 179, 8],⟨areaIndex (2,4,7),true,(178527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[111, 166, 177, 0, 111],⟨areaIndex (2,5,7),false,(448587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[112, 167, 178, 1, 113, 172],⟨areaIndex (3,5,7),false,(625663/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(625663/1000000)⟩, ⟨areaIndex (2,5,7),false,(448587/1000000)⟩, ⟨areaIndex (2,4,7),true,(178527/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(144097/1000000)⟩, ⟨areaIndex (0,7,8),false,(34327/62500)⟩, ⟨areaIndex (0,5,7),false,(599247/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(342007/500000)⟩, ⟨areaIndex (0,1,8),false,(777761/1000000)⟩, ⟨areaIndex (1,4,7),true,(24657/200000)⟩,
   ⟨areaIndex (1,5,8),false,(694227/1000000)⟩, ⟨areaIndex (0,1,8),true,(61653/200000)⟩, ⟨areaIndex (2,4,8),true,(127869/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[113, 168, 179, 2, 183, 171, 78],⟨areaIndex (3,7,9),true,(52549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[114, 169, 180, 3, 114],⟨areaIndex (4,5,7),false,(634587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,7, false⟩,[115, 169, 180, 13, 5, 100, 2],⟨areaIndex (3,7,8),false,(61149/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 167, 179, 182, 221, 219, 13],⟨areaIndex (0,1,7),true,(122267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 168, 170, 171, 195, 12],⟨areaIndex (1,4,8),true,(59887/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 169, 171, 172, 187, 7],⟨areaIndex (2,4,8),true,(12787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[4, 170, 172, 173, 4],⟨areaIndex (4,5,8),false,(448587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[5, 171, 173, 174, 5],⟨areaIndex (5,7,8),false,(448587/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 210, 195],⟨areaIndex (0,1,8),true,(308267/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 211, 196],⟨areaIndex (0,1,7),false,(591761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[152, 177, 92, 5, 209, 123],⟨areaIndex (2,5,8),false,(684013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 175, 187, 190, 229, 227, 2],⟨areaIndex (0,1,7),true,(30567/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30567/250000)⟩, ⟨areaIndex (2,5,8),false,(684013/1000000)⟩, ⟨areaIndex (0,1,7),false,(591761/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(308267/1000000)⟩, ⟨areaIndex (5,7,8),false,(448587/1000000)⟩, ⟨areaIndex (4,5,8),false,(448587/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(12787/100000)⟩, ⟨areaIndex (1,4,8),true,(59887/500000)⟩, ⟨areaIndex (0,1,7),true,(122267/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(61149/125000)⟩, ⟨areaIndex (4,5,7),false,(634587/1000000)⟩, ⟨areaIndex (3,7,9),true,(52549/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[0, 214, 199],⟨areaIndex (0,1,8),true,(77067/250000)⟩⟩, .regular ⟨.polynomial 10,[179, 212, 200, 195, 8, 192, 2],⟨areaIndex (1,4,7),true,(123287/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[156, 0, 182],⟨areaIndex (1,5,7),false,(504713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,0,2, true⟩,[157, 183, 117, 1, 233, 172, 171],⟨areaIndex (0,2,7),false,(583253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[14, 180, 182, 183, 207, 2],⟨areaIndex (1,4,8),true,(4791/40000)⟩⟩, .regular ⟨.polynomial 2,[159, 0, 184],⟨areaIndex (1,5,8),false,(27769/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[160, 185, 100, 1, 236, 175, 174],⟨areaIndex (0,2,8),false,(394281/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[161, 186, 101, 2, 218, 132],⟨areaIndex (2,5,8),false,(171003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,9, true⟩,[2, 184, 207, 122, 95, 97, 185],⟨areaIndex (4,7,9),true,(3587/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(3587/31250)⟩, ⟨areaIndex (2,5,8),false,(171003/250000)⟩, ⟨areaIndex (0,2,8),false,(394281/500000)⟩,
   ⟨areaIndex (1,5,8),false,(27769/40000)⟩, ⟨areaIndex (1,4,8),true,(4791/40000)⟩, ⟨areaIndex (0,2,7),false,(583253/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(504713/1000000)⟩, ⟨areaIndex (1,4,7),true,(123287/1000000)⟩, ⟨areaIndex (0,1,8),true,(77067/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(347/500)⟩, ⟨areaIndex (0,1,3),true,(85639719667890/578369749328729)⟩,
   ⟨areaIndex (0,1,3),false,(16481518190263/18216044920750)⟩, ⟨areaIndex (0,1,4),true,(22697/200000)⟩, ⟨areaIndex (0,1,4),false,(65231252154571/72864179683000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(41010831218332/58527430842481)⟩, ⟨areaIndex (0,1,7),true,(30567/250000)⟩,
   ⟨areaIndex (0,1,7),false,(591761/1000000)⟩, ⟨areaIndex (0,1,8),true,(77067/250000)⟩, ⟨areaIndex (0,1,8),false,(777761/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(1112424418591/1261265293300)⟩, ⟨areaIndex (0,2,3),true,(367769828877/1613214742075)⟩,
   ⟨areaIndex (0,2,3),false,(3682216987/4064720500)⟩, ⟨areaIndex (0,2,4),true,(92031/500000)⟩, ⟨areaIndex (0,2,4),false,(7365359417/8129441000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(5173727834/6529892987)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),false,(583253/1000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,8),false,(394281/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(842528013/8963000000)⟩,
   ⟨areaIndex (0,3,4),false,(54974935814557/64528589683000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(6355931/7199441)⟩,
   ⟨areaIndex (0,3,9),true,(48927/500000)⟩, ⟨areaIndex (0,3,9),false,(5096263391/6452372000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),false,(158463/200000)⟩, ⟨areaIndex (0,4,9),true,(2939/31250)⟩, ⟨areaIndex (0,4,9),false,(410107886222471929879/464534715240520000000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),false,(599247/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),false,(323953/500000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),false,(6355931/7199441)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),false,(34327/62500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(6452372/8129441)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(6452372/8129441)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(549317/1000000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),false,(356121/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(192198417857/319080559250)⟩, ⟨areaIndex (1,3,4),true,(841693894791/8129441000000)⟩,
   ⟨areaIndex (1,3,4),false,(881311/1000000)⟩, ⟨areaIndex (1,3,5),true,(3720/8963)⟩, ⟨areaIndex (1,3,5),false,(887651/896300)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(645587/1000000)⟩, ⟨areaIndex (1,3,8),true,(141739/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(414731111997568163/510606062223539000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(40938283819903/57832610236000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(907/1000)⟩, ⟨areaIndex (1,4,7),true,(123287/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(506001/1000000)⟩, ⟨areaIndex (1,4,8),true,(4791/40000)⟩, ⟨areaIndex (1,4,8),false,(131273/250000)⟩,
   ⟨areaIndex (1,4,9),true,(109427/1000000)⟩, ⟨areaIndex (1,4,9),false,(12612449710981/14071910000000)⟩, ⟨areaIndex (1,5,7),true,(12483/125000)⟩,
   ⟨areaIndex (1,5,7),false,(504713/1000000)⟩, ⟨areaIndex (1,5,8),true,(35733/125000)⟩, ⟨areaIndex (1,5,8),false,(27769/40000)⟩,
   ⟨areaIndex (1,5,9),true,(132763/1000000)⟩, ⟨areaIndex (1,5,9),false,(137198957/140719100)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(6143/20000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(319033/500000)⟩,
   ⟨areaIndex (1,8,9),true,(50617/500000)⟩, ⟨areaIndex (1,8,9),false,(298733934966854264233253/367580080209909716000000)⟩, ⟨areaIndex (2,3,4),true,(85155357/907000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(3720/8963)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(144097/1000000)⟩, ⟨areaIndex (2,3,7),false,(566043/1000000)⟩, ⟨areaIndex (2,3,8),true,(14831/100000)⟩,
   ⟨areaIndex (2,3,8),false,(628857/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(800113352387/1613093000000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(453057/500000)⟩, ⟨areaIndex (2,4,7),true,(178527/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(267057/500000)⟩, ⟨areaIndex (2,4,8),true,(12787/100000)⟩, ⟨areaIndex (2,4,8),false,(267057/500000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(177253/250000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(448587/1000000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),false,(171003/250000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),false,(38283/125000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(609361/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(754901/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(5243/8963)⟩, ⟨areaIndex (3,4,7),true,(94411/1000000)⟩, ⟨areaIndex (3,4,7),false,(439029/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(75243/200000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(182291/500000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(625663/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(38601/250000)⟩, ⟨areaIndex (3,5,9),false,(613537767676027/731537675500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(61149/125000)⟩, ⟨areaIndex (3,7,9),true,(52549/500000)⟩, ⟨areaIndex (3,7,9),false,(17113/25000)⟩,
   ⟨areaIndex (3,8,9),true,(103771/1000000)⟩, ⟨areaIndex (3,8,9),false,(657541/1000000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),false,(634587/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(448587/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(119593/500000)⟩, ⟨areaIndex (4,5,9),false,(49454181198439267/57832610236000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(38283/125000)⟩, ⟨areaIndex (4,7,9),true,(3587/31250)⟩, ⟨areaIndex (4,7,9),false,(72237/100000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(57683/100000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),false,(448587/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(28979305443853328917/41010831218332000000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage0
