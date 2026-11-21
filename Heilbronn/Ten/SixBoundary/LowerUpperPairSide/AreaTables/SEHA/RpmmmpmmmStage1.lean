module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(2173/10000)), ((22479/200000),(9179/31250)), ((533269/1000000),(881577/1000000)), ((11888/15625),(907/1000)), ((80897/500000),(9179/31250)), ((813863/1000000),(946267/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((33669/62500),(421633/500000)), ((34833/62500),(188709/250000)), ((234531/1000000),(110463/250000)), ((298399/500000),(188583/250000)), ((71/100),(1)), ((120907/1000000),(112343/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(6088712187/15625000000)⟩, ⟨areaIndex (4,5,8),false,(36500768511/250000000000)⟩, ⟨areaIndex (3,5,9),false,(79748043/100000000)⟩,
   ⟨areaIndex (3,5,8),false,(340259671223/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(342938934579/500000000000)⟩, ⟨areaIndex (2,4,5),false,(403148449313/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(925327126177/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(139548015453/200000000000)⟩, ⟨areaIndex (1,3,5),false,(188370717107/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(13281572813/15625000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,8),false,(484141899461/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(206601/250000)⟩, ⟨areaIndex (0,3,4),false,(388216030807/500000000000)⟩, ⟨areaIndex (0,2,9),false,(111905663861/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(131213813/312500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(1078764913/7812500000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(174048553141/500000000000)⟩, ⟨areaIndex (2,3,5),true,(767112090113/1000000000000)⟩, ⟨areaIndex (1,5,9),true,(23393884377/62500000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(152599018337/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(24946447201/31250000000)⟩,
   ⟨areaIndex (1,3,4),true,(22071/31250)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(177978963/976562500)⟩,
   ⟨areaIndex (0,5,9),true,(42355973/100000000)⟩, ⟨areaIndex (0,5,8),true,(139912516953/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(4324590039/7812500000)⟩,
   ⟨areaIndex (0,4,5),true,(48260157011/500000000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(297857200637/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(318128554447/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(461671897661/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(118316112337/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(38380942151/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (6088712187/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (36500768511/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (79748043/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (340259671223/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (342938934579/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (403148449313/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (925327126177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (139548015453/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (188370717107/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (13281572813/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (484141899461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (206601/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (388216030807/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (111905663861/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (131213813/312500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (1078764913/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (174048553141/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (767112090113/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (23393884377/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (152599018337/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (24946447201/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (22071/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (177978963/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (42355973/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (139912516953/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (4324590039/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (48260157011/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (297857200637/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (318128554447/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (461671897661/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (118316112337/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (38380942151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 1 4 5 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 4 3 5 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 4 0 5 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 8 2 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 9 0 3 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 7 0 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 2 4 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,7,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (5,7,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((879093/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((879093/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,8,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (5,7,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (3,5,7,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hbox hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 47, 29],⟨areaIndex (0,4,7),false,(590433/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 48, 28],⟨areaIndex (0,5,7),false,(160101/250000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 33, 24],⟨areaIndex (2,5,8),false,(217149/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 41, 57, 44, 18],⟨areaIndex (1,2,5),true,(108589/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 36, 57, 44, 18],⟨areaIndex (1,2,3),true,(115241/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 37, 45, 39, 15],⟨areaIndex (2,5,9),true,(1319/10000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 32, 52, 44, 18],⟨areaIndex (1,3,8),true,(291103/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 32, 55, 39, 13],⟨areaIndex (0,3,9),true,(208003/500000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 32, 55, 41, 19],⟨areaIndex (2,3,7),true,(3111/20000)⟩⟩, .regular ⟨.polynomial 9,[58, 33, 56, 37, 20],⟨areaIndex (3,4,7),true,(39959/250000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 34, 57, 36, 21],⟨areaIndex (3,5,7),true,(18897/125000)⟩⟩, .regular ⟨.polynomial 11,[58, 36, 3, 0, 23],⟨areaIndex (3,7,9),true,(771/5000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(771/5000)⟩, ⟨areaIndex (3,5,7),true,(18897/125000)⟩, ⟨areaIndex (3,4,7),true,(39959/250000)⟩,
   ⟨areaIndex (2,3,7),true,(3111/20000)⟩, ⟨areaIndex (0,3,9),true,(208003/500000)⟩, ⟨areaIndex (1,3,8),true,(291103/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(1319/10000)⟩, ⟨areaIndex (1,2,3),true,(115241/500000)⟩, ⟨areaIndex (1,2,5),true,(108589/500000)⟩,
   ⟨areaIndex (2,5,8),false,(217149/1000000)⟩, ⟨areaIndex (0,5,7),false,(160101/250000)⟩, ⟨areaIndex (0,4,7),false,(590433/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 40, 61, 48, 21],⟨areaIndex (0,4,8),true,(95149/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 31, 56, 2, 11],⟨areaIndex (3,5,8),true,(133811/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 30, 56, 0, 16],⟨areaIndex (0,5,8),true,(76001/500000)⟩⟩, .regular ⟨.polynomial 15,[53, 31, 50, 1, 17],⟨areaIndex (1,5,8),true,(77949/500000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 32, 10, 2, 18],⟨areaIndex (2,5,8),true,(11159/100000)⟩⟩, .regular ⟨.polynomial 17,[63, 35, 2, 41, 20],⟨areaIndex (0,7,8),true,(117801/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 36, 2, 42, 21],⟨areaIndex (1,7,8),true,(61087/500000)⟩⟩, .regular ⟨.polynomial 19,[40, 35, 38, 37, 20],⟨areaIndex (7,8,9),true,(29619/250000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 45, 55, 52, 27],⟨areaIndex (2,5,9),true,(142391/1000000)⟩⟩, .regular ⟨.polynomial 21,[58, 67, 43, 77, 57, 69, 34],⟨areaIndex (1,5,8),true,(80473/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 9, 40, 71, 46, 67, 21],⟨areaIndex (3,5,8),true,(74439/500000)⟩⟩, .regular ⟨.polynomial 23,[41, 72, 5, 53, 8, 13, 21],⟨areaIndex (3,4,8),true,(38957/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(38957/250000)⟩, ⟨areaIndex (3,5,8),true,(74439/500000)⟩, ⟨areaIndex (1,5,8),true,(80473/500000)⟩,
   ⟨areaIndex (2,5,9),true,(142391/1000000)⟩, ⟨areaIndex (7,8,9),true,(29619/250000)⟩, ⟨areaIndex (1,7,8),true,(61087/500000)⟩,
   ⟨areaIndex (0,7,8),true,(117801/1000000)⟩, ⟨areaIndex (2,5,8),true,(11159/100000)⟩, ⟨areaIndex (1,5,8),true,(77949/500000)⟩,
   ⟨areaIndex (0,5,8),true,(76001/500000)⟩, ⟨areaIndex (3,5,8),true,(133811/1000000)⟩, ⟨areaIndex (0,4,8),true,(95149/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[58, 44, 3, 14, 56, 47, 26],⟨areaIndex (2,4,7),true,(64421/500000)⟩⟩, .regular ⟨.polynomial 25,[81, 47, 73, 61, 79, 1, 33],⟨areaIndex (0,4,8),true,(51431/500000)⟩⟩,
   .regular ⟨.polynomial 26,[51, 57, 5, 2, 58, 48, 32],⟨areaIndex (4,8,9),true,(25769/250000)⟩⟩, .regular ⟨.polynomial 27,[74, 0, 51, 71, 73, 47, 31],⟨areaIndex (0,7,8),true,(126863/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 46, 2, 17, 74, 51, 26],⟨areaIndex (3,4,8),true,(165581/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 45, 50, 8, 60, 46, 29],⟨areaIndex (2,7,8),true,(131317/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[79, 48, 60, 2, 75, 54, 42],⟨areaIndex (4,7,8),true,(51619/500000)⟩⟩, .regular ⟨.polynomial 31,[43, 78, 20],⟨areaIndex (0,5,7),false,(145557/250000)⟩⟩,
   .regular ⟨.polynomial 32,[79, 4, 56],⟨areaIndex (0,3,8),true,(312863/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 5, 51],⟨areaIndex (0,5,7),true,(74373/200000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 6, 52],⟨areaIndex (0,5,8),false,(72473/200000)⟩⟩, .regular ⟨.polynomial 34,[13, 16, 53],⟨areaIndex (1,5,7),true,(9403/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(9403/25000)⟩, ⟨areaIndex (0,5,8),false,(72473/200000)⟩, ⟨areaIndex (0,5,7),true,(74373/200000)⟩,
   ⟨areaIndex (0,3,8),true,(312863/1000000)⟩, ⟨areaIndex (0,5,7),false,(145557/250000)⟩, ⟨areaIndex (4,7,8),true,(51619/500000)⟩,
   ⟨areaIndex (2,7,8),true,(131317/1000000)⟩, ⟨areaIndex (3,4,8),true,(165581/1000000)⟩, ⟨areaIndex (0,7,8),true,(126863/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(25769/250000)⟩, ⟨areaIndex (0,4,8),true,(51431/500000)⟩, ⟨areaIndex (2,4,7),true,(64421/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[27, 6, 60],⟨areaIndex (2,3,8),true,(379867/1000000)⟩⟩, .regular ⟨.polynomial 36,[61, 25, 17],⟨areaIndex (3,8,9),true,(91419/250000)⟩⟩,
   .regular ⟨.polynomial 37,[60, 11, 54],⟨areaIndex (4,5,9),true,(72269/250000)⟩⟩, .regular ⟨.polynomial 37,[61, 39, 12],⟨areaIndex (5,8,9),false,(96801/500000)⟩⟩,
   .regular ⟨.polynomial 38,[58, 56, 20],⟨areaIndex (5,7,9),true,(76119/250000)⟩⟩, .regular ⟨.polynomial 39,[90],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 40,[3],⟨areaIndex (3,4,9),false,(590017/1000000)⟩⟩, .regular ⟨.polynomial 41,[73],⟨areaIndex (3,5,9),false,(786093/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[69],⟨areaIndex (3,4,5),false,(185093/1000000)⟩⟩, .regular ⟨.polynomial 42,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[59, 17, 20, 13, 38, 90],⟨areaIndex (0,8,9),true,(69541/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[59, 36, 13, 94, 103, 85],⟨areaIndex (1,3,7),true,(124941/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(124941/1000000)⟩, ⟨areaIndex (0,8,9),true,(69541/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,4,5),false,(185093/1000000)⟩, ⟨areaIndex (3,5,9),false,(786093/1000000)⟩, ⟨areaIndex (3,4,9),false,(590017/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (5,7,9),true,(76119/250000)⟩, ⟨areaIndex (5,8,9),false,(96801/500000)⟩,
   ⟨areaIndex (4,5,9),true,(72269/250000)⟩, ⟨areaIndex (3,8,9),true,(91419/250000)⟩, ⟨areaIndex (2,3,8),true,(379867/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[60, 37, 14, 95, 101, 82],⟨areaIndex (2,3,7),true,(85391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[61, 26, 34, 16, 105, 87],⟨areaIndex (1,3,8),true,(33679/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[62, 27, 35, 17, 100, 82, 29],⟨areaIndex (2,8,9),true,(55849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[62, 75, 23, 98, 63, 16],⟨areaIndex (0,5,7),false,(14463/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[63, 76, 24, 99, 104, 6, 49],⟨areaIndex (2,5,7),false,(539147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[64, 77, 25, 100, 102, 24],⟨areaIndex (3,4,7),true,(165119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[65, 78, 26, 101, 102, 31],⟨areaIndex (3,5,7),true,(16191/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[66, 79, 27, 102, 97, 11, 15],⟨areaIndex (5,7,9),false,(87983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 74, 28, 41, 105, 86, 2],⟨areaIndex (3,4,8),true,(104281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[5, 75, 29, 42, 105, 2],⟨areaIndex (3,5,8),true,(19263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[67, 1, 94, 8, 114, 71],⟨areaIndex (0,3,8),false,(113473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[68, 2, 95, 9, 68],⟨areaIndex (1,3,8),false,(548459/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(548459/1000000)⟩, ⟨areaIndex (0,3,8),false,(113473/250000)⟩, ⟨areaIndex (3,5,8),true,(19263/125000)⟩,
   ⟨areaIndex (3,4,8),true,(104281/500000)⟩, ⟨areaIndex (5,7,9),false,(87983/200000)⟩, ⟨areaIndex (3,5,7),true,(16191/100000)⟩,
   ⟨areaIndex (3,4,7),true,(165119/1000000)⟩, ⟨areaIndex (2,5,7),false,(539147/1000000)⟩, ⟨areaIndex (0,5,7),false,(14463/25000)⟩,
   ⟨areaIndex (2,8,9),true,(55849/500000)⟩, ⟨areaIndex (1,3,8),true,(33679/100000)⟩, ⟨areaIndex (2,3,7),true,(85391/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[68, 5, 24, 12, 100, 92, 39],⟨areaIndex (2,7,9),true,(99551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[1, 85, 42, 13, 100, 4],⟨areaIndex (3,4,7),true,(16727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[2, 86, 43, 14, 100, 4],⟨areaIndex (3,5,7),true,(170467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[68, 85, 46, 94, 2, 83, 22],⟨areaIndex (7,8,9),true,(28659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 82, 34, 47, 98, 1],⟨areaIndex (3,5,8),true,(33521/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[22, 85, 53, 3, 28, 96, 14],⟨areaIndex (2,7,8),true,(143517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[22, 25, 54, 3, 21, 23],⟨areaIndex (3,4,7),false,(282057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[23, 83, 29, 2, 21, 99],⟨areaIndex (2,3,8),false,(146621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[24, 84, 30, 3, 102, 47],⟨areaIndex (2,5,8),true,(60557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[25, 85, 31, 4, 25],⟨areaIndex (3,8,9),false,(32843/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[0, 6, 58, 94, 11, 62],⟨areaIndex (0,3,7),false,(22021/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,8, true⟩,[1, 7, 59, 95, 38, 24],⟨areaIndex (0,7,8),true,(134543/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(134543/1000000)⟩, ⟨areaIndex (0,3,7),false,(22021/125000)⟩, ⟨areaIndex (3,8,9),false,(32843/62500)⟩,
   ⟨areaIndex (2,5,8),true,(60557/500000)⟩, ⟨areaIndex (2,3,8),false,(146621/250000)⟩, ⟨areaIndex (3,4,7),false,(282057/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(143517/1000000)⟩, ⟨areaIndex (3,5,8),true,(33521/200000)⟩, ⟨areaIndex (7,8,9),true,(28659/200000)⟩,
   ⟨areaIndex (3,5,7),true,(170467/1000000)⟩, ⟨areaIndex (3,4,7),true,(16727/100000)⟩, ⟨areaIndex (2,7,9),true,(99551/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[2, 8, 60, 96, 4, 104],⟨areaIndex (2,3,7),false,(306303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[3, 9, 61, 97, 8, 98],⟨areaIndex (3,5,7),true,(34401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[4, 10, 62, 98, 104, 96, 35],⟨areaIndex (4,5,7),true,(127701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[19, 11, 91, 93, 87, 4, 67],⟨areaIndex (0,3,8),false,(426291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[20, 12, 92, 94, 30, 3, 108],⟨areaIndex (2,3,8),false,(284303/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[21, 13, 93, 95, 3, 102],⟨areaIndex (3,5,8),true,(183077/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[102, 47],⟨areaIndex (0,3,4),true,(43943/62500)⟩⟩, .regular ⟨.polynomial 1,[91, 126, 5],⟨areaIndex (0,5,7),false,(561399/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[127, 8, 104],⟨areaIndex (0,3,8),true,(320543/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 128, 105],⟨areaIndex (0,7,8),false,(240291/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 16, 106],⟨areaIndex (2,3,8),true,(407299/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 17, 101],⟨areaIndex (2,5,7),true,(357631/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(357631/1000000)⟩, ⟨areaIndex (2,3,8),true,(407299/1000000)⟩, ⟨areaIndex (0,7,8),false,(240291/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(320543/1000000)⟩, ⟨areaIndex (0,5,7),false,(561399/1000000)⟩, ⟨areaIndex (0,3,4),true,(43943/62500)⟩,
   ⟨areaIndex (3,5,8),true,(183077/1000000)⟩, ⟨areaIndex (2,3,8),false,(284303/500000)⟩, ⟨areaIndex (0,3,8),false,(426291/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(127701/1000000)⟩, ⟨areaIndex (3,5,7),true,(34401/200000)⟩, ⟨areaIndex (2,3,7),false,(306303/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 47,[108, 72, 20],⟨areaIndex (3,8,9),true,(78099/200000)⟩⟩, .regular ⟨.polynomial 48,[103, 101, 21],⟨areaIndex (5,7,9),true,(65859/200000)⟩⟩,
   .regular ⟨.polynomial 49,[143, 134, 140, 139, 44],⟨areaIndex (0,2,5),true,(351233/1000000)⟩⟩, .regular ⟨.polynomial 3,[144, 125, 141, 82, 45],⟨areaIndex (1,2,5),true,(39083/125000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 120, 128, 122, 98],⟨areaIndex (2,5,9),true,(18087/125000)⟩⟩, .regular ⟨.polynomial 50,[145, 15, 136, 127, 101],⟨areaIndex (1,3,7),true,(64889/500000)⟩⟩,
   .regular ⟨.polynomial 7,[143, 115, 138, 122, 44],⟨areaIndex (0,3,9),true,(106103/250000)⟩⟩, .regular ⟨.polynomial 8,[144, 115, 138, 8, 15],⟨areaIndex (2,3,7),true,(7583/40000)⟩⟩,
   .regular ⟨.polynomial 51,[104, 25, 139, 122, 13],⟨areaIndex (3,5,7),false,(319227/1000000)⟩⟩, .regular ⟨.polynomial 10,[141, 117, 140, 15, 17],⟨areaIndex (3,5,7),true,(191343/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[141, 9, 3, 118, 18],⟨areaIndex (3,7,9),true,(8889/50000)⟩⟩, .regular ⟨.polynomial 14,[143, 111, 137, 17, 51],⟨areaIndex (0,5,8),true,(180749/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(180749/1000000)⟩, ⟨areaIndex (3,7,9),true,(8889/50000)⟩, ⟨areaIndex (3,5,7),true,(191343/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(319227/1000000)⟩, ⟨areaIndex (2,3,7),true,(7583/40000)⟩, ⟨areaIndex (0,3,9),true,(106103/250000)⟩,
   ⟨areaIndex (1,3,7),true,(64889/500000)⟩, ⟨areaIndex (2,5,9),true,(18087/125000)⟩, ⟨areaIndex (1,2,5),true,(39083/125000)⟩,
   ⟨areaIndex (0,2,5),true,(351233/1000000)⟩, ⟨areaIndex (5,7,9),true,(65859/200000)⟩, ⟨areaIndex (3,8,9),true,(78099/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 53,[134, 10, 131, 2, 52],⟨areaIndex (1,5,7),true,(425511/1000000)⟩⟩, .regular ⟨.polynomial 16,[131, 113, 8, 19, 53],⟨areaIndex (2,5,8),true,(124453/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 116, 1, 122, 5],⟨areaIndex (1,7,8),true,(161771/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 117, 15, 123, 6],⟨areaIndex (2,7,8),true,(19927/125000)⟩⟩,
   .regular ⟨.polynomial 56,[124, 14, 5, 118, 7],⟨areaIndex (7,8,9),true,(5909/40000)⟩⟩, .regular ⟨.polynomial 17,[20, 119, 5, 125, 19],⟨areaIndex (3,5,8),true,(38803/200000)⟩⟩,
   .regular ⟨.polynomial 25,[158, 124, 150, 138, 156, 45, 110],⟨areaIndex (0,4,8),true,(108069/1000000)⟩⟩, .regular ⟨.polynomial 26,[128, 134, 14, 46, 135, 125, 57],⟨areaIndex (4,8,9),true,(7123/62500)⟩⟩,
   .regular ⟨.polynomial 27,[151, 0, 128, 148, 23, 124, 61],⟨areaIndex (0,7,8),true,(7787/50000)⟩⟩, .regular ⟨.polynomial 28,[26, 123, 2, 11, 24, 30, 25],⟨areaIndex (3,4,8),true,(113109/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 124, 136, 1, 151, 130, 118],⟨areaIndex (4,7,8),true,(10751/100000)⟩⟩, .regular ⟨.polynomial 57,[160, 21, 155, 46, 20, 12, 61],⟨areaIndex (0,7,9),true,(312631/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(312631/1000000)⟩, ⟨areaIndex (4,7,8),true,(10751/100000)⟩, ⟨areaIndex (3,4,8),true,(113109/500000)⟩,
   ⟨areaIndex (0,7,8),true,(7787/50000)⟩, ⟨areaIndex (4,8,9),true,(7123/62500)⟩, ⟨areaIndex (0,4,8),true,(108069/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(38803/200000)⟩, ⟨areaIndex (7,8,9),true,(5909/40000)⟩, ⟨areaIndex (2,7,8),true,(19927/125000)⟩,
   ⟨areaIndex (1,7,8),true,(161771/1000000)⟩, ⟨areaIndex (2,5,8),true,(124453/1000000)⟩, ⟨areaIndex (1,5,7),true,(425511/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 58,[27, 12, 6],⟨areaIndex (0,3,5),true,(695307/1000000)⟩⟩, .regular ⟨.polynomial 32,[156, 4, 133],⟨areaIndex (0,3,8),true,(17087/50000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 11, 134],⟨areaIndex (1,3,8),true,(384549/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 11, 135],⟨areaIndex (2,3,8),true,(441991/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 12, 130],⟨areaIndex (2,5,7),true,(376869/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 18, 27],⟨areaIndex (3,5,9),true,(349209/500000)⟩⟩,
   .regular ⟨.polynomial 36,[138, 19, 13],⟨areaIndex (3,8,9),true,(83701/200000)⟩⟩, .regular ⟨.polynomial 37,[137, 11, 131],⟨areaIndex (4,5,9),true,(4687/15625)⟩⟩,
   .regular ⟨.polynomial 38,[134, 132, 15],⟨areaIndex (5,7,9),true,(13349/40000)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (3,4,9),false,(4633/8000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (3,4,5),false,(7227/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[131, 17, 23, 9, 131],⟨areaIndex (0,5,8),false,(290649/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(290649/1000000)⟩, ⟨areaIndex (3,4,5),false,(7227/40000)⟩, ⟨areaIndex (3,4,9),false,(4633/8000)⟩,
   ⟨areaIndex (5,7,9),true,(13349/40000)⟩, ⟨areaIndex (4,5,9),true,(4687/15625)⟩, ⟨areaIndex (3,8,9),true,(83701/200000)⟩,
   ⟨areaIndex (3,5,9),true,(349209/500000)⟩, ⟨areaIndex (2,5,7),true,(376869/1000000)⟩, ⟨areaIndex (2,3,8),true,(441991/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(384549/1000000)⟩, ⟨areaIndex (0,3,8),true,(17087/50000)⟩, ⟨areaIndex (0,3,5),true,(695307/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[44, 144, 15, 167, 132, 0],⟨areaIndex (0,5,7),false,(105847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[45, 145, 16, 168, 174, 9],⟨areaIndex (2,3,7),true,(197143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[46, 146, 17, 169, 35, 76, 119],⟨areaIndex (2,5,7),false,(96401/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[47, 147, 18, 170, 44, 17],⟨areaIndex (3,4,7),true,(101369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[48, 148, 19, 171, 15, 22],⟨areaIndex (3,5,7),true,(38803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[49, 149, 20, 172, 34, 10],⟨areaIndex (3,7,9),true,(183891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,7, false⟩,[5, 144, 21, 30, 177, 13],⟨areaIndex (2,7,8),true,(163243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[6, 145, 22, 31, 48, 157, 3],⟨areaIndex (3,4,8),true,(118843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,7,9, true⟩,[7, 146, 23, 32, 20, 11],⟨areaIndex (7,8,9),true,(153143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[138, 1, 165, 18, 185, 142],⟨areaIndex (0,3,8),false,(210357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[53, 154, 3, 8, 183, 0],⟨areaIndex (0,3,7),false,(155609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[8, 149, 4, 33, 184, 143, 0],⟨areaIndex (0,3,8),false,(10117/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(10117/25000)⟩, ⟨areaIndex (0,3,7),false,(155609/1000000)⟩, ⟨areaIndex (0,3,8),false,(210357/500000)⟩,
   ⟨areaIndex (7,8,9),true,(153143/1000000)⟩, ⟨areaIndex (3,4,8),true,(118843/500000)⟩, ⟨areaIndex (2,7,8),true,(163243/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(183891/1000000)⟩, ⟨areaIndex (3,5,7),true,(38803/200000)⟩, ⟨areaIndex (3,4,7),true,(101369/500000)⟩,
   ⟨areaIndex (2,5,7),false,(96401/200000)⟩, ⟨areaIndex (2,3,7),true,(197143/1000000)⟩, ⟨areaIndex (0,5,7),false,(105847/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 150, 5, 34, 166, 7],⟨areaIndex (3,5,8),true,(24763/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, true⟩,[15, 153, 7, 9, 89, 133],⟨areaIndex (5,7,9),false,(192513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[90, 17, 8, 9, 15, 16],⟨areaIndex (3,4,7),false,(30007/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[91, 151, 20, 2, 91],⟨areaIndex (3,8,9),false,(494989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[0, 7, 10, 160, 4, 45],⟨areaIndex (0,3,7),false,(61853/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[3, 8, 153, 155, 149, 0, 46],⟨areaIndex (0,3,8),false,(354549/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[162, 31],⟨areaIndex (0,3,4),true,(4421/6250)⟩⟩, .regular ⟨.polynomial 9,[0, 163, 186, 11, 4],⟨areaIndex (0,3,8),true,(366119/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(366119/1000000)⟩, ⟨areaIndex (0,3,4),true,(4421/6250)⟩, ⟨areaIndex (0,3,8),false,(354549/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(61853/500000)⟩, ⟨areaIndex (3,8,9),false,(494989/1000000)⟩, ⟨areaIndex (3,4,7),false,(30007/125000)⟩,
   ⟨areaIndex (5,7,9),false,(192513/500000)⟩, ⟨areaIndex (3,5,8),true,(24763/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,3,8)) (low := (366119/1000000))
    (high := (354549/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmmStage1
