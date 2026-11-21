module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120109/1000000),(53277/125000)), ((21139/200000),(20901/125000)), ((135501/250000),(218387/250000)), ((606061/1000000),(907/1000)), ((444731/1000000),(1165687/2000000)), ((54389/62500),(1)), ((131607/500000),(592799/1000000)), ((190303/1000000),(523873/1000000)), ((58313/100000),(845361/1000000)), ((213109/1000000),(21331/40000)), ((216451/1000000),(74291/200000)), ((49431/62500),(420219/500000)), ((947283/1000000),(1)), ((120109/1000000),(4067/10000))]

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,8) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,8) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(226790260801/400000000000)⟩, ⟨areaIndex (4,5,8),false,(15234363403/125000000000)⟩, ⟨areaIndex (4,5,7),false,(985405551277/2000000000000)⟩,
   ⟨areaIndex (4,5,6),false,(37857489471/80000000000)⟩, ⟨areaIndex (3,4,8),false,(463130775667/2000000000000)⟩, ⟨areaIndex (2,5,9),false,(1696072567/2500000000)⟩,
   ⟨areaIndex (2,5,8),false,(38388115597/125000000000)⟩, ⟨areaIndex (2,4,9),false,(4975569291/10000000000)⟩, ⟨areaIndex (2,4,5),false,(77571245899/125000000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(546222611/1000000000)⟩, ⟨areaIndex (1,8,9),false,(369152556593/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(1874582313/2000000000)⟩, ⟨areaIndex (1,5,8),false,(35459009441/100000000000)⟩, ⟨areaIndex (1,4,9),false,(213395931269/250000000000)⟩,
   ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,9),false,(140744111151/200000000000)⟩, ⟨areaIndex (1,3,8),false,(342241506737/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(172207125701/250000000000)⟩, ⟨areaIndex (1,2,8),false,(322666419807/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(767853/1000000)⟩, ⟨areaIndex (0,8,9),false,(720329/1000000)⟩, ⟨areaIndex (0,4,9),false,(879891/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(1025677500117/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(879891/1000000)⟩, ⟨areaIndex (0,2,3),false,(13221935963/15625000000)⟩,
   ⟨areaIndex (0,1,5),false,(18390601791/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(3864464157/31250000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(194697613161/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(444731/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(605273319949/2000000000000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(1987894181/5000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(3130720813/7812500000)⟩,
   ⟨areaIndex (1,3,8),true,(5828224091/12500000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(103256729137/125000000000)⟩, ⟨areaIndex (1,3,4),true,(911621203/2000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93699/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(34577649511/200000000000)⟩, ⟨areaIndex (0,5,8),true,(12013246951/125000000000)⟩, ⟨areaIndex (0,5,7),true,(3236429813/12500000000)⟩,
   ⟨areaIndex (0,5,6),true,(7304320107/62500000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(55501/125000)⟩, ⟨areaIndex (0,3,4),true,(36695271337/125000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(62568086379/125000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(24224136281/250000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (226790260801/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (15234363403/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (985405551277/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (37857489471/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (463130775667/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1696072567/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (38388115597/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (4975569291/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (77571245899/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (546222611/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (369152556593/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1874582313/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (35459009441/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (213395931269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140744111151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (342241506737/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (172207125701/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (322666419807/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (767853/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (720329/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (879891/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1025677500117/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (879891/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (13221935963/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (18390601791/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (3864464157/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (194697613161/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (444731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (605273319949/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (1987894181/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (3130720813/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (5828224091/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (103256729137/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (911621203/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (93699/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (34577649511/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (12013246951/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (3236429813/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (7304320107/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (55501/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (36695271337/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (62568086379/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (24224136281/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,8,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 5 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 0 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 4 0 7 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 6 1 5 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 7 0 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 8 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 8 0 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 8 2 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 6 8 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,1,3,5)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,2,5,6)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,5,6)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,5,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[(4,5,6),(4,5,7)]), ((-1023/1000),[(4,5,6)]), ((1023/1000),[(5,6,7)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[(4,5,7),(4,5,6)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,6,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 6) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (1,2,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,2,8) 6

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,4,7) 6

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,5,6) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (4,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,2,3,6,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 4 3 5 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 5 9 2 3 4 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 8 0 2 3 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 8 9 0 1 4 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,6,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (2,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (4,5,6,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 8 9 1 3 4 6

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[77, 72, 46],⟨areaIndex (0,2,5),true,(302869/1000000)⟩⟩, .regular ⟨.polynomial 1,[74, 71, 36],⟨areaIndex (0,4,5),true,(56421/200000)⟩⟩,
   .regular ⟨.polynomial 2,[73, 70, 32],⟨areaIndex (0,5,9),true,(222457/500000)⟩⟩, .regular ⟨.polynomial 3,[72, 71, 31],⟨areaIndex (0,8,9),true,(44861/125000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 47, 34],⟨areaIndex (2,5,7),false,(49243/100000)⟩⟩, .regular ⟨.polynomial 5,[40, 38, 34],⟨areaIndex (4,5,9),true,(154831/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 41, 35],⟨areaIndex (4,8,9),false,(23811/62500)⟩⟩, .regular ⟨.polynomial 6,[91, 60, 87, 72, 27],⟨areaIndex (0,1,9),true,(113977/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[91, 67, 90, 72, 26],⟨areaIndex (0,1,4),true,(6229/40000)⟩⟩, .regular ⟨.polynomial 8,[72, 67, 71, 68, 28],⟨areaIndex (1,5,6),true,(16563/100000)⟩⟩,
   .regular ⟨.polynomial 9,[89, 57, 88, 59, 20],⟨areaIndex (0,2,7),true,(203383/1000000)⟩⟩, .regular ⟨.polynomial 10,[62, 58, 60, 59, 21],⟨areaIndex (2,5,7),true,(4847/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4847/25000)⟩, ⟨areaIndex (0,2,7),true,(203383/1000000)⟩, ⟨areaIndex (1,5,6),true,(16563/100000)⟩,
   ⟨areaIndex (0,1,4),true,(6229/40000)⟩, ⟨areaIndex (0,1,9),true,(113977/1000000)⟩, ⟨areaIndex (4,8,9),false,(23811/62500)⟩,
   ⟨areaIndex (4,5,9),true,(154831/500000)⟩, ⟨areaIndex (2,5,7),false,(49243/100000)⟩, ⟨areaIndex (0,8,9),true,(44861/125000)⟩,
   ⟨areaIndex (0,5,9),true,(222457/500000)⟩, ⟨areaIndex (0,4,5),true,(56421/200000)⟩, ⟨areaIndex (0,2,5),true,(302869/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[3, 47, 85, 71, 36],⟨areaIndex (1,4,8),true,(100909/1000000)⟩⟩, .regular ⟨.polynomial 12,[91, 48, 86, 61, 37],⟨areaIndex (2,4,8),true,(171419/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 8, 71, 49, 29],⟨areaIndex (4,8,9),true,(41087/250000)⟩⟩, .regular ⟨.polynomial 14,[97, 52, 13, 5, 30],⟨areaIndex (0,5,6),true,(24937/200000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 45, 13, 51, 16],⟨areaIndex (0,5,8),true,(119251/1000000)⟩⟩, .regular ⟨.polynomial 16,[80, 48, 73, 56, 30],⟨areaIndex (3,5,7),true,(320927/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 54, 65, 0, 13],⟨areaIndex (3,4,7),true,(113301/1000000)⟩⟩, .regular ⟨.polynomial 18,[99, 4, 92, 72, 41],⟨areaIndex (1,4,8),true,(27927/250000)⟩⟩,
   .regular ⟨.polynomial 19,[80, 51, 74, 59, 33],⟨areaIndex (3,7,8),true,(97731/500000)⟩⟩, .regular ⟨.polynomial 20,[81, 50, 74, 60, 34],⟨areaIndex (3,8,9),true,(152153/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 53, 76, 57, 35],⟨areaIndex (4,7,8),true,(12809/125000)⟩⟩, .regular ⟨.polynomial 22,[3, 52, 76, 58, 16],⟨areaIndex (1,5,8),true,(196681/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(196681/1000000)⟩, ⟨areaIndex (4,7,8),true,(12809/125000)⟩, ⟨areaIndex (3,8,9),true,(152153/500000)⟩,
   ⟨areaIndex (3,7,8),true,(97731/500000)⟩, ⟨areaIndex (1,4,8),true,(27927/250000)⟩, ⟨areaIndex (3,4,7),true,(113301/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(320927/1000000)⟩, ⟨areaIndex (0,5,8),true,(119251/1000000)⟩, ⟨areaIndex (0,5,6),true,(24937/200000)⟩,
   ⟨areaIndex (4,8,9),true,(41087/250000)⟩, ⟨areaIndex (2,4,8),true,(171419/1000000)⟩, ⟨areaIndex (1,4,8),true,(100909/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[4, 53, 77, 59, 37],⟨areaIndex (4,8,9),true,(52829/250000)⟩⟩, .regular ⟨.polynomial 23,[17, 53, 93, 78, 47],⟨areaIndex (1,7,9),true,(26079/250000)⟩⟩,
   .regular ⟨.polynomial 24,[83, 54, 0, 1, 37],⟨areaIndex (4,7,9),true,(29319/250000)⟩⟩, .regular ⟨.polynomial 25,[103, 3, 67, 109, 100, 90, 42],⟨areaIndex (0,3,8),true,(245709/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 106, 96, 76, 25, 75, 35],⟨areaIndex (0,5,7),true,(64961/250000)⟩⟩, .regular ⟨.polynomial 27,[57, 107, 25, 76, 97, 15, 36],⟨areaIndex (0,7,8),true,(192679/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 74, 59, 96, 83, 76, 42],⟨areaIndex (2,6,8),true,(48801/500000)⟩⟩, .regular ⟨.polynomial 29,[110, 67, 106, 78, 30, 12, 40],⟨areaIndex (0,4,7),true,(11341/40000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 67, 95, 105, 114, 72, 57],⟨areaIndex (1,4,8),true,(31657/250000)⟩⟩, .regular ⟨.polynomial 31,[112, 68, 84, 106, 32, 73, 58],⟨areaIndex (2,4,8),true,(44679/250000)⟩⟩,
   .regular ⟨.polynomial 32,[86, 65, 81, 73, 83, 69, 40],⟨areaIndex (3,4,7),true,(36993/250000)⟩⟩, .regular ⟨.polynomial 33,[87, 67, 77, 4, 86, 69, 43],⟨areaIndex (3,6,8),true,(32797/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(32797/200000)⟩, ⟨areaIndex (3,4,7),true,(36993/250000)⟩, ⟨areaIndex (2,4,8),true,(44679/250000)⟩,
   ⟨areaIndex (1,4,8),true,(31657/250000)⟩, ⟨areaIndex (0,4,7),true,(11341/40000)⟩, ⟨areaIndex (2,6,8),true,(48801/500000)⟩,
   ⟨areaIndex (0,7,8),true,(192679/1000000)⟩, ⟨areaIndex (0,5,7),true,(64961/250000)⟩, ⟨areaIndex (0,3,8),true,(245709/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(29319/250000)⟩, ⟨areaIndex (1,7,9),true,(26079/250000)⟩, ⟨areaIndex (4,8,9),true,(52829/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[119, 63, 54],⟨areaIndex (0,3,5),false,(107287/125000)⟩⟩, .regular ⟨.polynomial 35,[114, 21, 83],⟨areaIndex (0,2,5),true,(62137/200000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 21, 77],⟨areaIndex (0,3,5),true,(11449/25000)⟩⟩, .regular ⟨.polynomial 37,[112, 22, 74],⟨areaIndex (0,4,5),true,(305251/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 108, 70],⟨areaIndex (0,5,9),true,(111461/250000)⟩⟩, .regular ⟨.polynomial 39,[107, 31, 87],⟨areaIndex (1,2,5),true,(35163/100000)⟩⟩,
   .regular ⟨.polynomial 40,[59, 95, 20],⟨areaIndex (1,3,9),true,(156911/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 19, 78],⟨areaIndex (1,4,5),true,(416309/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[93, 91, 9],⟨areaIndex (2,3,4),true,(83493/250000)⟩⟩, .regular ⟨.polynomial 43,[49, 84, 46],⟨areaIndex (3,4,5),false,(260441/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[85, 25, 77],⟨areaIndex (3,5,7),true,(190731/500000)⟩⟩, .regular ⟨.polynomial 45,[86, 25, 76],⟨areaIndex (3,5,9),true,(245153/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(245153/500000)⟩, ⟨areaIndex (3,5,7),true,(190731/500000)⟩, ⟨areaIndex (3,4,5),false,(260441/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(83493/250000)⟩, ⟨areaIndex (1,4,5),true,(416309/1000000)⟩, ⟨areaIndex (1,3,9),true,(156911/500000)⟩,
   ⟨areaIndex (1,2,5),true,(35163/100000)⟩, ⟨areaIndex (0,5,9),true,(111461/250000)⟩, ⟨areaIndex (0,4,5),true,(305251/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(11449/25000)⟩, ⟨areaIndex (0,2,5),true,(62137/200000)⟩, ⟨areaIndex (0,3,5),false,(107287/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[83, 25, 79],⟨areaIndex (4,5,7),true,(36059/125000)⟩⟩, .regular ⟨.polynomial 47,[84, 24, 78],⟨areaIndex (4,5,9),true,(99329/250000)⟩⟩,
   .support 48 ⟨areaIndex (4,5,6), areaIndex (4,5,7), areaIndex (5,6,7), (1023/1000)⟩ [87, 52] ⟨areaIndex (5,6,7),true,(72313/500000)⟩, .support 49 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [2, 54] ⟨areaIndex (4,6,7),true,(15503/100000)⟩,
   .regular ⟨.polynomial 50,[94],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[79, 103, 127, 130, 126, 19, 93],⟨areaIndex (4,6,8),true,(5121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[78, 89, 37, 127, 136, 69],⟨areaIndex (1,5,8),false,(354589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[79, 90, 38, 128, 136, 113, 45],⟨areaIndex (1,6,8),true,(10617/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[80, 91, 39, 129, 45, 103, 44],⟨areaIndex (2,7,8),true,(131311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[80, 30, 125, 25, 141, 124, 122],⟨areaIndex (1,2,7),true,(3837/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[80, 86, 126, 28, 140, 3, 70],⟨areaIndex (1,5,7),false,(364521/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[78, 100, 117, 121, 141, 20, 19],⟨areaIndex (0,5,6),true,(17093/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(17093/100000)⟩, ⟨areaIndex (1,5,7),false,(364521/500000)⟩, ⟨areaIndex (1,2,7),true,(3837/31250)⟩,
   ⟨areaIndex (2,7,8),true,(131311/1000000)⟩, ⟨areaIndex (1,6,8),true,(10617/100000)⟩, ⟨areaIndex (1,5,8),false,(354589/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(5121/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,6,7),true,(15503/100000)⟩,
   ⟨areaIndex (5,6,7),true,(72313/500000)⟩, ⟨areaIndex (4,5,9),true,(99329/250000)⟩, ⟨areaIndex (4,5,7),true,(36059/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[79, 101, 118, 122, 123, 16],⟨areaIndex (1,5,6),true,(167733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[80, 102, 119, 123, 76, 15],⟨areaIndex (4,5,6),false,(737/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[79, 26, 6, 124, 19, 115],⟨areaIndex (1,6,9),true,(142969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[79, 101, 37, 124, 30, 103, 38],⟨areaIndex (4,7,8),true,(2827/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[5, 13, 119, 3, 117, 93, 92],⟨areaIndex (6,8,9),true,(8489/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[76, 0, 2, 9, 128, 104, 17],⟨areaIndex (3,5,6),true,(360849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[76, 31, 113, 115, 150, 149, 57],⟨areaIndex (0,1,7),true,(135347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[77, 32, 114, 116, 25, 130, 23],⟨areaIndex (1,5,7),true,(443417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[78, 33, 115, 117, 15, 110],⟨areaIndex (3,5,7),false,(291157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[79, 34, 116, 118, 77, 23],⟨areaIndex (4,5,7),false,(113399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[80, 35, 117, 119, 116, 4, 107],⟨areaIndex (5,6,7),true,(5321/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[18, 24, 59, 120, 26, 113],⟨areaIndex (3,4,7),true,(37499/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(37499/250000)⟩, ⟨areaIndex (5,6,7),true,(5321/31250)⟩, ⟨areaIndex (4,5,7),false,(113399/250000)⟩,
   ⟨areaIndex (3,5,7),false,(291157/500000)⟩, ⟨areaIndex (1,5,7),true,(443417/1000000)⟩, ⟨areaIndex (0,1,7),true,(135347/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(360849/1000000)⟩, ⟨areaIndex (6,8,9),true,(8489/40000)⟩, ⟨areaIndex (4,7,8),true,(2827/25000)⟩,
   ⟨areaIndex (1,6,9),true,(142969/1000000)⟩, ⟨areaIndex (4,5,6),false,(737/1600)⟩, ⟨areaIndex (1,5,6),true,(167733/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[79, 45, 115, 119, 34, 32, 31],⟨areaIndex (0,5,7),true,(33281/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 104, 52, 112, 156, 155, 6],⟨areaIndex (0,1,8),true,(32367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[5, 105, 53, 113, 92, 135],⟨areaIndex (1,3,8),false,(329521/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 106, 54, 114, 138, 7],⟨areaIndex (1,5,8),true,(25343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[7, 107, 55, 115, 126, 122, 121],⟨areaIndex (2,6,8),true,(24541/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 108, 13, 112, 37, 4],⟨areaIndex (0,5,8),true,(6541/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[8, 109, 14, 113, 86, 125],⟨areaIndex (2,4,8),false,(173517/500000)⟩⟩, .regular ⟨.polynomial 51,[22, 110],⟨areaIndex (2,3,5),true,(731161/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[157, 20, 126],⟨areaIndex (0,2,5),true,(35693/100000)⟩⟩, .regular ⟨.polynomial 1,[154, 3, 116],⟨areaIndex (0,4,5),true,(15841/50000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 150, 112],⟨areaIndex (0,5,9),true,(51881/100000)⟩⟩, .regular ⟨.polynomial 52,[25, 144, 132],⟨areaIndex (1,2,3),true,(19299/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(19299/62500)⟩, ⟨areaIndex (0,5,9),true,(51881/100000)⟩, ⟨areaIndex (0,4,5),true,(15841/50000)⟩,
   ⟨areaIndex (0,2,5),true,(35693/100000)⟩, ⟨areaIndex (2,3,5),true,(731161/1000000)⟩, ⟨areaIndex (2,4,8),false,(173517/500000)⟩,
   ⟨areaIndex (0,5,8),true,(6541/50000)⟩, ⟨areaIndex (2,6,8),true,(24541/200000)⟩, ⟨areaIndex (1,5,8),true,(25343/125000)⟩,
   ⟨areaIndex (1,3,8),false,(329521/500000)⟩, ⟨areaIndex (0,1,8),true,(32367/250000)⟩, ⟨areaIndex (0,5,7),true,(33281/100000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[150, 28, 7],⟨areaIndex (1,2,8),true,(103/320)⟩⟩, .regular ⟨.polynomial 54,[52, 9, 120],⟨areaIndex (1,4,5),true,(105593/250000)⟩⟩,
   .regular ⟨.polynomial 55,[144, 141, 34],⟨areaIndex (1,4,7),true,(34103/100000)⟩⟩, .regular ⟨.polynomial 56,[136, 134, 15],⟨areaIndex (2,3,4),true,(83999/250000)⟩⟩,
   .regular ⟨.polynomial 57,[123, 34, 120],⟨areaIndex (4,5,6),true,(14421/50000)⟩⟩, .regular ⟨.polynomial 58,[124, 25, 120],⟨areaIndex (4,5,7),true,(7477/25000)⟩⟩,
   .regular ⟨.polynomial 6,[174, 143, 16, 155, 110],⟨areaIndex (0,1,9),true,(118671/1000000)⟩⟩, .regular ⟨.polynomial 7,[174, 5, 173, 155, 109],⟨areaIndex (0,1,4),true,(80911/500000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 36, 7, 154, 17],⟨areaIndex (1,2,6),true,(19033/200000)⟩⟩, .regular ⟨.polynomial 8,[156, 151, 155, 7, 112],⟨areaIndex (1,5,6),true,(21069/125000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 141, 143, 142, 104],⟨areaIndex (2,5,7),true,(200207/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 130, 62, 5, 110],⟨areaIndex (4,7,8),true,(119393/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(119393/1000000)⟩, ⟨areaIndex (2,5,7),true,(200207/1000000)⟩, ⟨areaIndex (1,5,6),true,(21069/125000)⟩,
   ⟨areaIndex (1,2,6),true,(19033/200000)⟩, ⟨areaIndex (0,1,4),true,(80911/500000)⟩, ⟨areaIndex (0,1,9),true,(118671/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(7477/25000)⟩, ⟨areaIndex (4,5,6),true,(14421/50000)⟩, ⟨areaIndex (2,3,4),true,(83999/250000)⟩,
   ⟨areaIndex (1,4,7),true,(34103/100000)⟩, ⟨areaIndex (1,4,5),true,(105593/250000)⟩, ⟨areaIndex (1,2,8),true,(103/320)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[14, 125, 13, 131, 96],⟨areaIndex (0,5,8),true,(68533/500000)⟩⟩, .regular ⟨.polynomial 61,[8, 128, 132, 26, 27],⟨areaIndex (5,6,8),true,(23511/250000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 73, 171, 151, 120],⟨areaIndex (1,4,8),true,(127581/1000000)⟩⟩, .regular ⟨.polynomial 20,[159, 128, 152, 138, 44],⟨areaIndex (3,8,9),true,(304307/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 129, 153, 135, 45],⟨areaIndex (4,8,9),true,(5387/25000)⟩⟩, .regular ⟨.polynomial 23,[10, 129, 169, 154, 123],⟨areaIndex (1,7,9),true,(52461/500000)⟩⟩,
   .regular ⟨.polynomial 24,[159, 130, 0, 1, 113],⟨areaIndex (4,7,9),true,(118041/1000000)⟩⟩, .regular ⟨.polynomial 62,[56, 4, 134, 167, 142, 16, 118],⟨areaIndex (3,7,8),true,(42129/200000)⟩⟩,
   .regular ⟨.polynomial 30,[187, 139, 167, 177, 186, 144, 67],⟨areaIndex (1,4,8),true,(64907/500000)⟩⟩, .regular ⟨.polynomial 31,[184, 140, 25, 178, 24, 145, 26],⟨areaIndex (0,3,5),true,(238787/500000)⟩⟩,
   .regular ⟨.polynomial 31,[185, 141, 26, 179, 25, 146, 69],⟨areaIndex (2,4,8),true,(193097/1000000)⟩⟩, .regular ⟨.polynomial 63,[19, 137, 154, 59, 156, 57, 112],⟨areaIndex (3,4,7),true,(33547/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33547/200000)⟩, ⟨areaIndex (2,4,8),true,(193097/1000000)⟩, ⟨areaIndex (0,3,5),true,(238787/500000)⟩,
   ⟨areaIndex (1,4,8),true,(64907/500000)⟩, ⟨areaIndex (3,7,8),true,(42129/200000)⟩, ⟨areaIndex (4,7,9),true,(118041/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(52461/500000)⟩, ⟨areaIndex (4,8,9),true,(5387/25000)⟩, ⟨areaIndex (3,8,9),true,(304307/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(127581/1000000)⟩, ⟨areaIndex (5,6,8),true,(23511/250000)⟩, ⟨areaIndex (0,5,8),true,(68533/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[20, 10, 150, 31, 28, 54, 116],⟨areaIndex (3,6,8),true,(189979/1000000)⟩⟩, .regular ⟨.polynomial 64,[188, 140, 3, 52, 28, 5, 56],⟨areaIndex (0,7,8),true,(44639/200000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 139, 28, 163, 192, 9, 125],⟨areaIndex (0,8,9),true,(87489/200000)⟩⟩, .regular ⟨.polynomial 37,[184, 14, 146],⟨areaIndex (0,4,5),true,(161533/500000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 18, 158],⟨areaIndex (1,2,5),true,(356717/1000000)⟩⟩, .regular ⟨.polynomial 66,[20, 57, 36],⟨areaIndex (1,2,8),true,(8101/25000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 167, 14],⟨areaIndex (1,3,9),true,(67853/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 39, 150],⟨areaIndex (1,4,5),true,(212779/500000)⟩⟩,
   .regular ⟨.polynomial 42,[165, 163, 8],⟨areaIndex (2,3,4),true,(70747/200000)⟩⟩, .regular ⟨.polynomial 67,[164, 160, 14],⟨areaIndex (2,4,9),true,(304041/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[157, 14, 149],⟨areaIndex (3,5,7),true,(79329/200000)⟩⟩, .regular ⟨.polynomial 45,[158, 19, 148],⟨areaIndex (3,5,9),true,(490307/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(490307/1000000)⟩, ⟨areaIndex (3,5,7),true,(79329/200000)⟩, ⟨areaIndex (2,4,9),true,(304041/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(70747/200000)⟩, ⟨areaIndex (1,4,5),true,(212779/500000)⟩, ⟨areaIndex (1,3,9),true,(67853/200000)⟩,
   ⟨areaIndex (1,2,8),true,(8101/25000)⟩, ⟨areaIndex (1,2,5),true,(356717/1000000)⟩, ⟨areaIndex (0,4,5),true,(161533/500000)⟩,
   ⟨areaIndex (0,8,9),true,(87489/200000)⟩, ⟨areaIndex (0,7,8),true,(44639/200000)⟩, ⟨areaIndex (3,6,8),true,(189979/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 68,[155, 66, 22],⟨areaIndex (4,5,6),true,(36183/125000)⟩⟩, .regular ⟨.polynomial 46,[156, 25, 152],⟨areaIndex (4,5,7),true,(305393/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[157, 21, 151],⟨areaIndex (4,5,9),true,(10037/25000)⟩⟩, .support 49 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 61] ⟨areaIndex (4,6,7),true,(41971/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[150, 174, 198, 201, 197, 17, 164],⟨areaIndex (4,6,8),true,(13/125)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[149, 160, 28, 198, 206, 183, 31],⟨areaIndex (1,6,8),true,(1067/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[150, 161, 29, 199, 115, 173, 31],⟨areaIndex (2,7,8),true,(66229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[149, 155, 195, 17, 211, 13, 192],⟨areaIndex (1,2,7),true,(122829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[149, 174, 34, 35, 185, 10, 5],⟨areaIndex (4,6,9),true,(363347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[149, 52, 3, 36, 193, 12, 169],⟨areaIndex (3,4,6),true,(41019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[149, 0, 188, 192, 193, 14],⟨areaIndex (1,5,6),true,(84491/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[56, 22, 5, 193, 47, 17],⟨areaIndex (1,2,6),true,(95719/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(95719/1000000)⟩, ⟨areaIndex (1,5,6),true,(84491/500000)⟩, ⟨areaIndex (3,4,6),true,(41019/200000)⟩,
   ⟨areaIndex (4,6,9),true,(363347/1000000)⟩, ⟨areaIndex (1,2,7),true,(122829/1000000)⟩, ⟨areaIndex (2,7,8),true,(66229/500000)⟩,
   ⟨areaIndex (1,6,8),true,(1067/10000)⟩, ⟨areaIndex (4,6,8),true,(13/125)⟩, ⟨areaIndex (4,6,7),true,(41971/250000)⟩,
   ⟨areaIndex (4,5,9),true,(10037/25000)⟩, ⟨areaIndex (4,5,7),true,(305393/1000000)⟩, ⟨areaIndex (4,5,6),true,(36183/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[57, 23, 6, 194, 17, 185],⟨areaIndex (1,6,9),true,(7643/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[148, 168, 57, 28, 197, 175],⟨areaIndex (3,4,8),true,(93443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[149, 169, 58, 29, 47, 12],⟨areaIndex (4,7,8),true,(61217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[149, 6, 2, 193, 217, 23, 52],⟨areaIndex (0,5,6),true,(180593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[150, 33, 34, 49, 62, 209, 25],⟨areaIndex (0,7,8),true,(117829/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[78, 66, 192, 6, 190, 166, 165],⟨areaIndex (6,8,9),true,(233367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[149, 0, 5, 12, 201, 177, 18],⟨areaIndex (3,5,6),true,(191063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[149, 31, 186, 188, 223, 222, 47],⟨areaIndex (0,1,7),true,(68193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[150, 32, 187, 189, 27, 203, 24],⟨areaIndex (1,5,7),true,(448347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[151, 33, 188, 190, 187, 2, 20],⟨areaIndex (5,6,7),true,(43919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[149, 39, 185, 189, 61, 30, 59],⟨areaIndex (0,5,7),true,(367687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[74, 174, 39, 182, 226, 225, 3],⟨areaIndex (0,1,8),true,(64817/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64817/500000)⟩, ⟨areaIndex (0,5,7),true,(367687/1000000)⟩, ⟨areaIndex (5,6,7),true,(43919/250000)⟩,
   ⟨areaIndex (1,5,7),true,(448347/1000000)⟩, ⟨areaIndex (0,1,7),true,(68193/500000)⟩, ⟨areaIndex (3,5,6),true,(191063/500000)⟩,
   ⟨areaIndex (6,8,9),true,(233367/1000000)⟩, ⟨areaIndex (0,7,8),true,(117829/500000)⟩, ⟨areaIndex (0,5,6),true,(180593/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(61217/500000)⟩, ⟨areaIndex (3,4,8),true,(93443/1000000)⟩, ⟨areaIndex (1,6,9),true,(7643/50000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[75, 175, 40, 183, 207, 3],⟨areaIndex (1,5,8),true,(203531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[75, 176, 10, 180, 33, 2],⟨areaIndex (0,5,8),true,(141623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[76, 177, 11, 181, 25, 4],⟨areaIndex (5,6,8),true,(47683/500000)⟩⟩, .regular ⟨.polynomial 51,[20, 178],⟨areaIndex (2,3,5),true,(183077/250000)⟩⟩,
   .regular ⟨.polynomial 0,[225, 12, 194],⟨areaIndex (0,2,5),true,(366593/1000000)⟩⟩, .regular ⟨.polynomial 1,[222, 3, 184],⟨areaIndex (0,4,5),true,(327623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 218, 180],⟨areaIndex (0,5,9),true,(553687/1000000)⟩⟩, .regular ⟨.polynomial 52,[23, 212, 200],⟨areaIndex (1,2,3),true,(308829/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 26, 75],⟨areaIndex (1,2,8),true,(81281/250000)⟩⟩, .regular ⟨.polynomial 54,[48, 8, 188],⟨areaIndex (1,4,5),true,(85269/200000)⟩⟩,
   .regular ⟨.polynomial 55,[212, 209, 30],⟨areaIndex (1,4,7),true,(88471/250000)⟩⟩, .regular ⟨.polynomial 57,[190, 30, 8],⟨areaIndex (4,5,6),true,(146183/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(146183/500000)⟩, ⟨areaIndex (1,4,7),true,(88471/250000)⟩, ⟨areaIndex (1,4,5),true,(85269/200000)⟩,
   ⟨areaIndex (1,2,8),true,(81281/250000)⟩, ⟨areaIndex (1,2,3),true,(308829/1000000)⟩, ⟨areaIndex (0,5,9),true,(553687/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(327623/1000000)⟩, ⟨areaIndex (0,2,5),true,(366593/1000000)⟩, ⟨areaIndex (2,3,5),true,(183077/250000)⟩,
   ⟨areaIndex (5,6,8),true,(47683/500000)⟩, ⟨areaIndex (0,5,8),true,(141623/1000000)⟩, ⟨areaIndex (1,5,8),true,(203531/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[191, 21, 187],⟨areaIndex (4,5,7),true,(154217/500000)⟩⟩, .regular ⟨.polynomial 6,[241, 210, 13, 222, 177],⟨areaIndex (0,1,9),true,(23739/200000)⟩⟩,
   .regular ⟨.polynomial 7,[241, 4, 240, 222, 176],⟨areaIndex (0,1,4),true,(81471/500000)⟩⟩, .regular ⟨.polynomial 59,[7, 33, 6, 221, 84],⟨areaIndex (1,2,6),true,(95879/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[223, 218, 222, 6, 179],⟨areaIndex (1,5,6),true,(2642/15625)⟩⟩, .regular ⟨.polynomial 10,[13, 208, 210, 209, 171],⟨areaIndex (2,5,7),true,(100201/500000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 197, 57, 5, 177],⟨areaIndex (4,7,8),true,(62581/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 192, 12, 198, 163],⟨areaIndex (0,5,8),true,(144559/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 195, 199, 22, 94],⟨areaIndex (5,6,8),true,(95961/1000000)⟩⟩, .regular ⟨.polynomial 22,[60, 194, 218, 200, 110],⟨areaIndex (4,8,9),true,(108033/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 194, 234, 219, 188],⟨areaIndex (1,7,9),true,(4197/40000)⟩⟩, .regular ⟨.polynomial 24,[224, 195, 0, 1, 178],⟨areaIndex (4,7,9),true,(189/1600)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(189/1600)⟩, ⟨areaIndex (1,7,9),true,(4197/40000)⟩, ⟨areaIndex (4,8,9),true,(108033/500000)⟩,
   ⟨areaIndex (5,6,8),true,(95961/1000000)⟩, ⟨areaIndex (0,5,8),true,(144559/1000000)⟩, ⟨areaIndex (4,7,8),true,(62581/500000)⟩,
   ⟨areaIndex (2,5,7),true,(100201/500000)⟩, ⟨areaIndex (1,5,6),true,(2642/15625)⟩, ⟨areaIndex (1,2,6),true,(95879/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(81471/500000)⟩, ⟨areaIndex (0,1,9),true,(23739/200000)⟩, ⟨areaIndex (4,5,7),true,(154217/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[49, 63, 199, 232, 207, 13, 183],⟨areaIndex (3,7,8),true,(217539/1000000)⟩⟩, .regular ⟨.polynomial 30,[252, 204, 232, 242, 251, 35, 132],⟨areaIndex (1,4,8),true,(64931/500000)⟩⟩,
   .regular ⟨.polynomial 31,[249, 205, 22, 243, 21, 36, 133],⟨areaIndex (2,4,8),true,(194457/1000000)⟩⟩, .regular ⟨.polynomial 63,[54, 201, 218, 51, 220, 48, 176],⟨areaIndex (3,4,7),true,(170737/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[55, 7, 214, 95, 24, 47, 180],⟨areaIndex (3,6,8),true,(97907/500000)⟩⟩, .regular ⟨.polynomial 65,[14, 202, 23, 226, 255, 7, 188],⟨areaIndex (0,8,9),true,(22529/50000)⟩⟩,
   .regular ⟨.polynomial 69,[238, 36, 232, 74, 236, 8, 185],⟨areaIndex (3,4,6),true,(209623/1000000)⟩⟩, .regular ⟨.polynomial 37,[248, 11, 210],⟨areaIndex (0,4,5),true,(330559/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 15, 222],⟨areaIndex (1,2,5),true,(357967/1000000)⟩⟩, .regular ⟨.polynomial 66,[17, 51, 100],⟨areaIndex (1,2,8),true,(81321/250000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 33, 213],⟨areaIndex (1,4,5),true,(426393/1000000)⟩⟩, .regular ⟨.polynomial 42,[228, 226, 7],⟨areaIndex (2,3,4),true,(356737/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(356737/1000000)⟩, ⟨areaIndex (1,4,5),true,(426393/1000000)⟩, ⟨areaIndex (1,2,8),true,(81321/250000)⟩,
   ⟨areaIndex (1,2,5),true,(357967/1000000)⟩, ⟨areaIndex (0,4,5),true,(330559/1000000)⟩, ⟨areaIndex (3,4,6),true,(209623/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(22529/50000)⟩, ⟨areaIndex (3,6,8),true,(97907/500000)⟩, ⟨areaIndex (3,4,7),true,(170737/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(194457/1000000)⟩, ⟨areaIndex (1,4,8),true,(64931/500000)⟩, ⟨areaIndex (3,7,8),true,(217539/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 67,[227, 223, 12],⟨areaIndex (2,4,9),true,(2433/8000)⟩⟩, .regular ⟨.polynomial 44,[220, 12, 212],⟨areaIndex (3,5,7),true,(403539/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[217, 57, 17],⟨areaIndex (4,5,6),true,(292961/1000000)⟩⟩, .regular ⟨.polynomial 46,[218, 20, 214],⟨areaIndex (4,5,7),true,(155581/500000)⟩⟩,
   .regular ⟨.polynomial 47,[219, 18, 213],⟨areaIndex (4,5,9),true,(201033/500000)⟩⟩, .support 49 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 123] ⟨areaIndex (4,6,7),true,(34211/200000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[212, 236, 260, 263, 259, 15, 52],⟨areaIndex (4,6,8),true,(104199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[211, 222, 23, 260, 268, 245, 26],⟨areaIndex (1,6,8),true,(53399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[212, 223, 24, 261, 177, 235, 26],⟨areaIndex (2,7,8),true,(132493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[211, 217, 257, 52, 273, 11, 254],⟨areaIndex (1,2,7),true,(122989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[211, 236, 29, 30, 247, 9, 5],⟨areaIndex (4,6,9),true,(181787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[210, 16, 249, 253, 254, 12],⟨areaIndex (1,5,6),true,(33819/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(33819/200000)⟩, ⟨areaIndex (4,6,9),true,(181787/500000)⟩, ⟨areaIndex (1,2,7),true,(122989/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(132493/1000000)⟩, ⟨areaIndex (1,6,8),true,(53399/500000)⟩, ⟨areaIndex (4,6,8),true,(104199/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(34211/200000)⟩, ⟨areaIndex (4,5,9),true,(201033/500000)⟩, ⟨areaIndex (4,5,7),true,(155581/500000)⟩,
   ⟨areaIndex (4,5,6),true,(292961/1000000)⟩, ⟨areaIndex (3,5,7),true,(403539/1000000)⟩, ⟨areaIndex (2,4,9),true,(2433/8000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[117, 19, 4, 254, 40, 14],⟨areaIndex (1,2,6),true,(95947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[118, 20, 5, 255, 78, 246],⟨areaIndex (1,6,9),true,(152911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[209, 229, 49, 24, 258, 236],⟨areaIndex (3,4,8),true,(93451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[210, 230, 50, 25, 40, 11],⟨areaIndex (4,7,8),true,(25159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[210, 5, 2, 254, 278, 20, 45],⟨areaIndex (0,5,6),true,(185749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[211, 29, 30, 42, 53, 270, 23],⟨areaIndex (0,7,8),true,(246317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[139, 56, 253, 6, 251, 227, 226],⟨areaIndex (6,8,9),true,(237821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[210, 0, 5, 11, 262, 238, 79],⟨areaIndex (3,5,6),true,(386601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[210, 28, 247, 249, 284, 283, 41],⟨areaIndex (0,1,7),true,(2134/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[211, 29, 248, 250, 24, 264, 22],⟨areaIndex (1,5,7),true,(449313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[212, 30, 249, 251, 248, 2, 19],⟨areaIndex (5,6,7),true,(177033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[210, 35, 246, 250, 54, 27, 52],⟨areaIndex (0,5,7),true,(380819/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(380819/1000000)⟩, ⟨areaIndex (5,6,7),true,(177033/1000000)⟩, ⟨areaIndex (1,5,7),true,(449313/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2134/15625)⟩, ⟨areaIndex (3,5,6),true,(386601/1000000)⟩, ⟨areaIndex (6,8,9),true,(237821/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(246317/1000000)⟩, ⟨areaIndex (0,5,6),true,(185749/1000000)⟩, ⟨areaIndex (4,7,8),true,(25159/200000)⟩,
   ⟨areaIndex (3,4,8),true,(93451/1000000)⟩, ⟨areaIndex (1,6,9),true,(152911/1000000)⟩, ⟨areaIndex (1,2,6),true,(95947/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[135, 235, 35, 243, 287, 286, 3],⟨areaIndex (0,1,8),true,(25933/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[136, 236, 36, 244, 268, 3],⟨areaIndex (1,5,8),true,(40737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[136, 237, 10, 241, 30, 2],⟨areaIndex (0,5,8),true,(36463/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[137, 238, 11, 242, 24, 4],⟨areaIndex (5,6,8),true,(48181/500000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 239],⟨areaIndex (2,3,5),true,(732343/1000000)⟩⟩, .regular ⟨.polynomial 0,[286, 12, 255],⟨areaIndex (0,2,5),true,(371749/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[283, 3, 245],⟨areaIndex (0,4,5),true,(82963/250000)⟩⟩, .regular ⟨.polynomial 2,[7, 279, 241],⟨areaIndex (0,5,9),true,(566819/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 273, 261],⟨areaIndex (1,2,3),true,(308989/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 25, 136],⟨areaIndex (1,2,8),true,(6509/20000)⟩⟩,
   .regular ⟨.polynomial 54,[44, 8, 249],⟨areaIndex (1,4,5),true,(426547/1000000)⟩⟩, .regular ⟨.polynomial 55,[273, 270, 29],⟨areaIndex (1,4,7),true,(71411/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(71411/200000)⟩, ⟨areaIndex (1,4,5),true,(426547/1000000)⟩, ⟨areaIndex (1,2,8),true,(6509/20000)⟩,
   ⟨areaIndex (1,2,3),true,(308989/1000000)⟩, ⟨areaIndex (0,5,9),true,(566819/1000000)⟩, ⟨areaIndex (0,4,5),true,(82963/250000)⟩,
   ⟨areaIndex (0,2,5),true,(371749/1000000)⟩, ⟨areaIndex (2,3,5),true,(732343/1000000)⟩, ⟨areaIndex (5,6,8),true,(48181/500000)⟩,
   ⟨areaIndex (0,5,8),true,(36463/250000)⟩, ⟨areaIndex (1,5,8),true,(40737/200000)⟩, ⟨areaIndex (0,1,8),true,(25933/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 57,[251, 29, 8],⟨areaIndex (4,5,6),true,(293561/1000000)⟩⟩, .regular ⟨.polynomial 58,[252, 21, 248],⟨areaIndex (4,5,7),true,(62359/200000)⟩⟩,
   .regular ⟨.polynomial 7,[301, 3, 300, 282, 236],⟨areaIndex (0,1,4),true,(162999/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 31, 5, 281, 144],⟨areaIndex (1,2,6),true,(95997/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[283, 278, 282, 5, 239],⟨areaIndex (1,5,6),true,(33823/200000)⟩⟩, .regular ⟨.polynomial 10,[12, 268, 270, 269, 231],⟨areaIndex (2,5,7),true,(25051/125000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 257, 52, 4, 237],⟨areaIndex (4,7,8),true,(63221/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 252, 11, 258, 223],⟨areaIndex (0,5,8),true,(147407/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 255, 259, 21, 154],⟨areaIndex (5,6,8),true,(19297/200000)⟩⟩, .regular ⟨.polynomial 22,[55, 254, 278, 260, 170],⟨areaIndex (4,8,9),true,(108039/500000)⟩⟩,
   .regular ⟨.polynomial 24,[283, 254, 59, 0, 237],⟨areaIndex (4,7,9),true,(118127/1000000)⟩⟩, .regular ⟨.polynomial 62,[45, 57, 258, 291, 266, 11, 242],⟨areaIndex (3,7,8),true,(109807/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(109807/500000)⟩, ⟨areaIndex (4,7,9),true,(118127/1000000)⟩, ⟨areaIndex (4,8,9),true,(108039/500000)⟩,
   ⟨areaIndex (5,6,8),true,(19297/200000)⟩, ⟨areaIndex (0,5,8),true,(147407/1000000)⟩, ⟨areaIndex (4,7,8),true,(63221/500000)⟩,
   ⟨areaIndex (2,5,7),true,(25051/125000)⟩, ⟨areaIndex (1,5,6),true,(33823/200000)⟩, ⟨areaIndex (1,2,6),true,(95997/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(162999/1000000)⟩, ⟨areaIndex (4,5,7),true,(62359/200000)⟩, ⟨areaIndex (4,5,6),true,(293561/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[311, 263, 291, 301, 310, 33, 191],⟨areaIndex (1,4,8),true,(129863/1000000)⟩⟩, .regular ⟨.polynomial 31,[308, 264, 20, 302, 19, 34, 192],⟨areaIndex (2,4,8),true,(97513/500000)⟩⟩,
   .regular ⟨.polynomial 63,[50, 260, 277, 110, 279, 45, 235],⟨areaIndex (3,4,7),true,(171229/1000000)⟩⟩, .regular ⟨.polynomial 33,[51, 6, 273, 154, 22, 44, 239],⟨areaIndex (3,6,8),true,(9841/50000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 261, 21, 285, 314, 6, 247],⟨areaIndex (0,8,9),true,(455627/1000000)⟩⟩, .regular ⟨.polynomial 69,[297, 34, 291, 133, 295, 7, 244],⟨areaIndex (3,4,6),true,(106187/500000)⟩⟩,
   .regular ⟨.polynomial 37,[307, 10, 269],⟨areaIndex (0,4,5),true,(333407/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 14, 281],⟨areaIndex (1,2,5),true,(11191/31250)⟩⟩,
   .regular ⟨.polynomial 66,[16, 48, 159],⟨areaIndex (1,2,8),true,(651/2000)⟩⟩, .regular ⟨.polynomial 41,[8, 31, 272],⟨areaIndex (1,4,5),true,(106637/250000)⟩⟩,
   .regular ⟨.polynomial 42,[287, 285, 7],⟨areaIndex (2,3,4),true,(357229/1000000)⟩⟩, .regular ⟨.polynomial 67,[286, 282, 12],⟨areaIndex (2,4,9),true,(304127/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(304127/1000000)⟩, ⟨areaIndex (2,3,4),true,(357229/1000000)⟩, ⟨areaIndex (1,4,5),true,(106637/250000)⟩,
   ⟨areaIndex (1,2,8),true,(651/2000)⟩, ⟨areaIndex (1,2,5),true,(11191/31250)⟩, ⟨areaIndex (0,4,5),true,(333407/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(106187/500000)⟩, ⟨areaIndex (0,8,9),true,(455627/1000000)⟩, ⟨areaIndex (3,6,8),true,(9841/50000)⟩,
   ⟨areaIndex (3,4,7),true,(171229/1000000)⟩, ⟨areaIndex (2,4,8),true,(97513/500000)⟩, ⟨areaIndex (1,4,8),true,(129863/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[279, 12, 271],⟨areaIndex (3,5,7),true,(202807/500000)⟩⟩, .regular ⟨.polynomial 68,[276, 54, 16],⟨areaIndex (4,5,6),true,(73421/250000)⟩⟩,
   .regular ⟨.polynomial 46,[277, 19, 273],⟨areaIndex (4,5,7),true,(156221/500000)⟩⟩, .regular ⟨.polynomial 47,[278, 17, 272],⟨areaIndex (4,5,9),true,(201039/500000)⟩⟩,
   .support 49 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 182] ⟨areaIndex (4,6,7),true,(171759/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[271, 295, 319, 322, 318, 15, 50],⟨areaIndex (4,6,8),true,(52131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[270, 281, 22, 319, 327, 304, 25],⟨areaIndex (1,6,8),true,(53401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[271, 282, 23, 320, 236, 294, 25],⟨areaIndex (2,7,8),true,(66247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[270, 276, 316, 50, 332, 11, 313],⟨areaIndex (1,2,7),true,(123017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[270, 295, 28, 29, 306, 9, 5],⟨areaIndex (4,6,9),true,(363593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[269, 16, 308, 312, 313, 12],⟨areaIndex (1,5,6),true,(42279/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[176, 19, 4, 313, 38, 14],⟨areaIndex (1,2,6),true,(48003/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(48003/500000)⟩, ⟨areaIndex (1,5,6),true,(42279/250000)⟩, ⟨areaIndex (4,6,9),true,(363593/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(123017/1000000)⟩, ⟨areaIndex (2,7,8),true,(66247/500000)⟩, ⟨areaIndex (1,6,8),true,(53401/500000)⟩,
   ⟨areaIndex (4,6,8),true,(52131/500000)⟩, ⟨areaIndex (4,6,7),true,(171759/1000000)⟩, ⟨areaIndex (4,5,9),true,(201039/500000)⟩,
   ⟨areaIndex (4,5,7),true,(156221/500000)⟩, ⟨areaIndex (4,5,6),true,(73421/250000)⟩, ⟨areaIndex (3,5,7),true,(202807/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[177, 20, 5, 314, 137, 305],⟨areaIndex (1,6,9),true,(152913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[268, 288, 47, 24, 37, 10],⟨areaIndex (4,7,8),true,(126587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[268, 4, 1, 312, 336, 19, 42],⟨areaIndex (0,5,6),true,(18769/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[269, 28, 88, 39, 50, 328, 22],⟨areaIndex (0,7,8),true,(249761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[197, 53, 311, 5, 309, 285, 284],⟨areaIndex (6,8,9),true,(11947/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[268, 0, 4, 10, 320, 296, 137],⟨areaIndex (3,5,6),true,(193857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[268, 27, 305, 307, 22, 321, 20],⟨areaIndex (1,5,7),true,(89887/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[269, 28, 306, 308, 305, 1, 17],⟨areaIndex (5,6,7),true,(88673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[267, 33, 303, 307, 50, 25, 48],⟨areaIndex (0,5,7),true,(386137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[192, 292, 33, 300, 324, 2],⟨areaIndex (1,5,8),true,(40741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[192, 293, 8, 297, 20, 2],⟨areaIndex (5,6,8),true,(48287/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[263, 292, 37, 298, 28, 51],⟨areaIndex (0,5,8),true,(73831/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(73831/500000)⟩, ⟨areaIndex (5,6,8),true,(48287/500000)⟩, ⟨areaIndex (1,5,8),true,(40741/200000)⟩,
   ⟨areaIndex (0,5,7),true,(386137/1000000)⟩, ⟨areaIndex (5,6,7),true,(88673/500000)⟩, ⟨areaIndex (1,5,7),true,(89887/200000)⟩,
   ⟨areaIndex (3,5,6),true,(193857/500000)⟩, ⟨areaIndex (6,8,9),true,(11947/50000)⟩, ⟨areaIndex (0,7,8),true,(249761/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(18769/100000)⟩, ⟨areaIndex (4,7,8),true,(126587/1000000)⟩, ⟨areaIndex (1,6,9),true,(152913/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[16, 295],⟨areaIndex (2,3,5),true,(91543/125000)⟩⟩, .regular ⟨.polynomial 0,[342, 10, 311],⟨areaIndex (0,2,5),true,(37369/100000)⟩⟩,
   .regular ⟨.polynomial 1,[339, 2, 301],⟨areaIndex (0,4,5),true,(166831/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 335, 297],⟨areaIndex (0,5,9),true,(572137/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 329, 317],⟨areaIndex (1,2,3),true,(309017/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 22, 192],⟨areaIndex (1,2,8),true,(325513/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[41, 8, 305],⟨areaIndex (1,4,5),true,(53321/125000)⟩⟩, .regular ⟨.polynomial 55,[329, 326, 26],⟨areaIndex (1,4,7),true,(357759/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[307, 26, 9],⟨areaIndex (4,5,6),true,(73459/250000)⟩⟩, .regular ⟨.polynomial 58,[308, 19, 304],⟨areaIndex (4,5,7),true,(312587/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 27, 4, 336, 199],⟨areaIndex (1,2,6),true,(24003/250000)⟩⟩, .regular ⟨.polynomial 8,[338, 333, 337, 4, 294],⟨areaIndex (1,5,6),true,(84559/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(84559/500000)⟩, ⟨areaIndex (1,2,6),true,(24003/250000)⟩, ⟨areaIndex (4,5,7),true,(312587/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(73459/250000)⟩, ⟨areaIndex (1,4,7),true,(357759/1000000)⟩, ⟨areaIndex (1,4,5),true,(53321/125000)⟩,
   ⟨areaIndex (1,2,8),true,(325513/1000000)⟩, ⟨areaIndex (1,2,3),true,(309017/1000000)⟩, ⟨areaIndex (0,5,9),true,(572137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(166831/500000)⟩, ⟨areaIndex (0,2,5),true,(37369/100000)⟩, ⟨areaIndex (2,3,5),true,(91543/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[11, 323, 325, 324, 286],⟨areaIndex (2,5,7),true,(200409/1000000)⟩⟩, .regular ⟨.polynomial 60,[5, 312, 48, 3, 292],⟨areaIndex (4,7,8),true,(31683/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 307, 10, 313, 278],⟨areaIndex (0,5,8),true,(4643/31250)⟩⟩, .regular ⟨.polynomial 61,[6, 310, 314, 19, 209],⟨areaIndex (5,6,8),true,(19321/200000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 309, 333, 315, 225],⟨areaIndex (4,8,9),true,(216079/1000000)⟩⟩, .regular ⟨.polynomial 62,[40, 52, 312, 345, 320, 9, 296],⟨areaIndex (3,7,8),true,(220189/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[361, 317, 17, 355, 16, 87, 245],⟨areaIndex (2,4,8),true,(195237/1000000)⟩⟩, .regular ⟨.polynomial 63,[44, 313, 330, 163, 332, 39, 288],⟨areaIndex (3,4,7),true,(85649/500000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 4, 326, 207, 19, 38, 292],⟨areaIndex (3,6,8),true,(2463/12500)⟩⟩, .regular ⟨.polynomial 37,[358, 6, 320],⟨areaIndex (0,4,5),true,(20911/62500)⟩⟩,
   .regular ⟨.polynomial 39,[11, 10, 332],⟨areaIndex (1,2,5),true,(35813/100000)⟩⟩, .regular ⟨.polynomial 66,[12, 40, 210],⟨areaIndex (1,2,8),true,(325519/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(325519/1000000)⟩, ⟨areaIndex (1,2,5),true,(35813/100000)⟩, ⟨areaIndex (0,4,5),true,(20911/62500)⟩,
   ⟨areaIndex (3,6,8),true,(2463/12500)⟩, ⟨areaIndex (3,4,7),true,(85649/500000)⟩, ⟨areaIndex (2,4,8),true,(195237/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(220189/1000000)⟩, ⟨areaIndex (4,8,9),true,(216079/1000000)⟩, ⟨areaIndex (5,6,8),true,(19321/200000)⟩,
   ⟨areaIndex (0,5,8),true,(4643/31250)⟩, ⟨areaIndex (4,7,8),true,(31683/250000)⟩, ⟨areaIndex (2,5,7),true,(200409/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[337, 335, 4],⟨areaIndex (2,3,4),true,(178649/500000)⟩⟩, .regular ⟨.polynomial 44,[328, 7, 320],⟨areaIndex (3,5,7),true,(406189/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[325, 44, 10],⟨areaIndex (4,5,6),true,(293867/1000000)⟩⟩, .regular ⟨.polynomial 46,[326, 13, 322],⟨areaIndex (4,5,7),true,(78183/250000)⟩⟩,
   .regular ⟨.polynomial 47,[327, 11, 321],⟨areaIndex (4,5,9),true,(402079/1000000)⟩⟩, .support 49 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 231] ⟨areaIndex (4,6,7),true,(85959/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[320, 344, 368, 371, 367, 11, 99],⟨areaIndex (4,6,8),true,(20857/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[319, 330, 16, 368, 376, 353, 19],⟨areaIndex (1,6,8),true,(106803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[320, 331, 17, 369, 285, 343, 19],⟨areaIndex (2,7,8),true,(26499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[319, 325, 365, 41, 381, 9, 362],⟨areaIndex (1,2,7),true,(123019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[319, 344, 22, 23, 355, 58, 5],⟨areaIndex (4,6,9),true,(72719/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[224, 14, 3, 361, 30, 11],⟨areaIndex (1,2,6),true,(96013/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(96013/1000000)⟩, ⟨areaIndex (4,6,9),true,(72719/200000)⟩, ⟨areaIndex (1,2,7),true,(123019/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(26499/200000)⟩, ⟨areaIndex (1,6,8),true,(106803/1000000)⟩, ⟨areaIndex (4,6,8),true,(20857/200000)⟩,
   ⟨areaIndex (4,6,7),true,(85959/500000)⟩, ⟨areaIndex (4,5,9),true,(402079/1000000)⟩, ⟨areaIndex (4,5,7),true,(78183/250000)⟩,
   ⟨areaIndex (4,5,6),true,(293867/1000000)⟩, ⟨areaIndex (3,5,7),true,(406189/1000000)⟩, ⟨areaIndex (2,3,4),true,(178649/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[315, 335, 38, 71, 28, 8],⟨areaIndex (4,7,8),true,(31691/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[315, 2, 48, 359, 383, 15, 33],⟨areaIndex (0,5,6),true,(188479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[243, 42, 357, 26, 355, 331, 330],⟨areaIndex (6,8,9),true,(119599/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[314, 0, 50, 7, 366, 342, 183],⟨areaIndex (3,5,6),true,(38797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[314, 20, 351, 353, 17, 367, 33],⟨areaIndex (1,5,7),true,(449451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[315, 21, 352, 354, 351, 1, 14],⟨areaIndex (5,6,7),true,(177421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[313, 79, 349, 353, 40, 20, 38],⟨areaIndex (0,5,7),true,(77653/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[238, 338, 25, 346, 370, 2],⟨areaIndex (1,5,8),true,(203707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[238, 339, 7, 343, 17, 2],⟨areaIndex (5,6,8),true,(96627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[309, 338, 28, 344, 23, 41],⟨areaIndex (0,5,8),true,(74363/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 341],⟨areaIndex (2,3,5),true,(146469/200000)⟩⟩, .regular ⟨.polynomial 0,[388, 9, 357],⟨areaIndex (0,2,5),true,(374479/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(374479/1000000)⟩, ⟨areaIndex (2,3,5),true,(146469/200000)⟩, ⟨areaIndex (0,5,8),true,(74363/500000)⟩,
   ⟨areaIndex (5,6,8),true,(96627/1000000)⟩, ⟨areaIndex (1,5,8),true,(203707/1000000)⟩, ⟨areaIndex (0,5,7),true,(77653/200000)⟩,
   ⟨areaIndex (5,6,7),true,(177421/1000000)⟩, ⟨areaIndex (1,5,7),true,(449451/1000000)⟩, ⟨areaIndex (3,5,6),true,(38797/100000)⟩,
   ⟨areaIndex (6,8,9),true,(119599/500000)⟩, ⟨areaIndex (0,5,6),true,(188479/1000000)⟩, ⟨areaIndex (4,7,8),true,(31691/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[385, 2, 347],⟨areaIndex (0,4,5),true,(167363/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 381, 343],⟨areaIndex (0,5,9),true,(114853/200000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 375, 363],⟨areaIndex (1,2,3),true,(309019/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 19, 238],⟨areaIndex (1,2,8),true,(325521/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[87, 8, 351],⟨areaIndex (1,4,5),true,(42657/100000)⟩⟩, .regular ⟨.polynomial 55,[375, 372, 23],⟨areaIndex (1,4,7),true,(178959/500000)⟩⟩,
   .regular ⟨.polynomial 57,[353, 23, 9],⟨areaIndex (4,5,6),true,(36739/125000)⟩⟩, .regular ⟨.polynomial 58,[354, 18, 350],⟨areaIndex (4,5,7),true,(78191/250000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 24, 4, 382, 245],⟨areaIndex (1,2,6),true,(48007/500000)⟩⟩, .regular ⟨.polynomial 8,[384, 379, 383, 4, 340],⟨areaIndex (1,5,6),true,(169119/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 357, 93, 2, 337],⟨areaIndex (4,7,8),true,(126797/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 352, 9, 358, 323],⟨areaIndex (0,5,8),true,(1491/10000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1491/10000)⟩, ⟨areaIndex (4,7,8),true,(126797/1000000)⟩, ⟨areaIndex (1,5,6),true,(169119/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(48007/500000)⟩, ⟨areaIndex (4,5,7),true,(78191/250000)⟩, ⟨areaIndex (4,5,6),true,(36739/125000)⟩,
   ⟨areaIndex (1,4,7),true,(178959/500000)⟩, ⟨areaIndex (1,4,5),true,(42657/100000)⟩, ⟨areaIndex (1,2,8),true,(325521/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(309019/1000000)⟩, ⟨areaIndex (0,5,9),true,(114853/200000)⟩, ⟨areaIndex (0,4,5),true,(167363/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 61,[5, 355, 359, 18, 254],⟨areaIndex (5,6,8),true,(24159/250000)⟩⟩, .regular ⟨.polynomial 62,[35, 96, 356, 389, 364, 7, 340],⟨areaIndex (3,7,8),true,(220343/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[405, 361, 15, 399, 14, 131, 289],⟨areaIndex (2,4,8),true,(195323/1000000)⟩⟩, .regular ⟨.polynomial 63,[38, 357, 374, 207, 376, 34, 332],⟨areaIndex (3,4,7),true,(42827/250000)⟩⟩,
   .regular ⟨.polynomial 37,[401, 4, 363],⟨areaIndex (0,4,5),true,(3351/10000)⟩⟩, .regular ⟨.polynomial 39,[8, 7, 375],⟨areaIndex (1,2,5),true,(358133/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[379, 377, 2],⟨areaIndex (2,3,4),true,(89327/250000)⟩⟩, .regular ⟨.polynomial 68,[366, 36, 6],⟨areaIndex (4,5,6),true,(293921/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[367, 9, 363],⟨areaIndex (4,5,7),true,(312797/1000000)⟩⟩, .support 49 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 271] ⟨areaIndex (4,6,7),true,(85977/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[360, 384, 408, 411, 407, 7, 139],⟨areaIndex (4,6,8),true,(20859/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[350, 370, 27, 106, 17, 2],⟨areaIndex (4,7,8),true,(31701/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(31701/250000)⟩, ⟨areaIndex (4,6,8),true,(20859/200000)⟩, ⟨areaIndex (4,6,7),true,(85977/500000)⟩,
   ⟨areaIndex (4,5,7),true,(312797/1000000)⟩, ⟨areaIndex (4,5,6),true,(293921/1000000)⟩, ⟨areaIndex (2,3,4),true,(89327/250000)⟩,
   ⟨areaIndex (1,2,5),true,(358133/1000000)⟩, ⟨areaIndex (0,4,5),true,(3351/10000)⟩, ⟨areaIndex (3,4,7),true,(42827/250000)⟩,
   ⟨areaIndex (2,4,8),true,(195323/1000000)⟩, ⟨areaIndex (3,7,8),true,(220343/1000000)⟩, ⟨areaIndex (5,6,8),true,(24159/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[350, 37, 83, 394, 418, 7, 22],⟨areaIndex (0,5,6),true,(37761/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[278, 31, 392, 15, 390, 366, 365],⟨areaIndex (6,8,9),true,(11963/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[349, 0, 85, 42, 401, 377, 218],⟨areaIndex (3,5,6),true,(6063/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[349, 11, 386, 388, 9, 402, 22],⟨areaIndex (1,5,7),true,(449453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[350, 12, 387, 389, 386, 1, 8],⟨areaIndex (5,6,7),true,(177441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[348, 114, 384, 388, 29, 12, 27],⟨areaIndex (0,5,7),true,(12161/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[273, 373, 16, 381, 405, 2],⟨areaIndex (1,5,8),true,(50927/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[273, 374, 7, 378, 11, 2],⟨areaIndex (5,6,8),true,(48321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[344, 373, 63, 379, 15, 30],⟨areaIndex (0,5,8),true,(149161/1000000)⟩⟩, .regular ⟨.polynomial 0,[422, 8, 391],⟨areaIndex (0,2,5),true,(74961/200000)⟩⟩,
   .regular ⟨.polynomial 1,[419, 1, 381],⟨areaIndex (0,4,5),true,(335161/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 415, 377],⟨areaIndex (0,5,9),true,(35947/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(35947/62500)⟩, ⟨areaIndex (0,4,5),true,(335161/1000000)⟩, ⟨areaIndex (0,2,5),true,(74961/200000)⟩,
   ⟨areaIndex (0,5,8),true,(149161/1000000)⟩, ⟨areaIndex (5,6,8),true,(48321/500000)⟩, ⟨areaIndex (1,5,8),true,(50927/250000)⟩,
   ⟨areaIndex (0,5,7),true,(12161/31250)⟩, ⟨areaIndex (5,6,7),true,(177441/1000000)⟩, ⟨areaIndex (1,5,7),true,(449453/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(6063/15625)⟩, ⟨areaIndex (6,8,9),true,(11963/50000)⟩, ⟨areaIndex (0,5,6),true,(37761/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 55,[406, 403, 14],⟨areaIndex (1,4,7),true,(178977/500000)⟩⟩, .regular ⟨.polynomial 57,[384, 14, 5],⟨areaIndex (4,5,6),true,(293937/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[385, 14, 381],⟨areaIndex (4,5,7),true,(78201/250000)⟩⟩, .regular ⟨.polynomial 60,[2, 386, 122, 0, 366],⟨areaIndex (4,7,8),true,(126811/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 381, 4, 387, 352],⟨areaIndex (0,5,8),true,(149317/1000000)⟩⟩, .regular ⟨.polynomial 61,[3, 384, 388, 12, 283],⟨areaIndex (5,6,8),true,(19329/200000)⟩⟩,
   .regular ⟨.polynomial 31,[433, 389, 43, 427, 8, 159, 317],⟨areaIndex (2,4,8),true,(195359/1000000)⟩⟩, .regular ⟨.polynomial 63,[24, 385, 402, 235, 404, 62, 360],⟨areaIndex (3,4,7),true,(171309/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[429, 3, 391],⟨areaIndex (0,4,5),true,(335317/1000000)⟩⟩, .regular ⟨.polynomial 68,[392, 22, 3],⟨areaIndex (4,5,6),true,(14697/50000)⟩⟩,
   .regular ⟨.polynomial 46,[393, 6, 389],⟨areaIndex (4,5,7),true,(312811/1000000)⟩⟩, .support 49 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 297] ⟨areaIndex (4,6,7),true,(171961/1000000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(171961/1000000)⟩, ⟨areaIndex (4,5,7),true,(312811/1000000)⟩, ⟨areaIndex (4,5,6),true,(14697/50000)⟩,
   ⟨areaIndex (0,4,5),true,(335317/1000000)⟩, ⟨areaIndex (3,4,7),true,(171309/1000000)⟩, ⟨areaIndex (2,4,8),true,(195359/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(19329/200000)⟩, ⟨areaIndex (0,5,8),true,(149317/1000000)⟩, ⟨areaIndex (4,7,8),true,(126811/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(78201/250000)⟩, ⟨areaIndex (4,5,6),true,(293937/1000000)⟩, ⟨areaIndex (1,4,7),true,(178977/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[386, 410, 434, 437, 433, 5, 165],⟨areaIndex (4,6,8),true,(104299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[376, 396, 18, 132, 12, 2],⟨areaIndex (4,7,8),true,(126813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[376, 63, 109, 420, 444, 5, 14],⟨areaIndex (0,5,6),true,(9447/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[304, 22, 418, 41, 416, 392, 391],⟨areaIndex (6,8,9),true,(59819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[375, 0, 111, 68, 427, 403, 244],⟨areaIndex (3,5,6),true,(24253/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[375, 9, 412, 414, 411, 0, 7],⟨areaIndex (5,6,7),true,(177447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[373, 139, 409, 413, 20, 9, 18],⟨areaIndex (0,5,7),true,(4869/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[297, 398, 5, 402, 9, 1],⟨areaIndex (5,6,8),true,(96647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[368, 397, 87, 403, 11, 20],⟨areaIndex (0,5,8),true,(74671/500000)⟩⟩, .regular ⟨.polynomial 0,[446, 6, 415],⟨areaIndex (0,2,5),true,(18747/50000)⟩⟩,
   .regular ⟨.polynomial 1,[443, 1, 405],⟨areaIndex (0,4,5),true,(167671/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 439, 401],⟨areaIndex (0,5,9),true,(3597/6250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(3597/6250)⟩, ⟨areaIndex (0,4,5),true,(167671/500000)⟩, ⟨areaIndex (0,2,5),true,(18747/50000)⟩,
   ⟨areaIndex (0,5,8),true,(74671/500000)⟩, ⟨areaIndex (5,6,8),true,(96647/1000000)⟩, ⟨areaIndex (0,5,7),true,(4869/12500)⟩,
   ⟨areaIndex (5,6,7),true,(177447/1000000)⟩, ⟨areaIndex (3,5,6),true,(24253/62500)⟩, ⟨areaIndex (6,8,9),true,(59819/250000)⟩,
   ⟨areaIndex (0,5,6),true,(9447/50000)⟩, ⟨areaIndex (4,7,8),true,(126813/1000000)⟩, ⟨areaIndex (4,6,8),true,(104299/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 55,[430, 427, 12],⟨areaIndex (1,4,7),true,(357961/1000000)⟩⟩, .regular ⟨.polynomial 57,[408, 12, 5],⟨areaIndex (4,5,6),true,(146973/500000)⟩⟩,
   .regular ⟨.polynomial 58,[409, 12, 405],⟨areaIndex (4,5,7),true,(312813/1000000)⟩⟩, .regular ⟨.polynomial 60,[2, 410, 146, 0, 390],⟨areaIndex (4,7,8),true,(63407/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 405, 4, 411, 376],⟨areaIndex (0,5,8),true,(149407/1000000)⟩⟩, .regular ⟨.polynomial 61,[3, 408, 412, 11, 307],⟨areaIndex (5,6,8),true,(12081/125000)⟩⟩,
   .regular ⟨.polynomial 37,[451, 1, 413],⟨areaIndex (0,4,5),true,(335407/1000000)⟩⟩, .regular ⟨.polynomial 68,[414, 18, 1],⟨areaIndex (4,5,6),true,(293947/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[415, 4, 411],⟨areaIndex (4,5,7),true,(156407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[396, 416, 38, 152, 8, 0],⟨areaIndex (4,7,8),true,(25363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[396, 83, 129, 440, 464, 3, 10],⟨areaIndex (0,5,6),true,(188997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[324, 17, 438, 61, 436, 412, 411],⟨areaIndex (6,8,9),true,(239281/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(239281/1000000)⟩, ⟨areaIndex (0,5,6),true,(188997/1000000)⟩, ⟨areaIndex (4,7,8),true,(25363/200000)⟩,
   ⟨areaIndex (4,5,7),true,(156407/500000)⟩, ⟨areaIndex (4,5,6),true,(293947/1000000)⟩, ⟨areaIndex (0,4,5),true,(335407/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(12081/125000)⟩, ⟨areaIndex (0,5,8),true,(149407/1000000)⟩, ⟨areaIndex (4,7,8),true,(63407/500000)⟩,
   ⟨areaIndex (4,5,7),true,(312813/1000000)⟩, ⟨areaIndex (4,5,6),true,(146973/500000)⟩, ⟨areaIndex (1,4,7),true,(357961/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[395, 0, 131, 88, 447, 423, 264],⟨areaIndex (3,5,6),true,(388053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[395, 29, 432, 434, 431, 0, 5],⟨areaIndex (5,6,7),true,(177449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[393, 159, 429, 433, 16, 7, 14],⟨areaIndex (0,5,7),true,(48709/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[317, 418, 5, 422, 7, 1],⟨areaIndex (5,6,8),true,(96649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[388, 417, 107, 423, 9, 16],⟨areaIndex (0,5,8),true,(149417/1000000)⟩⟩, .regular ⟨.polynomial 0,[466, 6, 435],⟨areaIndex (0,2,5),true,(374997/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[463, 1, 425],⟨areaIndex (0,4,5),true,(335417/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 459, 421],⟨areaIndex (0,5,9),true,(71959/125000)⟩⟩,
   .regular ⟨.polynomial 58,[427, 10, 423],⟨areaIndex (4,5,7),true,(62563/200000)⟩⟩, .regular ⟨.polynomial 15,[2, 422, 1, 428, 393],⟨areaIndex (0,5,8),true,(37361/250000)⟩⟩,
   .regular ⟨.polynomial 31,[473, 429, 83, 467, 4, 199, 357],⟨areaIndex (2,4,8),true,(9769/50000)⟩⟩, .regular ⟨.polynomial 37,[468, 1, 430],⟨areaIndex (0,4,5),true,(83861/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(83861/250000)⟩, ⟨areaIndex (2,4,8),true,(9769/50000)⟩, ⟨areaIndex (0,5,8),true,(37361/250000)⟩,
   ⟨areaIndex (4,5,7),true,(62563/200000)⟩, ⟨areaIndex (0,5,9),true,(71959/125000)⟩, ⟨areaIndex (0,4,5),true,(335417/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(374997/1000000)⟩, ⟨areaIndex (0,5,8),true,(149417/1000000)⟩, ⟨areaIndex (5,6,8),true,(96649/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(48709/125000)⟩, ⟨areaIndex (5,6,7),true,(177449/1000000)⟩, ⟨areaIndex (3,5,6),true,(388053/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[422, 446, 470, 473, 469, 1, 201],⟨areaIndex (4,6,8),true,(104301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[404, 170, 440, 444, 7, 1, 5],⟨areaIndex (0,5,7),true,(48717/125000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 466, 428],⟨areaIndex (0,5,9),true,(71967/125000)⟩⟩, .regular ⟨.polynomial 57,[434, 2, 11],⟨areaIndex (4,5,6),true,(5879/20000)⟩⟩,
   .regular ⟨.polynomial 61,[0, 431, 435, 14, 330],⟨areaIndex (5,6,8),true,(1933/20000)⟩⟩, .regular ⟨.polynomial 68,[436, 4, 0],⟨areaIndex (4,5,6),true,(293951/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(293951/1000000)⟩, ⟨areaIndex (5,6,8),true,(1933/20000)⟩, ⟨areaIndex (4,5,6),true,(5879/20000)⟩,
   ⟨areaIndex (0,5,9),true,(71967/125000)⟩, ⟨areaIndex (0,5,7),true,(48717/125000)⟩, ⟨areaIndex (4,6,8),true,(104301/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(71967/125000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(50927/250000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(304127/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(293951/1000000)⟩, ⟨areaIndex (4,5,7),true,(62563/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(402079/1000000)⟩, ⟨areaIndex (4,6,9),true,(72719/200000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmmStage0
