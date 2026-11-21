module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmpStage0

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,8) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (0,6,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,8) false, Bracket.fact (1,4,6) false, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(226790260801/400000000000)⟩, ⟨areaIndex (4,5,7),false,(985405551277/2000000000000)⟩, ⟨areaIndex (2,8,9),false,(129329911837/250000000000)⟩,
   ⟨areaIndex (2,5,9),false,(1696072567/2500000000)⟩, ⟨areaIndex (2,4,5),false,(77571245899/125000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(546222611/1000000000)⟩, ⟨areaIndex (1,8,9),false,(369152556593/500000000000)⟩, ⟨areaIndex (1,5,8),false,(35459009441/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(213395931269/250000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,9),false,(140744111151/200000000000)⟩,
   ⟨areaIndex (1,3,8),false,(342241506737/500000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(172207125701/250000000000)⟩,
   ⟨areaIndex (1,2,8),false,(322666419807/500000000000)⟩, ⟨areaIndex (1,2,5),false,(767853/1000000)⟩, ⟨areaIndex (0,8,9),false,(720329/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(879891/1000000)⟩, ⟨areaIndex (0,4,9),false,(879891/1000000)⟩, ⟨areaIndex (0,4,5),false,(1025677500117/2000000000000)⟩,
   ⟨areaIndex (0,3,8),false,(4805814091/7812500000)⟩, ⟨areaIndex (0,3,5),false,(879891/1000000)⟩, ⟨areaIndex (0,3,4),false,(1296431799/1953125000)⟩,
   ⟨areaIndex (0,2,5),false,(192156755817/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(3864464157/31250000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,6,8),true,(25384770659/200000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(194697613161/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(444731/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(605273319949/2000000000000)⟩,
   ⟨areaIndex (1,8,9),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(1987894181/5000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(3130720813/7812500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(5828224091/12500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(103256729137/125000000000)⟩, ⟨areaIndex (1,3,4),true,(911621203/2000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93699/250000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(62568086379/125000000000)⟩, ⟨areaIndex (0,2,3),true,(5992139497/15625000000)⟩, ⟨areaIndex (0,1,8),true,(24224136281/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(36604068731/250000000000)⟩, ⟨areaIndex (0,1,3),true,(133962263/781250000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (985405551277/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (129329911837/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (879891/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (4805814091/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1296431799/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (192156755817/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (3,6,8) false true
      [((1),[6, 11]), ((-1),[3, 6]), ((-1),[11]), ((-1),[7, 10]), ((1),[7]), ((1),[3, 10])] (25384770659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (5828224091/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (93699/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (62568086379/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (5992139497/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (24224136281/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (36604068731/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (133962263/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,5,6) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,5,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,4,6,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,6,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,0,1,6,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,0,1,3,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨9,0,5,6,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 3 1 2 4 6

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 3 1 4 5 6

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 3 1 6 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 3 2 4 5 6

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 6 1 3 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 4 0 2 3 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 4 0 3 5 6

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 4 0 6 8 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 6 0 4 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 0 3 5 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 6

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 1 3 6 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 7 0 4 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 0 1 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 5 7 0 6 8 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 8 2 4 5 6

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 8 9 0 1 3 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 8 9 0 1 3 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 8 9 0 1 4 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 8 9 2 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,4,6)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,5,6,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,6,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,2,4,6)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,5,6)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,3,6,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,5,6,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,6,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,3,4,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,4,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,7,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (3,5,6,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (3,5,7,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,5,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (4,5,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def terms70 : SignedPoly := [((1),[(1,8,9),(0,8,9)]), ((897/1000),[(1,8,9)]), ((897/1000),[(0,1,9)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 9) (b := 8) (c := 0) (d := 1) (sg := true) (ps := [6, 7]) (i := 2) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms71 : SignedPoly := [((1),[(0,8,9),(1,8,9)]), ((897/1000),[(0,8,9)]), ((897/1000),[(0,1,8)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 8) (b := 9) (c := 1) (d := 0) (sg := false) (ps := [6, 7]) (i := 2) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms72 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms73 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,6,8)]), ((-1),[(5,6,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms74 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation75 : Relation := .fan (0,2,3) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,2,8) 6

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,3,8) 6

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,5,7) 6

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (0,7,8) 6

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (0,8,9) 6

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (1,2,3) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,2,4) 6

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (1,2,8) 6

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (1,4,5) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,4,9) 6

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (1,5,7) 6

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (1,7,8) 6

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,3,4) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (2,8,9) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨6,0,3,8,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨9,0,1,6,8⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 0 6 1 2 3 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 0 6 1 3 7 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 2 5 0 3 6 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 2 7 0 1 8 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 4 6 0 1 8 9

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 5 9 2 3 4 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,3,6,8)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (0,4,6,9)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (1,3,6,9)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨8,0,3,6,9⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   clause70_holds S hs,
   clause71_holds S hs,
   clause72_holds S hs,
   clause73_holds S hs,
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[76, 74, 39],⟨areaIndex (0,3,4),true,(380697/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 74, 34],⟨areaIndex (0,5,8),false,(326839/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 69, 30],⟨areaIndex (0,5,7),false,(693891/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 39, 33],⟨areaIndex (3,5,6),true,(312923/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 35, 31],⟨areaIndex (4,5,9),true,(154831/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 38, 32],⟨areaIndex (4,8,9),false,(23811/62500)⟩⟩,
   .regular ⟨.polynomial 5,[82, 72, 81, 75, 27],⟨areaIndex (0,6,9),true,(73551/500000)⟩⟩, .regular ⟨.polynomial 6,[93, 58, 87, 70, 22],⟨areaIndex (0,1,9),true,(113977/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[87, 53, 86, 55, 14],⟨areaIndex (0,2,7),true,(150517/1000000)⟩⟩, .regular ⟨.polynomial 8,[74, 54, 73, 56, 15],⟨areaIndex (1,2,7),true,(22263/200000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 54, 58, 56, 15],⟨areaIndex (2,4,6),true,(32061/200000)⟩⟩, .regular ⟨.polynomial 10,[60, 56, 58, 57, 17],⟨areaIndex (2,5,7),true,(4847/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4847/25000)⟩, ⟨areaIndex (2,4,6),true,(32061/200000)⟩, ⟨areaIndex (1,2,7),true,(22263/200000)⟩,
   ⟨areaIndex (0,2,7),true,(150517/1000000)⟩, ⟨areaIndex (0,1,9),true,(113977/1000000)⟩, ⟨areaIndex (0,6,9),true,(73551/500000)⟩,
   ⟨areaIndex (4,8,9),false,(23811/62500)⟩, ⟨areaIndex (4,5,9),true,(154831/500000)⟩, ⟨areaIndex (3,5,6),true,(312923/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(693891/1000000)⟩, ⟨areaIndex (0,5,8),false,(326839/1000000)⟩, ⟨areaIndex (0,3,4),true,(380697/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[97, 8, 88, 73, 34],⟨areaIndex (1,3,6),true,(148291/1000000)⟩⟩, .regular ⟨.polynomial 12,[86, 8, 85, 46, 33],⟨areaIndex (4,8,9),true,(182007/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 49, 58, 54, 18],⟨areaIndex (3,5,6),true,(6519/20000)⟩⟩, .regular ⟨.polynomial 14,[59, 49, 3, 50, 19],⟨areaIndex (5,6,7),true,(128977/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 11, 59, 51, 20],⟨areaIndex (5,6,9),true,(171841/1000000)⟩⟩, .regular ⟨.polynomial 16,[63, 46, 5, 50, 18],⟨areaIndex (2,5,8),true,(6027/50000)⟩⟩,
   .regular ⟨.polynomial 17,[98, 4, 91, 69, 35],⟨areaIndex (1,4,8),true,(114083/1000000)⟩⟩, .regular ⟨.polynomial 18,[99, 45, 85, 72, 26],⟨areaIndex (0,6,8),true,(12453/125000)⟩⟩,
   .regular ⟨.polynomial 19,[93, 49, 88, 53, 18],⟨areaIndex (4,7,8),true,(2117/20000)⟩⟩, .regular ⟨.polynomial 20,[94, 48, 87, 54, 15],⟨areaIndex (0,5,8),true,(96057/500000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 49, 88, 55, 20],⟨areaIndex (4,8,9),true,(44787/200000)⟩⟩, .regular ⟨.polynomial 21,[82, 52, 75, 60, 31],⟨areaIndex (3,7,8),true,(97731/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(97731/500000)⟩, ⟨areaIndex (4,8,9),true,(44787/200000)⟩, ⟨areaIndex (0,5,8),true,(96057/500000)⟩,
   ⟨areaIndex (4,7,8),true,(2117/20000)⟩, ⟨areaIndex (0,6,8),true,(12453/125000)⟩, ⟨areaIndex (1,4,8),true,(114083/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(6027/50000)⟩, ⟨areaIndex (5,6,9),true,(171841/1000000)⟩, ⟨areaIndex (5,6,7),true,(128977/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(6519/20000)⟩, ⟨areaIndex (4,8,9),true,(182007/1000000)⟩, ⟨areaIndex (1,3,6),true,(148291/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[83, 51, 75, 61, 32],⟨areaIndex (3,8,9),true,(152153/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 52, 76, 58, 19],⟨areaIndex (1,5,8),true,(197261/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 1, 92, 84, 33],⟨areaIndex (0,3,9),true,(61847/200000)⟩⟩, .regular ⟨.polynomial 25,[19, 52, 94, 78, 44],⟨areaIndex (1,7,9),true,(26079/250000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 55, 94, 11, 46],⟨areaIndex (6,8,9),true,(37771/250000)⟩⟩, .regular ⟨.polynomial 27,[84, 54, 1, 6, 36],⟨areaIndex (4,7,9),true,(119059/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[94, 106, 19, 115, 86, 109, 53],⟨areaIndex (1,2,6),true,(73827/500000)⟩⟩, .regular ⟨.polynomial 29,[88, 107, 66, 116, 87, 108, 54],⟨areaIndex (1,5,6),true,(112727/500000)⟩⟩,
   .regular ⟨.polynomial 30,[85, 5, 3, 117, 83, 108, 53],⟨areaIndex (1,6,9),true,(193787/1000000)⟩⟩, .regular ⟨.polynomial 31,[79, 109, 68, 112, 77, 32, 55],⟨areaIndex (2,4,6),true,(52211/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 116, 85, 110, 92, 14, 46],⟨areaIndex (0,6,9),true,(88123/500000)⟩⟩, .regular ⟨.polynomial 33,[114, 91, 83, 119, 111, 99, 49],⟨areaIndex (0,2,6),true,(80841/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(80841/500000)⟩, ⟨areaIndex (0,6,9),true,(88123/500000)⟩, ⟨areaIndex (2,4,6),true,(52211/250000)⟩,
   ⟨areaIndex (1,6,9),true,(193787/1000000)⟩, ⟨areaIndex (1,5,6),true,(112727/500000)⟩, ⟨areaIndex (1,2,6),true,(73827/500000)⟩,
   ⟨areaIndex (4,7,9),true,(119059/1000000)⟩, ⟨areaIndex (6,8,9),true,(37771/250000)⟩, ⟨areaIndex (1,7,9),true,(26079/250000)⟩,
   ⟨areaIndex (0,3,9),true,(61847/200000)⟩, ⟨areaIndex (1,5,8),true,(197261/1000000)⟩, ⟨areaIndex (3,8,9),true,(152153/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[113, 92, 21, 120, 112, 93, 50],⟨areaIndex (0,5,6),true,(43417/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 121, 103, 93, 2, 18, 46],⟨areaIndex (0,6,8),true,(31271/250000)⟩⟩,
   .regular ⟨.polynomial 36,[111, 5, 15, 120, 104, 94, 57],⟨areaIndex (1,6,8),true,(117503/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 120, 2, 99, 115, 93, 61],⟨areaIndex (1,6,7),true,(49709/500000)⟩⟩,
   .regular ⟨.polynomial 38,[102, 84, 96, 89, 27, 86, 56],⟨areaIndex (3,4,6),true,(225149/1000000)⟩⟩, .regular ⟨.polynomial 39,[28, 23, 2, 90, 100, 85, 57],⟨areaIndex (3,6,8),true,(5811/31250)⟩⟩,
   .regular ⟨.polynomial 40,[115, 83, 19, 33, 108, 87, 61],⟨areaIndex (2,7,8),true,(7593/62500)⟩⟩, .regular ⟨.polynomial 41,[128, 76, 104, 116, 126, 81, 65],⟨areaIndex (1,4,8),true,(57631/500000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 72, 110, 28, 9, 73, 41],⟨areaIndex (6,8,9),true,(169383/1000000)⟩⟩, .regular ⟨.polynomial 43,[80, 2, 89, 24, 11, 74, 49],⟨areaIndex (6,7,8),true,(5089/50000)⟩⟩,
   .regular ⟨.polynomial 44,[131, 1, 122, 97, 128, 21, 63],⟨areaIndex (1,3,6),true,(169209/1000000)⟩⟩, .regular ⟨.polynomial 45,[132, 72, 107, 113, 128, 22, 54],⟨areaIndex (0,3,7),true,(2947/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(2947/20000)⟩, ⟨areaIndex (1,3,6),true,(169209/1000000)⟩, ⟨areaIndex (6,7,8),true,(5089/50000)⟩,
   ⟨areaIndex (6,8,9),true,(169383/1000000)⟩, ⟨areaIndex (1,4,8),true,(57631/500000)⟩, ⟨areaIndex (2,7,8),true,(7593/62500)⟩,
   ⟨areaIndex (3,6,8),true,(5811/31250)⟩, ⟨areaIndex (3,4,6),true,(225149/1000000)⟩, ⟨areaIndex (1,6,7),true,(49709/500000)⟩,
   ⟨areaIndex (1,6,8),true,(117503/1000000)⟩, ⟨areaIndex (0,6,8),true,(31271/250000)⟩, ⟨areaIndex (0,5,6),true,(43417/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[132, 3, 104, 114, 130, 25, 55],⟨areaIndex (0,4,6),true,(149217/1000000)⟩⟩, .regular ⟨.polynomial 47,[99, 74, 94, 24, 96, 26, 51],⟨areaIndex (3,4,7),true,(149369/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[41, 2, 97],⟨areaIndex (0,2,3),true,(390867/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 2, 17],⟨areaIndex (0,2,4),true,(519743/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[74, 30, 89],⟨areaIndex (0,3,8),false,(594777/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 119, 28],⟨areaIndex (0,3,9),true,(403529/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[127, 32, 87],⟨areaIndex (0,4,5),true,(189057/500000)⟩⟩, .regular ⟨.polynomial 53,[18, 125, 39],⟨areaIndex (0,5,7),true,(219531/500000)⟩⟩,
   .regular ⟨.polynomial 54,[126, 18, 10],⟨areaIndex (0,7,8),true,(39983/125000)⟩⟩, .regular ⟨.polynomial 55,[47, 117, 104],⟨areaIndex (1,2,3),true,(59463/200000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 114, 24],⟨areaIndex (1,2,4),true,(224749/500000)⟩⟩, .regular ⟨.polynomial 57,[28, 27, 103],⟨areaIndex (1,2,5),true,(116527/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(116527/250000)⟩, ⟨areaIndex (1,2,4),true,(224749/500000)⟩, ⟨areaIndex (1,2,3),true,(59463/200000)⟩,
   ⟨areaIndex (0,7,8),true,(39983/125000)⟩, ⟨areaIndex (0,5,7),true,(219531/500000)⟩, ⟨areaIndex (0,4,5),true,(189057/500000)⟩,
   ⟨areaIndex (0,3,9),true,(403529/1000000)⟩, ⟨areaIndex (0,3,8),false,(594777/1000000)⟩, ⟨areaIndex (0,2,4),true,(519743/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(390867/1000000)⟩, ⟨areaIndex (3,4,7),true,(149369/1000000)⟩, ⟨areaIndex (0,4,6),true,(149217/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[13, 21, 18],⟨areaIndex (1,3,8),true,(59083/125000)⟩⟩, .regular ⟨.polynomial 59,[73, 112, 36],⟨areaIndex (1,3,9),true,(156911/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 36, 95],⟨areaIndex (1,4,5),true,(405523/1000000)⟩⟩, .regular ⟨.polynomial 61,[31, 23, 47],⟨areaIndex (1,5,7),true,(453849/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[24, 25, 18],⟨areaIndex (1,7,8),true,(318701/1000000)⟩⟩, .regular ⟨.polynomial 63,[112, 110, 15],⟨areaIndex (2,3,4),true,(335369/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[111, 107, 36],⟨areaIndex (2,4,9),true,(305059/1000000)⟩⟩, .regular ⟨.polynomial 65,[24, 108, 92],⟨areaIndex (2,8,9),true,(9609/31250)⟩⟩,
   .regular ⟨.polynomial 66,[105, 26, 98],⟨areaIndex (3,5,6),true,(23247/62500)⟩⟩, .regular ⟨.polynomial 67,[106, 45, 98],⟨areaIndex (3,5,7),true,(190731/500000)⟩⟩,
   .regular ⟨.polynomial 68,[107, 45, 97],⟨areaIndex (3,5,9),true,(245153/500000)⟩⟩, .regular ⟨.polynomial 69,[104, 48, 98],⟨areaIndex (4,5,9),true,(81987/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(81987/200000)⟩, ⟨areaIndex (3,5,9),true,(245153/500000)⟩, ⟨areaIndex (3,5,7),true,(190731/500000)⟩,
   ⟨areaIndex (3,5,6),true,(23247/62500)⟩, ⟨areaIndex (2,8,9),true,(9609/31250)⟩, ⟨areaIndex (2,4,9),true,(305059/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(335369/1000000)⟩, ⟨areaIndex (1,7,8),true,(318701/1000000)⟩, ⟨areaIndex (1,5,7),true,(453849/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(405523/1000000)⟩, ⟨areaIndex (1,3,9),true,(156911/500000)⟩, ⟨areaIndex (1,3,8),true,(59083/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 70 ⟨areaIndex (1,8,9), areaIndex (0,8,9), areaIndex (0,1,9), (897/1000)⟩ [123, 89] ⟨areaIndex (0,1,9),true,(8543/62500)⟩, .support 71 ⟨areaIndex (0,8,9), areaIndex (1,8,9), areaIndex (0,1,8), (897/1000)⟩ [139, 80] ⟨areaIndex (0,1,8),true,(6139/50000)⟩,
   .regular ⟨.polynomial 72,[114],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[98, 34, 26, 151, 161, 17, 16],⟨areaIndex (1,2,6),true,(94439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[98, 7, 39, 152, 157, 136, 12],⟨areaIndex (1,6,7),true,(131139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[24, 35, 39, 153, 23, 143],⟨areaIndex (0,6,9),true,(96689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 6,1,9, false⟩,[25, 36, 40, 154, 5, 16, 129],⟨areaIndex (1,6,9),true,(261081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[99, 112, 57, 152, 70, 124, 67],⟨areaIndex (2,7,8),true,(30431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[98, 108, 147, 24, 166, 20, 143],⟨areaIndex (1,2,7),true,(26487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[99, 109, 148, 25, 27, 10],⟨areaIndex (3,7,9),true,(94473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[99, 107, 149, 25, 9, 133],⟨areaIndex (1,7,9),true,(6703/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[99, 127, 51, 7, 138, 16, 11],⟨areaIndex (4,6,9),true,(377963/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(377963/1000000)⟩, ⟨areaIndex (1,7,9),true,(6703/62500)⟩, ⟨areaIndex (3,7,9),true,(94473/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26487/200000)⟩, ⟨areaIndex (2,7,8),true,(30431/250000)⟩, ⟨areaIndex (1,6,9),true,(261081/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(96689/500000)⟩, ⟨areaIndex (1,6,7),true,(131139/1000000)⟩, ⟨areaIndex (1,2,6),true,(94439/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,8),true,(6139/50000)⟩, ⟨areaIndex (0,1,9),true,(8543/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[100, 128, 52, 8, 19, 4, 113],⟨areaIndex (6,7,8),true,(12877/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[101, 129, 53, 9, 136, 17, 112],⟨areaIndex (6,8,9),true,(7149/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[97, 4, 3, 146, 168, 162, 8],⟨areaIndex (0,6,7),true,(21253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[97, 120, 61, 43, 14, 106, 105],⟨areaIndex (0,8,9),false,(179421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[97, 4, 9, 144, 171, 33, 159],⟨areaIndex (0,5,6),true,(122843/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[98, 5, 10, 145, 15, 162, 155],⟨areaIndex (0,6,8),true,(85833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[99, 6, 11, 146, 99],⟨areaIndex (1,6,9),false,(382621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[98, 5, 12, 52, 152, 128, 20],⟨areaIndex (3,5,6),true,(383373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,8, false⟩,[99, 6, 13, 53, 31, 67],⟨areaIndex (3,6,8),true,(24361/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[99, 43, 138, 140, 179, 178, 177],⟨areaIndex (0,1,7),true,(23091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[100, 44, 139, 141, 43, 42],⟨areaIndex (0,2,7),true,(969/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[101, 45, 140, 142, 35, 156, 32],⟨areaIndex (1,5,7),true,(49369/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(49369/100000)⟩, ⟨areaIndex (0,2,7),true,(969/6250)⟩, ⟨areaIndex (0,1,7),true,(23091/200000)⟩,
   ⟨areaIndex (3,6,8),true,(24361/125000)⟩, ⟨areaIndex (3,5,6),true,(383373/1000000)⟩, ⟨areaIndex (1,6,9),false,(382621/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(85833/500000)⟩, ⟨areaIndex (0,5,6),true,(122843/500000)⟩, ⟨areaIndex (0,8,9),false,(179421/250000)⟩,
   ⟨areaIndex (0,6,7),true,(21253/200000)⟩, ⟨areaIndex (6,8,9),true,(7149/31250)⟩, ⟨areaIndex (6,7,8),true,(12877/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[102, 46, 141, 143, 21, 136],⟨areaIndex (3,5,7),false,(291157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[103, 47, 142, 144, 141, 5, 132],⟨areaIndex (5,6,7),true,(174107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[23, 28, 86, 145, 32, 138],⟨areaIndex (3,4,7),true,(150583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[2, 128, 75, 136, 121, 51],⟨areaIndex (0,3,8),false,(143827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[3, 129, 76, 137, 113, 160],⟨areaIndex (1,3,8),false,(329521/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 130, 77, 138, 162, 5],⟨areaIndex (1,5,8),true,(210773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[5, 131, 78, 139, 150, 146, 144],⟨areaIndex (2,6,8),true,(24541/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,7, false⟩,[6, 132, 79, 140, 6],⟨areaIndex (3,7,8),false,(198157/500000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 134],⟨areaIndex (0,3,5),true,(192879/250000)⟩⟩, .regular ⟨.polynomial 74,[25, 134],⟨areaIndex (2,3,5),true,(360787/500000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 58, 153],⟨areaIndex (0,2,3),true,(39539/100000)⟩⟩, .regular ⟨.polynomial 76,[71, 17, 4],⟨areaIndex (0,2,8),true,(456053/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(456053/1000000)⟩, ⟨areaIndex (0,2,3),true,(39539/100000)⟩, ⟨areaIndex (2,3,5),true,(360787/500000)⟩,
   ⟨areaIndex (0,3,5),true,(192879/250000)⟩, ⟨areaIndex (3,7,8),false,(198157/500000)⟩, ⟨areaIndex (2,6,8),true,(24541/200000)⟩,
   ⟨areaIndex (1,5,8),true,(210773/1000000)⟩, ⟨areaIndex (1,3,8),false,(329521/500000)⟩, ⟨areaIndex (0,3,8),false,(143827/250000)⟩,
   ⟨areaIndex (3,4,7),true,(150583/1000000)⟩, ⟨areaIndex (5,6,7),true,(174107/1000000)⟩, ⟨areaIndex (3,5,7),false,(291157/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 77,[184, 18, 15],⟨areaIndex (0,3,8),true,(229777/500000)⟩⟩, .regular ⟨.polynomial 77,[9, 185, 19],⟨areaIndex (3,6,8),false,(155321/500000)⟩⟩,
   .regular ⟨.polynomial 78,[21, 23, 12],⟨areaIndex (0,5,7),true,(263029/500000)⟩⟩, .regular ⟨.polynomial 79,[24, 21, 26],⟨areaIndex (0,7,8),true,(406701/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[24, 22, 26],⟨areaIndex (0,6,9),false,(1269/4000)⟩⟩, .regular ⟨.polynomial 81,[32, 173, 160],⟨areaIndex (1,2,3),true,(63687/200000)⟩⟩,
   .regular ⟨.polynomial 82,[38, 170, 80],⟨areaIndex (1,2,4),true,(245361/500000)⟩⟩, .regular ⟨.polynomial 83,[39, 76, 12],⟨areaIndex (1,2,8),true,(214543/500000)⟩⟩,
   .regular ⟨.polynomial 84,[72, 14, 149],⟨areaIndex (1,4,5),true,(83807/200000)⟩⟩, .regular ⟨.polynomial 85,[173, 38, 33],⟨areaIndex (1,4,9),true,(183011/250000)⟩⟩,
   .regular ⟨.polynomial 86,[86, 41, 20],⟨areaIndex (1,5,7),true,(5307/10000)⟩⟩, .regular ⟨.polynomial 87,[42, 80, 34],⟨areaIndex (1,7,8),true,(94353/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(94353/250000)⟩, ⟨areaIndex (1,5,7),true,(5307/10000)⟩, ⟨areaIndex (1,4,9),true,(183011/250000)⟩,
   ⟨areaIndex (1,4,5),true,(83807/200000)⟩, ⟨areaIndex (1,2,8),true,(214543/500000)⟩, ⟨areaIndex (1,2,4),true,(245361/500000)⟩,
   ⟨areaIndex (1,2,3),true,(63687/200000)⟩, ⟨areaIndex (0,6,9),false,(1269/4000)⟩, ⟨areaIndex (0,7,8),true,(406701/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(263029/500000)⟩, ⟨areaIndex (3,6,8),false,(155321/500000)⟩, ⟨areaIndex (0,3,8),true,(229777/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 88,[167, 165, 21],⟨areaIndex (2,3,4),true,(336583/1000000)⟩⟩, .regular ⟨.polynomial 89,[41, 162, 146],⟨areaIndex (2,8,9),true,(76931/250000)⟩⟩,
   .regular ⟨.polynomial 90,[17, 32, 198, 100, 22],⟨areaIndex (0,5,6),true,(65317/250000)⟩⟩, .regular ⟨.polynomial 5,[199, 189, 69, 33, 23],⟨areaIndex (0,6,9),true,(46519/200000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 169, 9, 171, 130],⟨areaIndex (1,2,7),true,(137767/1000000)⟩⟩, .regular ⟨.polynomial 91,[18, 162, 16, 19, 147],⟨areaIndex (2,3,8),true,(209329/500000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 155, 15, 163, 29],⟨areaIndex (0,5,8),true,(3238/15625)⟩⟩, .regular ⟨.polynomial 93,[188, 156, 8, 164, 30],⟨areaIndex (1,5,8),true,(216683/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[15, 18, 204, 42, 38],⟨areaIndex (3,6,9),false,(56269/125000)⟩⟩, .regular ⟨.polynomial 17,[55, 106, 202, 180, 41],⟨areaIndex (1,4,8),true,(128241/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[22, 157, 3, 8, 42],⟨areaIndex (2,5,8),true,(9247/62500)⟩⟩, .regular ⟨.polynomial 96,[22, 160, 19, 168, 129],⟨areaIndex (3,7,8),true,(246487/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(246487/1000000)⟩, ⟨areaIndex (2,5,8),true,(9247/62500)⟩, ⟨areaIndex (1,4,8),true,(128241/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(56269/125000)⟩, ⟨areaIndex (1,5,8),true,(216683/1000000)⟩, ⟨areaIndex (0,5,8),true,(3238/15625)⟩,
   ⟨areaIndex (2,3,8),true,(209329/500000)⟩, ⟨areaIndex (1,2,7),true,(137767/1000000)⟩, ⟨areaIndex (0,6,9),true,(46519/200000)⟩,
   ⟨areaIndex (0,5,6),true,(65317/250000)⟩, ⟨areaIndex (2,8,9),true,(76931/250000)⟩, ⟨areaIndex (2,3,4),true,(336583/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 97,[23, 159, 198, 169, 130],⟨areaIndex (3,8,9),true,(82059/250000)⟩⟩, .regular ⟨.polynomial 98,[60, 47, 9, 184, 45],⟨areaIndex (1,6,9),true,(268489/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 159, 201, 185, 46],⟨areaIndex (1,7,9),true,(107643/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 160, 0, 112, 142],⟨areaIndex (4,7,9),true,(6243/50000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 212, 171, 221, 192, 31, 159],⟨areaIndex (1,5,6),true,(238879/1000000)⟩⟩, .regular ⟨.polynomial 99,[23, 47, 11, 219, 21, 213, 36],⟨areaIndex (0,2,6),true,(202573/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[198, 48, 6, 220, 18, 214, 37],⟨areaIndex (0,6,7),true,(22453/200000)⟩⟩, .regular ⟨.polynomial 36,[212, 5, 116, 221, 205, 195, 158],⟨areaIndex (1,6,8),true,(62699/500000)⟩⟩,
   .regular ⟨.polynomial 37,[48, 46, 17, 200, 216, 21, 162],⟨areaIndex (1,6,7),true,(134011/1000000)⟩⟩, .regular ⟨.polynomial 101,[217, 10, 51, 35, 32, 185, 165],⟨areaIndex (3,6,8),true,(117331/500000)⟩⟩,
   .regular ⟨.polynomial 102,[68, 183, 208, 17, 69, 62, 149],⟨areaIndex (0,2,7),true,(167501/1000000)⟩⟩, .regular ⟨.polynomial 40,[216, 184, 120, 0, 209, 188, 162],⟨areaIndex (2,7,8),true,(125811/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(125811/1000000)⟩, ⟨areaIndex (0,2,7),true,(167501/1000000)⟩, ⟨areaIndex (3,6,8),true,(117331/500000)⟩,
   ⟨areaIndex (1,6,7),true,(134011/1000000)⟩, ⟨areaIndex (1,6,8),true,(62699/500000)⟩, ⟨areaIndex (0,6,7),true,(22453/200000)⟩,
   ⟨areaIndex (0,2,6),true,(202573/1000000)⟩, ⟨areaIndex (1,5,6),true,(238879/1000000)⟩, ⟨areaIndex (4,7,9),true,(6243/50000)⟩,
   ⟨areaIndex (1,7,9),true,(107643/1000000)⟩, ⟨areaIndex (1,6,9),true,(268489/1000000)⟩, ⟨areaIndex (3,8,9),true,(82059/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 103,[70, 60, 210, 200, 71, 176, 151],⟨areaIndex (0,4,6),true,(41873/250000)⟩⟩, .regular ⟨.polynomial 104,[24, 173, 190, 74, 192, 73, 148],⟨areaIndex (3,4,7),true,(33909/200000)⟩⟩,
   .regular ⟨.polynomial 44,[231, 60, 222, 197, 228, 13, 58],⟨areaIndex (1,3,6),true,(187123/1000000)⟩⟩, .regular ⟨.polynomial 45,[232, 172, 207, 213, 53, 14, 154],⟨areaIndex (0,3,7),true,(160347/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[224, 58, 6],⟨areaIndex (0,3,8),true,(7802/15625)⟩⟩, .regular ⟨.polynomial 51,[49, 215, 16],⟨areaIndex (0,3,9),true,(27933/62500)⟩⟩,
   .regular ⟨.polynomial 106,[5, 26, 66],⟨areaIndex (0,4,9),true,(15561/20000)⟩⟩, .regular ⟨.polynomial 54,[12, 61, 66],⟨areaIndex (0,7,8),true,(412701/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[5, 61, 23],⟨areaIndex (1,3,9),false,(12913/20000)⟩⟩, .regular ⟨.polynomial 59,[52, 204, 20],⟨areaIndex (1,3,9),true,(181597/500000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 13, 56],⟨areaIndex (1,5,7),true,(546997/1000000)⟩⟩, .regular ⟨.polynomial 64,[200, 196, 19],⟨areaIndex (2,4,9),true,(15543/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(15543/50000)⟩, ⟨areaIndex (1,5,7),true,(546997/1000000)⟩, ⟨areaIndex (1,3,9),true,(181597/500000)⟩,
   ⟨areaIndex (1,3,9),false,(12913/20000)⟩, ⟨areaIndex (0,7,8),true,(412701/1000000)⟩, ⟨areaIndex (0,4,9),true,(15561/20000)⟩,
   ⟨areaIndex (0,3,9),true,(27933/62500)⟩, ⟨areaIndex (0,3,8),true,(7802/15625)⟩, ⟨areaIndex (0,3,7),true,(160347/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(187123/1000000)⟩, ⟨areaIndex (3,4,7),true,(33909/200000)⟩, ⟨areaIndex (0,4,6),true,(41873/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 66,[193, 14, 186],⟨areaIndex (3,5,6),true,(210331/500000)⟩⟩, .regular ⟨.polynomial 68,[194, 24, 184],⟨areaIndex (3,5,9),true,(128559/250000)⟩⟩,
   .support 70 ⟨areaIndex (1,8,9), areaIndex (0,8,9), areaIndex (0,1,9), (897/1000)⟩ [209, 70] ⟨areaIndex (0,1,9),true,(27747/200000)⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[183, 203, 36, 21, 8, 3, 87],⟨areaIndex (4,6,9),true,(393499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[184, 204, 37, 22, 8, 16, 189],⟨areaIndex (6,7,8),true,(28567/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[183, 4, 38, 237, 67, 221, 6],⟨areaIndex (1,6,7),true,(3793/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[184, 199, 35, 13, 184],⟨areaIndex (0,5,8),false,(287563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[185, 200, 36, 14, 13, 5],⟨areaIndex (3,8,9),true,(339061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 6,0,5, true⟩,[64, 22, 74, 240, 59, 37],⟨areaIndex (0,5,6),true,(8241/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,7, false⟩,[65, 23, 75, 241, 17, 13],⟨areaIndex (0,6,7),true,(358/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 6,0,9, false⟩,[66, 24, 76, 242, 16, 232],⟨areaIndex (0,6,9),true,(49109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,1,9, false⟩,[67, 25, 77, 243, 8, 13, 218],⟨areaIndex (1,6,9),true,(295471/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(295471/1000000)⟩, ⟨areaIndex (0,6,9),true,(49109/200000)⟩, ⟨areaIndex (0,6,7),true,(358/3125)⟩,
   ⟨areaIndex (0,5,6),true,(8241/31250)⟩, ⟨areaIndex (3,8,9),true,(339061/1000000)⟩, ⟨areaIndex (0,5,8),false,(287563/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(3793/25000)⟩, ⟨areaIndex (6,7,8),true,(28567/200000)⟩, ⟨areaIndex (4,6,9),true,(393499/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(27747/200000)⟩, ⟨areaIndex (3,5,9),true,(128559/250000)⟩, ⟨areaIndex (3,5,6),true,(210331/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,8,9, true⟩,[165, 70, 2, 3, 234, 195, 193],⟨areaIndex (6,8,9),true,(243799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 6,3,5, false⟩,[81, 0, 2, 79, 64, 206, 11],⟨areaIndex (3,5,6),true,(1697/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 6,3,8, false⟩,[82, 1, 3, 80, 21, 6],⟨areaIndex (3,6,8),true,(62681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[83, 196, 238, 19, 12, 222],⟨areaIndex (1,7,9),true,(26977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[84, 197, 239, 20, 22, 8],⟨areaIndex (3,7,9),true,(101851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[20, 0, 1, 233, 255, 249, 6],⟨areaIndex (0,6,7),true,(28743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[184, 207, 46, 44, 15, 193, 192],⟨areaIndex (0,8,9),false,(717357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[184, 15, 7, 231, 101, 248, 241],⟨areaIndex (0,6,8),true,(10763/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[182, 30, 221, 223, 220, 6, 211],⟨areaIndex (5,6,7),true,(181067/1000000)⟩⟩, .regular ⟨.polynomial 77,[253, 1, 6],⟨areaIndex (0,3,8),true,(128983/250000)⟩⟩,
   .regular ⟨.polynomial 79,[4, 2, 17],⟨areaIndex (0,7,8),true,(86003/200000)⟩⟩, .regular ⟨.polynomial 87,[17, 39, 18],⟨areaIndex (1,7,8),true,(419953/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(419953/1000000)⟩, ⟨areaIndex (0,7,8),true,(86003/200000)⟩, ⟨areaIndex (0,3,8),true,(128983/250000)⟩,
   ⟨areaIndex (5,6,7),true,(181067/1000000)⟩, ⟨areaIndex (0,6,8),true,(10763/62500)⟩, ⟨areaIndex (0,8,9),false,(717357/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(28743/250000)⟩, ⟨areaIndex (3,7,9),true,(101851/1000000)⟩, ⟨areaIndex (1,7,9),true,(26977/250000)⟩,
   ⟨areaIndex (3,6,8),true,(62681/250000)⟩, ⟨areaIndex (3,5,6),true,(1697/4000)⟩, ⟨areaIndex (6,8,9),true,(243799/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 96,[2, 209, 1, 217, 76],⟨areaIndex (0,5,8),true,(110989/500000)⟩⟩, .regular ⟨.polynomial 96,[3, 210, 2, 218, 18],⟨areaIndex (3,7,8),true,(152963/500000)⟩⟩,
   .regular ⟨.polynomial 97,[4, 209, 248, 219, 19],⟨areaIndex (3,8,9),true,(3913/10000)⟩⟩, .regular ⟨.polynomial 108,[5, 14, 7, 0, 8],⟨areaIndex (3,6,8),true,(134639/500000)⟩⟩,
   .regular ⟨.polynomial 100,[244, 8, 2, 266, 4, 260, 83],⟨areaIndex (0,6,7),true,(31683/250000)⟩⟩, .regular ⟨.polynomial 50,[7, 4, 222],⟨areaIndex (0,3,5),true,(83091/100000)⟩⟩,
   .regular ⟨.polynomial 50,[208, 5, 223],⟨areaIndex (0,3,8),false,(564913/1000000)⟩⟩, .regular ⟨.polynomial 105,[263, 11, 3],⟨areaIndex (0,3,8),true,(267243/500000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 12, 27],⟨areaIndex (0,7,8),true,(17671/40000)⟩⟩, .regular ⟨.polynomial 68,[226, 6, 216],⟨areaIndex (3,5,9),true,(5773/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[212, 227, 9, 2, 212],⟨areaIndex (0,5,8),false,(50481/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,0,5, true⟩,[4, 7, 15, 267, 5, 10],⟨areaIndex (0,5,6),true,(144919/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(144919/500000)⟩, ⟨areaIndex (0,5,8),false,(50481/200000)⟩, ⟨areaIndex (3,5,9),true,(5773/10000)⟩,
   ⟨areaIndex (0,7,8),true,(17671/40000)⟩, ⟨areaIndex (0,3,8),true,(267243/500000)⟩, ⟨areaIndex (0,3,8),false,(564913/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(83091/100000)⟩, ⟨areaIndex (0,6,7),true,(31683/250000)⟩, ⟨areaIndex (3,6,8),true,(134639/500000)⟩,
   ⟨areaIndex (3,8,9),true,(3913/10000)⟩, ⟨areaIndex (3,7,8),true,(152963/500000)⟩, ⟨areaIndex (0,5,8),true,(110989/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 6,5,8, false⟩,[5, 8, 16, 268, 1, 229],⟨areaIndex (5,6,8),false,(2639/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 6,5,9, false⟩,[6, 9, 17, 269, 211, 3, 220],⟨areaIndex (5,6,9),false,(275517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,6, true⟩,[19, 219, 261, 5, 2, 1, 0],⟨areaIndex (5,6,7),false,(18019/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,6,7),false,(18019/100000)⟩, ⟨areaIndex (5,6,9),false,(275517/1000000)⟩, ⟨areaIndex (5,6,8),false,(2639/25000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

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
  exact false_of_endpoints (l := 18) (u := 0)
    (index := areaIndex (5,6,7)) (low := (181067/1000000))
    (high := (18019/100000)) hb17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmpStage0
