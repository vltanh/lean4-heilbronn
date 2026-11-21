module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(113439/250000)), ((21139/200000),(86351/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((435491/1000000),(1165687/2000000)), ((863161/1000000),(1)), ((257331/1000000),(611479/1000000)), ((35559/200000),(132713/250000)), ((577567/1000000),(849449/1000000)), ((212863/1000000),(107849/200000)), ((183491/1000000),(185757/500000)), ((49153/62500),(420219/500000)), ((18851/20000),(1)), ((119863/1000000),(412479/1000000))]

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (1,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(570065407863/1000000000000)⟩, ⟨areaIndex (4,5,8),false,(15558424389/125000000000)⟩, ⟨areaIndex (4,5,7),false,(247629857037/500000000000)⟩,
   ⟨areaIndex (4,5,6),false,(241567646551/500000000000)⟩, ⟨areaIndex (3,4,8),false,(492810258771/2000000000000)⟩, ⟨areaIndex (2,5,9),false,(170390316979/250000000000)⟩,
   ⟨areaIndex (2,5,8),false,(154180219431/500000000000)⟩, ⟨areaIndex (2,4,9),false,(501930375727/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(1247443786813/2000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(554603291/1000000000)⟩, ⟨areaIndex (1,8,9),false,(371141521821/500000000000)⟩, ⟨areaIndex (1,5,9),false,(187580393581/200000000000)⟩,
   ⟨areaIndex (1,5,8),false,(35464909441/100000000000)⟩, ⟨areaIndex (1,4,9),false,(213693665513/250000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(173607126611/250000000000)⟩,
   ⟨areaIndex (1,2,8),false,(163020179079/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,8,9),false,(28823/40000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(4739807167/40000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(435491/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(97590511289/250000000000)⟩, ⟨areaIndex (1,3,8),true,(11555663641/25000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(4093796579/5000000000)⟩,
   ⟨areaIndex (1,3,4),true,(910599319/2000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(184651/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(80195780009/500000000000)⟩,
   ⟨areaIndex (0,5,7),true,(47291763527/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(131952006981/500000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(141036840343/500000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(123418271793/250000000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,9),true,(2259537413/20000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(36306334487/250000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (570065407863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (15558424389/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (247629857037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (241567646551/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (492810258771/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (170390316979/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (154180219431/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (501930375727/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (1247443786813/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (554603291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (371141521821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (187580393581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (35464909441/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (213693665513/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (173607126611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (163020179079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (28823/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1025964259119/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (4739807167/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (435491/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (598947447487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (97590511289/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (11555663641/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (4093796579/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (910599319/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (184651/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (80195780009/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (47291763527/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (131952006981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (141036840343/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (123418271793/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (2259537413/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (36306334487/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 5 0 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 1 3 4 6

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 8 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 8 2 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,5,6)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,5,6)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,5,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[(4,5,6),(4,5,7)]), ((-1023/1000),[(4,5,6)]), ((1023/1000),[(5,6,7)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[(4,5,7),(4,5,6)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,6,7)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 6) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,2,5) 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,8) 6

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,4,7) 6

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,7,8) 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨1,2,3,6,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,2,4,6,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 4 3 5 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 5 9 1 3 6 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 5 9 2 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 1 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 8 9 0 1 4 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,2,6,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,3,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (4,5,7) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 8 9 1 3 4 6

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 58, 26],⟨areaIndex (0,5,9),true,(211229/500000)⟩⟩, .regular ⟨.polynomial 1,[60, 59, 25],⟨areaIndex (0,8,9),true,(346391/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 30, 27],⟨areaIndex (4,5,9),true,(60899/200000)⟩⟩, .regular ⟨.polynomial 2,[3, 32, 28],⟨areaIndex (4,8,9),false,(192033/500000)⟩⟩,
   .regular ⟨.polynomial 3,[57, 52, 56, 53, 21],⟨areaIndex (1,5,6),true,(161929/1000000)⟩⟩, .regular ⟨.polynomial 4,[72, 43, 71, 45, 14],⟨areaIndex (0,2,7),true,(147071/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[48, 44, 46, 45, 15],⟨areaIndex (2,5,7),true,(189401/1000000)⟩⟩, .regular ⟨.polynomial 6,[79, 36, 68, 56, 29],⟨areaIndex (1,4,8),true,(48549/500000)⟩⟩,
   .regular ⟨.polynomial 7,[74, 37, 69, 47, 30],⟨areaIndex (2,4,8),true,(3369/20000)⟩⟩, .regular ⟨.polynomial 8,[1, 6, 56, 38, 23],⟨areaIndex (4,8,9),true,(161463/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[81, 40, 73, 5, 24],⟨areaIndex (0,5,6),true,(122031/1000000)⟩⟩, .regular ⟨.polynomial 10,[74, 36, 10, 40, 11],⟨areaIndex (0,5,8),true,(22887/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(22887/200000)⟩, ⟨areaIndex (0,5,6),true,(122031/1000000)⟩, ⟨areaIndex (4,8,9),true,(161463/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(3369/20000)⟩, ⟨areaIndex (1,4,8),true,(48549/500000)⟩, ⟨areaIndex (2,5,7),true,(189401/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(147071/1000000)⟩, ⟨areaIndex (1,5,6),true,(161929/1000000)⟩, ⟨areaIndex (4,8,9),false,(192033/500000)⟩,
   ⟨areaIndex (4,5,9),true,(60899/200000)⟩, ⟨areaIndex (0,8,9),true,(346391/1000000)⟩, ⟨areaIndex (0,5,9),true,(211229/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[81, 2, 73, 56, 32],⟨areaIndex (1,4,8),true,(110409/1000000)⟩⟩, .regular ⟨.polynomial 12,[63, 40, 58, 45, 25],⟨areaIndex (3,7,8),true,(48593/250000)⟩⟩,
   .regular ⟨.polynomial 13,[64, 39, 58, 46, 26],⟨areaIndex (3,8,9),true,(151599/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 42, 60, 44, 27],⟨areaIndex (4,7,8),true,(20423/200000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 41, 60, 45, 12],⟨areaIndex (1,5,8),true,(6087/31250)⟩⟩, .regular ⟨.polynomial 15,[4, 42, 61, 46, 29],⟨areaIndex (4,8,9),true,(210941/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[86, 42, 76, 62, 38],⟨areaIndex (1,7,9),true,(104151/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 43, 0, 1, 29],⟨areaIndex (4,7,9),true,(29137/250000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 3, 53, 91, 81, 73, 34],⟨areaIndex (0,3,8),true,(959/4000)⟩⟩, .regular ⟨.polynomial 19,[47, 87, 79, 60, 20, 59, 28],⟨areaIndex (0,5,7),true,(125217/500000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 88, 20, 60, 80, 13, 29],⟨areaIndex (0,7,8),true,(93431/500000)⟩⟩, .regular ⟨.polynomial 21,[77, 60, 71, 65, 75, 62, 42],⟨areaIndex (3,4,6),true,(94979/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(94979/500000)⟩, ⟨areaIndex (0,7,8),true,(93431/500000)⟩, ⟨areaIndex (0,5,7),true,(125217/500000)⟩,
   ⟨areaIndex (0,3,8),true,(959/4000)⟩, ⟨areaIndex (4,7,9),true,(29137/250000)⟩, ⟨areaIndex (1,7,9),true,(104151/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(210941/1000000)⟩, ⟨areaIndex (1,5,8),true,(6087/31250)⟩, ⟨areaIndex (4,7,8),true,(20423/200000)⟩,
   ⟨areaIndex (3,8,9),true,(151599/500000)⟩, ⟨areaIndex (3,7,8),true,(48593/250000)⟩, ⟨areaIndex (1,4,8),true,(110409/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[97, 53, 77, 85, 95, 57, 47],⟨areaIndex (1,4,8),true,(28609/250000)⟩⟩, .regular ⟨.polynomial 23,[68, 52, 63, 57, 65, 54, 31],⟨areaIndex (3,4,7),true,(9151/62500)⟩⟩,
   .regular ⟨.polynomial 24,[91, 15, 63],⟨areaIndex (0,2,5),true,(308031/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 15, 59],⟨areaIndex (0,3,5),true,(89437/200000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 16, 57],⟨areaIndex (0,4,5),true,(60087/200000)⟩⟩, .regular ⟨.polynomial 27,[7, 87, 55],⟨areaIndex (0,5,9),true,(218217/500000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 25, 67],⟨areaIndex (1,2,5),true,(347929/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 14, 60],⟨areaIndex (1,4,5),true,(20111/50000)⟩⟩,
   .regular ⟨.polynomial 30,[72, 70, 6],⟨areaIndex (2,3,4),true,(5194/15625)⟩⟩, .regular ⟨.polynomial 31,[26, 68, 59],⟨areaIndex (2,5,9),true,(375401/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 66, 35],⟨areaIndex (3,4,5),false,(277873/1000000)⟩⟩, .regular ⟨.polynomial 33,[67, 21, 62],⟨areaIndex (3,5,7),true,(95093/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(95093/250000)⟩, ⟨areaIndex (3,4,5),false,(277873/1000000)⟩, ⟨areaIndex (2,5,9),true,(375401/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(5194/15625)⟩, ⟨areaIndex (1,4,5),true,(20111/50000)⟩, ⟨areaIndex (1,2,5),true,(347929/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(218217/500000)⟩, ⟨areaIndex (0,4,5),true,(60087/200000)⟩, ⟨areaIndex (0,3,5),true,(89437/200000)⟩,
   ⟨areaIndex (0,2,5),true,(308031/1000000)⟩, ⟨areaIndex (3,4,7),true,(9151/62500)⟩, ⟨areaIndex (1,4,8),true,(28609/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[68, 21, 61],⟨areaIndex (3,5,9),true,(244599/500000)⟩⟩, .regular ⟨.polynomial 35,[66, 21, 64],⟨areaIndex (4,5,7),true,(57623/200000)⟩⟩,
   .regular ⟨.polynomial 36,[67, 20, 63],⟨areaIndex (4,5,9),true,(396941/1000000)⟩⟩, .support 37 ⟨areaIndex (4,5,6), areaIndex (4,5,7), areaIndex (5,6,7), (1023/1000)⟩ [69, 41] ⟨areaIndex (5,6,7),true,(143929/1000000)⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [2, 43] ⟨areaIndex (4,6,7),true,(76023/500000)⟩, .regular ⟨.polynomial 39,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[64, 71, 30, 103, 112, 90, 37],⟨areaIndex (1,6,8),true,(13187/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[65, 72, 31, 104, 37, 81, 36],⟨areaIndex (2,7,8),true,(120279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[65, 24, 102, 106, 118, 101, 99],⟨areaIndex (1,2,7),true,(24439/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[65, 69, 103, 22, 116, 57, 56],⟨areaIndex (1,5,7),false,(364787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[66, 70, 104, 23, 115, 56],⟨areaIndex (1,7,8),false,(538677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[66, 84, 42, 103, 92, 3, 74],⟨areaIndex (6,7,8),true,(120987/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(120987/1000000)⟩, ⟨areaIndex (1,7,8),false,(538677/1000000)⟩, ⟨areaIndex (1,5,7),false,(364787/500000)⟩,
   ⟨areaIndex (1,2,7),true,(24439/200000)⟩, ⟨areaIndex (2,7,8),true,(120279/1000000)⟩, ⟨areaIndex (1,6,8),true,(13187/125000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,6,7),true,(76023/500000)⟩, ⟨areaIndex (5,6,7),true,(143929/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(396941/1000000)⟩, ⟨areaIndex (4,5,7),true,(57623/200000)⟩, ⟨areaIndex (3,5,9),true,(244599/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[65, 24, 96, 100, 119, 20, 19],⟨areaIndex (0,5,6),true,(168213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[66, 25, 97, 101, 102, 17],⟨areaIndex (1,5,6),true,(163517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[67, 26, 98, 102, 64, 15],⟨areaIndex (4,5,6),false,(92789/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[66, 82, 32, 102, 26, 84, 33],⟨areaIndex (4,7,8),true,(111413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[6, 12, 98, 2, 96, 77, 76],⟨areaIndex (6,8,9),true,(52891/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,8), 6,1,9, false⟩,[6, 5, 10, 99, 34, 97],⟨areaIndex (1,6,9),true,(35053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[64, 1, 0, 11, 107, 86, 17],⟨areaIndex (3,5,6),true,(356163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[64, 29, 93, 95, 129, 128, 127],⟨areaIndex (0,1,7),true,(114879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[65, 30, 94, 96, 25, 109, 24],⟨areaIndex (1,5,7),true,(87197/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[66, 31, 95, 97, 15, 91],⟨areaIndex (3,5,7),false,(587221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[67, 32, 96, 98, 66, 23],⟨areaIndex (4,5,7),false,(230569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[68, 33, 97, 99, 96, 4, 89],⟨areaIndex (5,6,7),true,(84159/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(84159/500000)⟩, ⟨areaIndex (4,5,7),false,(230569/500000)⟩, ⟨areaIndex (3,5,7),false,(587221/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(87197/200000)⟩, ⟨areaIndex (0,1,7),true,(114879/1000000)⟩, ⟨areaIndex (3,5,6),true,(356163/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(35053/250000)⟩, ⟨areaIndex (6,8,9),true,(52891/250000)⟩, ⟨areaIndex (4,7,8),true,(111413/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(92789/200000)⟩, ⟨areaIndex (1,5,6),true,(163517/1000000)⟩, ⟨areaIndex (0,5,6),true,(168213/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[18, 24, 53, 100, 27, 94],⟨areaIndex (3,4,7),true,(74471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[68, 41, 96, 99, 34, 32, 31],⟨areaIndex (0,5,7),true,(327397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 89, 48, 94, 135, 133, 6],⟨areaIndex (0,1,8),true,(54429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[5, 90, 49, 95, 79, 114],⟨areaIndex (1,3,8),false,(66181/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 91, 50, 96, 117, 7],⟨areaIndex (1,5,8),true,(198717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[7, 92, 51, 97, 106, 102, 101],⟨areaIndex (2,6,8),true,(122457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 93, 14, 95, 37, 4],⟨areaIndex (0,5,8),true,(63309/500000)⟩⟩, .regular ⟨.polynomial 40,[132, 18, 104],⟨areaIndex (0,2,5),true,(354213/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[129, 1, 97],⟨areaIndex (0,4,5),true,(156309/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 127, 95],⟨areaIndex (0,5,9),true,(513397/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 121, 110],⟨areaIndex (1,2,3),true,(61639/200000)⟩⟩, .regular ⟨.polynomial 43,[127, 28, 5],⟨areaIndex (1,2,8),true,(320953/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(320953/1000000)⟩, ⟨areaIndex (1,2,3),true,(61639/200000)⟩, ⟨areaIndex (0,5,9),true,(513397/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(156309/500000)⟩, ⟨areaIndex (0,2,5),true,(354213/1000000)⟩, ⟨areaIndex (0,5,8),true,(63309/500000)⟩,
   ⟨areaIndex (2,6,8),true,(122457/1000000)⟩, ⟨areaIndex (1,5,8),true,(198717/1000000)⟩, ⟨areaIndex (1,3,8),false,(66181/100000)⟩,
   ⟨areaIndex (0,1,8),true,(54429/500000)⟩, ⟨areaIndex (0,5,7),true,(327397/1000000)⟩, ⟨areaIndex (3,4,7),true,(74471/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[47, 7, 101],⟨areaIndex (1,4,5),true,(406153/1000000)⟩⟩, .regular ⟨.polynomial 45,[121, 119, 32],⟨areaIndex (1,4,7),true,(169023/500000)⟩⟩,
   .regular ⟨.polynomial 46,[120, 31, 26],⟨areaIndex (1,7,8),true,(319483/1000000)⟩⟩, .regular ⟨.polynomial 47,[115, 113, 14],⟨areaIndex (2,3,4),true,(167471/500000)⟩⟩,
   .regular ⟨.polynomial 48,[150, 120, 13, 131, 94],⟨areaIndex (0,1,9),true,(114503/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 34, 5, 129, 13],⟨areaIndex (1,2,6),true,(94229/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[131, 126, 130, 5, 95],⟨areaIndex (1,5,6),true,(41011/250000)⟩⟩, .regular ⟨.polynomial 10,[10, 104, 9, 108, 79],⟨areaIndex (0,5,8),true,(26951/200000)⟩⟩,
   .regular ⟨.polynomial 50,[117, 41, 46, 110, 88],⟨areaIndex (5,6,9),true,(56777/250000)⟩⟩, .regular ⟨.polynomial 11,[18, 63, 142, 125, 101],⟨areaIndex (1,4,8),true,(121437/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 109, 7, 111, 94],⟨areaIndex (4,7,8),true,(57811/500000)⟩⟩, .regular ⟨.polynomial 15,[1, 108, 127, 112, 95],⟨areaIndex (4,8,9),true,(26729/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(26729/125000)⟩, ⟨areaIndex (4,7,8),true,(57811/500000)⟩, ⟨areaIndex (1,4,8),true,(121437/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(56777/250000)⟩, ⟨areaIndex (0,5,8),true,(26951/200000)⟩, ⟨areaIndex (1,5,6),true,(41011/250000)⟩,
   ⟨areaIndex (1,2,6),true,(94229/1000000)⟩, ⟨areaIndex (0,1,9),true,(114503/1000000)⟩, ⟨areaIndex (2,3,4),true,(167471/500000)⟩,
   ⟨areaIndex (1,7,8),true,(319483/1000000)⟩, ⟨areaIndex (1,4,7),true,(169023/500000)⟩, ⟨areaIndex (1,4,5),true,(406153/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[7, 108, 142, 128, 104],⟨areaIndex (1,7,9),true,(26087/250000)⟩⟩, .regular ⟨.polynomial 17,[132, 109, 0, 1, 95],⟨areaIndex (4,7,9),true,(11701/100000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 4, 113, 140, 118, 12, 100],⟨areaIndex (3,7,8),true,(205839/1000000)⟩⟩, .regular ⟨.polynomial 52,[139, 112, 44, 50, 137, 6, 98],⟨areaIndex (3,6,8),true,(44043/250000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 114, 126, 51, 128, 49, 93],⟨areaIndex (3,4,7),true,(83309/500000)⟩⟩, .regular ⟨.polynomial 54,[161, 116, 20, 14, 160, 6, 103],⟨areaIndex (0,7,8),true,(212981/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[162, 115, 21, 134, 161, 6, 104],⟨areaIndex (0,8,9),true,(42953/100000)⟩⟩, .regular ⟨.polynomial 26,[152, 11, 120],⟨areaIndex (0,4,5),true,(64151/200000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 13, 129],⟨areaIndex (1,2,5),true,(351273/1000000)⟩⟩, .regular ⟨.polynomial 56,[15, 50, 27],⟨areaIndex (1,2,8),true,(161091/500000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 138, 79],⟨areaIndex (1,3,9),true,(83847/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 30, 124],⟨areaIndex (1,4,5),true,(206577/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(206577/500000)⟩, ⟨areaIndex (1,3,9),true,(83847/250000)⟩, ⟨areaIndex (1,2,8),true,(161091/500000)⟩,
   ⟨areaIndex (1,2,5),true,(351273/1000000)⟩, ⟨areaIndex (0,4,5),true,(64151/200000)⟩, ⟨areaIndex (0,8,9),true,(42953/100000)⟩,
   ⟨areaIndex (0,7,8),true,(212981/1000000)⟩, ⟨areaIndex (3,4,7),true,(83309/500000)⟩, ⟨areaIndex (3,6,8),true,(44043/250000)⟩,
   ⟨areaIndex (3,7,8),true,(205839/1000000)⟩, ⟨areaIndex (4,7,9),true,(11701/100000)⟩, ⟨areaIndex (1,7,9),true,(26087/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[136, 134, 7],⟨areaIndex (2,3,4),true,(176309/500000)⟩⟩, .regular ⟨.polynomial 58,[135, 132, 11],⟨areaIndex (2,4,9),true,(30301/100000)⟩⟩,
   .regular ⟨.polynomial 33,[130, 11, 125],⟨areaIndex (3,5,7),true,(391839/1000000)⟩⟩, .regular ⟨.polynomial 35,[128, 16, 126],⟨areaIndex (4,5,7),true,(150811/500000)⟩⟩,
   .regular ⟨.polynomial 36,[129, 16, 125],⟨areaIndex (4,5,9),true,(49979/125000)⟩⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 50] ⟨areaIndex (4,6,7),true,(5151/31250)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[124, 131, 22, 163, 172, 150, 23],⟨areaIndex (1,6,8),true,(105879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[123, 127, 161, 13, 177, 9, 158],⟨areaIndex (1,2,7),true,(122579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[123, 141, 25, 26, 151, 6, 3],⟨areaIndex (4,6,9),true,(180817/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[123, 39, 2, 27, 159, 8, 138],⟨areaIndex (3,4,6),true,(25399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[123, 0, 154, 158, 159, 10],⟨areaIndex (1,5,6),true,(164981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[43, 19, 4, 159, 36, 13],⟨areaIndex (1,2,6),true,(4729/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(4729/50000)⟩, ⟨areaIndex (1,5,6),true,(164981/1000000)⟩, ⟨areaIndex (3,4,6),true,(25399/125000)⟩,
   ⟨areaIndex (4,6,9),true,(180817/500000)⟩, ⟨areaIndex (1,2,7),true,(122579/1000000)⟩, ⟨areaIndex (1,6,8),true,(105879/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(5151/31250)⟩, ⟨areaIndex (4,5,9),true,(49979/125000)⟩, ⟨areaIndex (4,5,7),true,(150811/500000)⟩,
   ⟨areaIndex (3,5,7),true,(391839/1000000)⟩, ⟨areaIndex (2,4,9),true,(30301/100000)⟩, ⟨areaIndex (2,3,4),true,(176309/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[44, 20, 5, 160, 13, 152],⟨areaIndex (1,6,9),true,(7559/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[123, 138, 44, 27, 35, 9],⟨areaIndex (4,7,8),true,(116783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[123, 5, 1, 158, 181, 18, 40],⟨areaIndex (0,5,6),true,(179021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[124, 25, 26, 37, 48, 172, 20],⟨areaIndex (0,7,8),true,(228261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[66, 52, 158, 5, 156, 137, 136],⟨areaIndex (6,8,9),true,(46331/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[123, 0, 4, 10, 166, 145, 76],⟨areaIndex (3,5,6),true,(376011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,8, false⟩,[124, 1, 5, 11, 164, 99],⟨areaIndex (3,6,8),true,(187501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[124, 26, 153, 155, 22, 168, 19],⟨areaIndex (1,5,7),true,(440041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[125, 27, 154, 156, 153, 2, 146],⟨areaIndex (5,6,7),true,(171647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[124, 31, 152, 155, 49, 25, 47],⟨areaIndex (0,5,7),true,(45531/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[60, 145, 31, 150, 171, 2],⟨areaIndex (1,5,8),true,(623/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[60, 146, 9, 148, 27, 1],⟨areaIndex (0,5,8),true,(138147/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(138147/1000000)⟩, ⟨areaIndex (1,5,8),true,(623/3125)⟩, ⟨areaIndex (0,5,7),true,(45531/125000)⟩,
   ⟨areaIndex (5,6,7),true,(171647/1000000)⟩, ⟨areaIndex (1,5,7),true,(440041/1000000)⟩, ⟨areaIndex (3,6,8),true,(187501/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(376011/1000000)⟩, ⟨areaIndex (6,8,9),true,(46331/200000)⟩, ⟨areaIndex (0,7,8),true,(228261/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(179021/1000000)⟩, ⟨areaIndex (4,7,8),true,(116783/1000000)⟩, ⟨areaIndex (1,6,9),true,(7559/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[185, 9, 157],⟨areaIndex (0,2,5),true,(365021/1000000)⟩⟩, .regular ⟨.polynomial 41,[182, 1, 150],⟨areaIndex (0,4,5),true,(324147/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 180, 148],⟨areaIndex (0,5,9),true,(68781/125000)⟩⟩, .regular ⟨.polynomial 42,[19, 174, 163],⟨areaIndex (1,2,3),true,(308579/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 21, 58],⟨areaIndex (1,2,8),true,(80729/250000)⟩⟩, .regular ⟨.polynomial 44,[43, 6, 154],⟨areaIndex (1,4,5),true,(413797/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[174, 172, 24],⟨areaIndex (1,4,7),true,(21927/62500)⟩⟩, .regular ⟨.polynomial 59,[156, 17, 154],⟨areaIndex (4,5,7),true,(302783/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 25, 3, 180, 64],⟨areaIndex (1,2,6),true,(18949/200000)⟩⟩, .regular ⟨.polynomial 3,[182, 177, 181, 3, 146],⟨areaIndex (1,5,6),true,(165067/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 159, 48, 2, 144],⟨areaIndex (4,7,8),true,(23813/200000)⟩⟩, .regular ⟨.polynomial 10,[9, 156, 8, 160, 131],⟨areaIndex (0,5,8),true,(17831/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17831/125000)⟩, ⟨areaIndex (4,7,8),true,(23813/200000)⟩, ⟨areaIndex (1,5,6),true,(165067/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(18949/200000)⟩, ⟨areaIndex (4,5,7),true,(302783/1000000)⟩, ⟨areaIndex (1,4,7),true,(21927/62500)⟩,
   ⟨areaIndex (1,4,5),true,(413797/1000000)⟩, ⟨areaIndex (1,2,8),true,(80729/250000)⟩, ⟨areaIndex (1,2,3),true,(308579/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(68781/125000)⟩, ⟨areaIndex (0,4,5),true,(324147/1000000)⟩, ⟨areaIndex (0,2,5),true,(365021/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[69, 48, 193, 176, 152],⟨areaIndex (1,4,8),true,(121873/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 158, 177, 162, 145],⟨areaIndex (4,8,9),true,(213947/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[181, 158, 49, 0, 144],⟨areaIndex (4,7,9),true,(58513/500000)⟩⟩, .regular ⟨.polynomial 51,[36, 2, 162, 189, 167, 8, 149],⟨areaIndex (3,7,8),true,(105281/500000)⟩⟩,
   .regular ⟨.polynomial 53,[39, 162, 174, 99, 176, 35, 141],⟨areaIndex (3,4,7),true,(10589/62500)⟩⟩, .regular ⟨.polynomial 55,[209, 162, 15, 181, 208, 3, 151],⟨areaIndex (0,8,9),true,(110819/250000)⟩⟩,
   .regular ⟨.polynomial 61,[192, 25, 186, 123, 190, 4, 148],⟨areaIndex (3,4,6),true,(51721/250000)⟩⟩, .regular ⟨.polynomial 26,[200, 7, 168],⟨areaIndex (0,4,5),true,(41081/125000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 10, 177],⟨areaIndex (1,2,5),true,(88203/250000)⟩⟩, .regular ⟨.polynomial 56,[12, 38, 75],⟨areaIndex (1,2,8),true,(323081/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 23, 171],⟨areaIndex (1,4,5),true,(414233/1000000)⟩⟩, .regular ⟨.polynomial 30,[183, 181, 6],⟨areaIndex (2,3,4),true,(11107/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(11107/31250)⟩, ⟨areaIndex (1,4,5),true,(414233/1000000)⟩, ⟨areaIndex (1,2,8),true,(323081/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(88203/250000)⟩, ⟨areaIndex (0,4,5),true,(41081/125000)⟩, ⟨areaIndex (3,4,6),true,(51721/250000)⟩,
   ⟨areaIndex (0,8,9),true,(110819/250000)⟩, ⟨areaIndex (3,4,7),true,(10589/62500)⟩, ⟨areaIndex (3,7,8),true,(105281/500000)⟩,
   ⟨areaIndex (4,7,9),true,(58513/500000)⟩, ⟨areaIndex (4,8,9),true,(213947/1000000)⟩, ⟨areaIndex (1,4,8),true,(121873/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 58,[182, 179, 9],⟨areaIndex (2,4,9),true,(151513/500000)⟩⟩, .regular ⟨.polynomial 33,[177, 9, 172],⟨areaIndex (3,5,7),true,(198281/500000)⟩⟩,
   .regular ⟨.polynomial 35,[175, 15, 173],⟨areaIndex (4,5,7),true,(61013/200000)⟩⟩, .regular ⟨.polynomial 36,[176, 13, 172],⟨areaIndex (4,5,9),true,(399947/1000000)⟩⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 97] ⟨areaIndex (4,6,7),true,(166713/1000000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[171, 178, 17, 210, 219, 197, 19],⟨areaIndex (1,6,8),true,(21213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[170, 174, 208, 38, 224, 8, 205],⟨areaIndex (1,2,7),true,(24539/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[170, 188, 21, 22, 198, 6, 3],⟨areaIndex (4,6,9),true,(90431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[169, 13, 200, 204, 205, 9],⟨areaIndex (1,5,6),true,(82563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[89, 38, 3, 205, 29, 11],⟨areaIndex (1,2,6),true,(47427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[90, 39, 4, 206, 59, 198],⟨areaIndex (1,6,9),true,(75637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[169, 184, 36, 22, 28, 8],⟨areaIndex (4,7,8),true,(14971/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(14971/125000)⟩, ⟨areaIndex (1,6,9),true,(75637/500000)⟩, ⟨areaIndex (1,2,6),true,(47427/500000)⟩,
   ⟨areaIndex (1,5,6),true,(82563/500000)⟩, ⟨areaIndex (4,6,9),true,(90431/250000)⟩, ⟨areaIndex (1,2,7),true,(24539/200000)⟩,
   ⟨areaIndex (1,6,8),true,(21213/200000)⟩, ⟨areaIndex (4,6,7),true,(166713/1000000)⟩, ⟨areaIndex (4,5,9),true,(399947/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61013/200000)⟩, ⟨areaIndex (3,5,7),true,(198281/500000)⟩, ⟨areaIndex (2,4,9),true,(151513/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[169, 4, 1, 204, 227, 16, 33],⟨areaIndex (0,5,6),true,(46113/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[170, 22, 72, 30, 94, 218, 19],⟨areaIndex (0,7,8),true,(238937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[112, 41, 204, 5, 202, 183, 182],⟨areaIndex (6,8,9),true,(234397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[169, 0, 4, 9, 212, 191, 122],⟨areaIndex (3,5,6),true,(378791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,8, false⟩,[170, 1, 5, 10, 210, 145],⟨areaIndex (3,6,8),true,(37857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[170, 24, 199, 201, 20, 214, 18],⟨areaIndex (1,5,7),true,(88249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[171, 25, 200, 202, 199, 2, 192],⟨areaIndex (5,6,7),true,(172113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[170, 28, 198, 201, 42, 23, 40],⟨areaIndex (0,5,7),true,(378187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[106, 191, 28, 196, 217, 2],⟨areaIndex (1,5,8),true,(3991/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[165, 190, 31, 194, 25, 42],⟨areaIndex (0,5,8),true,(71691/500000)⟩⟩,
   .regular ⟨.polynomial 40,[231, 9, 203],⟨areaIndex (0,2,5),true,(92613/250000)⟩⟩, .regular ⟨.polynomial 41,[228, 1, 196],⟨areaIndex (0,4,5),true,(164691/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(164691/500000)⟩, ⟨areaIndex (0,2,5),true,(92613/250000)⟩, ⟨areaIndex (0,5,8),true,(71691/500000)⟩,
   ⟨areaIndex (1,5,8),true,(3991/20000)⟩, ⟨areaIndex (0,5,7),true,(378187/1000000)⟩, ⟨areaIndex (5,6,7),true,(172113/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(88249/200000)⟩, ⟨areaIndex (3,6,8),true,(37857/200000)⟩, ⟨areaIndex (3,5,6),true,(378791/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(234397/1000000)⟩, ⟨areaIndex (0,7,8),true,(238937/1000000)⟩, ⟨areaIndex (0,5,6),true,(46113/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[4, 226, 194],⟨areaIndex (0,5,9),true,(564187/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 220, 209],⟨areaIndex (1,2,3),true,(61739/200000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 20, 104],⟨areaIndex (1,2,8),true,(20211/62500)⟩⟩, .regular ⟨.polynomial 44,[38, 6, 200],⟨areaIndex (1,4,5),true,(414423/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[220, 218, 23],⟨areaIndex (1,4,7),true,(352713/1000000)⟩⟩, .regular ⟨.polynomial 59,[202, 17, 200],⟨areaIndex (4,5,7),true,(38221/125000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 24, 3, 226, 110],⟨areaIndex (1,2,6),true,(18983/200000)⟩⟩, .regular ⟨.polynomial 3,[228, 223, 227, 3, 192],⟨areaIndex (1,5,6),true,(165151/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 205, 43, 2, 190],⟨areaIndex (4,7,8),true,(15027/125000)⟩⟩, .regular ⟨.polynomial 10,[9, 202, 8, 206, 177],⟨areaIndex (0,5,8),true,(9111/62500)⟩⟩,
   .regular ⟨.polynomial 11,[115, 44, 239, 222, 198],⟨areaIndex (1,4,8),true,(121891/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 204, 223, 208, 191],⟨areaIndex (4,8,9),true,(213951/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(213951/1000000)⟩, ⟨areaIndex (1,4,8),true,(121891/1000000)⟩, ⟨areaIndex (0,5,8),true,(9111/62500)⟩,
   ⟨areaIndex (4,7,8),true,(15027/125000)⟩, ⟨areaIndex (1,5,6),true,(165151/1000000)⟩, ⟨areaIndex (1,2,6),true,(18983/200000)⟩,
   ⟨areaIndex (4,5,7),true,(38221/125000)⟩, ⟨areaIndex (1,4,7),true,(352713/1000000)⟩, ⟨areaIndex (1,4,5),true,(414423/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(20211/62500)⟩, ⟨areaIndex (1,2,3),true,(61739/200000)⟩, ⟨areaIndex (0,5,9),true,(564187/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[227, 204, 95, 0, 190],⟨areaIndex (4,7,9),true,(117027/1000000)⟩⟩, .regular ⟨.polynomial 51,[35, 2, 208, 235, 213, 8, 195],⟨areaIndex (3,7,8),true,(105931/500000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 208, 220, 145, 222, 34, 187],⟨areaIndex (3,4,7),true,(169823/1000000)⟩⟩, .regular ⟨.polynomial 55,[255, 208, 15, 227, 254, 3, 197],⟨areaIndex (0,8,9),true,(44951/100000)⟩⟩,
   .regular ⟨.polynomial 61,[238, 25, 232, 169, 236, 4, 194],⟨areaIndex (3,4,6),true,(104283/500000)⟩⟩, .regular ⟨.polynomial 26,[246, 7, 214],⟨areaIndex (0,4,5),true,(5184/15625)⟩⟩,
   .regular ⟨.polynomial 28,[11, 10, 223],⟨areaIndex (1,2,5),true,(176533/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 37, 121],⟨areaIndex (1,2,8),true,(323437/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 23, 217],⟨areaIndex (1,4,5),true,(414441/1000000)⟩⟩, .regular ⟨.polynomial 30,[229, 227, 6],⟨areaIndex (2,3,4),true,(355823/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[228, 225, 9],⟨areaIndex (2,4,9),true,(303027/1000000)⟩⟩, .regular ⟨.polynomial 33,[223, 9, 218],⟨areaIndex (3,5,7),true,(198931/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(198931/500000)⟩, ⟨areaIndex (2,4,9),true,(303027/1000000)⟩, ⟨areaIndex (2,3,4),true,(355823/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(414441/1000000)⟩, ⟨areaIndex (1,2,8),true,(323437/1000000)⟩, ⟨areaIndex (1,2,5),true,(176533/500000)⟩,
   ⟨areaIndex (0,4,5),true,(5184/15625)⟩, ⟨areaIndex (3,4,6),true,(104283/500000)⟩, ⟨areaIndex (0,8,9),true,(44951/100000)⟩,
   ⟨areaIndex (3,4,7),true,(169823/1000000)⟩, ⟨areaIndex (3,7,8),true,(105931/500000)⟩, ⟨areaIndex (4,7,9),true,(117027/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[221, 15, 219],⟨areaIndex (4,5,7),true,(38277/125000)⟩⟩, .regular ⟨.polynomial 36,[222, 13, 218],⟨areaIndex (4,5,9),true,(399951/1000000)⟩⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 143] ⟨areaIndex (4,6,7),true,(83671/500000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[217, 224, 17, 256, 265, 243, 19],⟨areaIndex (1,6,8),true,(663/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[216, 220, 254, 38, 270, 8, 251],⟨areaIndex (1,2,7),true,(122741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[216, 234, 21, 22, 244, 6, 3],⟨areaIndex (4,6,9),true,(361747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[215, 13, 246, 250, 251, 9],⟨areaIndex (1,5,6),true,(165153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[135, 38, 3, 251, 29, 11],⟨areaIndex (1,2,6),true,(9493/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[136, 39, 4, 252, 105, 244],⟨areaIndex (1,6,9),true,(75641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[215, 230, 36, 22, 28, 8],⟨areaIndex (4,7,8),true,(120319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[215, 4, 1, 250, 273, 16, 33],⟨areaIndex (0,5,6),true,(7461/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[216, 22, 118, 30, 140, 264, 19],⟨areaIndex (0,7,8),true,(6057/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6057/25000)⟩, ⟨areaIndex (0,5,6),true,(7461/40000)⟩, ⟨areaIndex (4,7,8),true,(120319/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(75641/500000)⟩, ⟨areaIndex (1,2,6),true,(9493/100000)⟩, ⟨areaIndex (1,5,6),true,(165153/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(361747/1000000)⟩, ⟨areaIndex (1,2,7),true,(122741/1000000)⟩, ⟨areaIndex (1,6,8),true,(663/6250)⟩,
   ⟨areaIndex (4,6,7),true,(83671/500000)⟩, ⟨areaIndex (4,5,9),true,(399951/1000000)⟩, ⟨areaIndex (4,5,7),true,(38277/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[158, 41, 250, 5, 248, 229, 228],⟨areaIndex (6,8,9),true,(234781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,8, false⟩,[215, 0, 4, 9, 255, 190],⟨areaIndex (3,6,8),true,(18953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[215, 23, 244, 246, 19, 259, 17],⟨areaIndex (1,5,7),true,(55181/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[214, 26, 242, 245, 40, 21, 38],⟨areaIndex (0,5,7),true,(76771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[150, 235, 26, 240, 261, 1],⟨areaIndex (1,5,8),true,(99791/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[209, 234, 29, 238, 23, 40],⟨areaIndex (0,5,8),true,(73083/500000)⟩⟩,
   .regular ⟨.polynomial 40,[275, 7, 247],⟨areaIndex (0,2,5),true,(14901/40000)⟩⟩, .regular ⟨.polynomial 41,[272, 1, 240],⟨areaIndex (0,4,5),true,(166083/500000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 270, 238],⟨areaIndex (0,5,9),true,(113971/200000)⟩⟩, .regular ⟨.polynomial 42,[16, 264, 253],⟨areaIndex (1,2,3),true,(308741/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 18, 148],⟨areaIndex (1,2,8),true,(323467/1000000)⟩⟩, .regular ⟨.polynomial 44,[36, 6, 244],⟨areaIndex (1,4,5),true,(414473/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(414473/1000000)⟩, ⟨areaIndex (1,2,8),true,(323467/1000000)⟩, ⟨areaIndex (1,2,3),true,(308741/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(113971/200000)⟩, ⟨areaIndex (0,4,5),true,(166083/500000)⟩, ⟨areaIndex (0,2,5),true,(14901/40000)⟩,
   ⟨areaIndex (0,5,8),true,(73083/500000)⟩, ⟨areaIndex (1,5,8),true,(99791/500000)⟩, ⟨areaIndex (0,5,7),true,(76771/200000)⟩,
   ⟨areaIndex (1,5,7),true,(55181/125000)⟩, ⟨areaIndex (3,6,8),true,(18953/100000)⟩, ⟨areaIndex (6,8,9),true,(234781/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[264, 262, 21],⟨areaIndex (1,4,7),true,(176671/500000)⟩⟩, .regular ⟨.polynomial 59,[246, 15, 244],⟨areaIndex (4,5,7),true,(306319/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 22, 3, 270, 154],⟨areaIndex (1,2,6),true,(47471/500000)⟩⟩, .regular ⟨.polynomial 3,[272, 267, 271, 3, 236],⟨areaIndex (1,5,6),true,(82579/500000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 249, 41, 2, 234],⟨areaIndex (4,7,8),true,(120441/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 246, 8, 250, 221],⟨areaIndex (0,5,8),true,(73577/500000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 43, 249, 276, 254, 5, 236],⟨areaIndex (3,7,8),true,(106117/500000)⟩⟩, .regular ⟨.polynomial 53,[33, 249, 261, 186, 263, 29, 228],⟨areaIndex (3,4,7),true,(84939/500000)⟩⟩,
   .regular ⟨.polynomial 26,[285, 2, 253],⟨areaIndex (0,4,5),true,(166577/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 5, 262],⟨areaIndex (1,2,5),true,(3531/10000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 30, 160],⟨areaIndex (1,2,8),true,(323479/1000000)⟩⟩, .regular ⟨.polynomial 35,[256, 6, 254],⟨areaIndex (4,5,7),true,(306441/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(306441/1000000)⟩, ⟨areaIndex (1,2,8),true,(323479/1000000)⟩, ⟨areaIndex (1,2,5),true,(3531/10000)⟩,
   ⟨areaIndex (0,4,5),true,(166577/500000)⟩, ⟨areaIndex (3,4,7),true,(84939/500000)⟩, ⟨areaIndex (3,7,8),true,(106117/500000)⟩,
   ⟨areaIndex (0,5,8),true,(73577/500000)⟩, ⟨areaIndex (4,7,8),true,(120441/1000000)⟩, ⟨areaIndex (1,5,6),true,(82579/500000)⟩,
   ⟨areaIndex (1,2,6),true,(47471/500000)⟩, ⟨areaIndex (4,5,7),true,(306319/1000000)⟩, ⟨areaIndex (1,4,7),true,(176671/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 177] ⟨areaIndex (4,6,7),true,(33493/200000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[251, 258, 7, 290, 299, 277, 9],⟨areaIndex (1,6,8),true,(106081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[250, 254, 288, 26, 304, 3, 285],⟨areaIndex (1,2,7),true,(61373/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[250, 268, 11, 12, 278, 40, 37],⟨areaIndex (4,6,9),true,(1447/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[168, 26, 2, 284, 18, 5],⟨areaIndex (1,2,6),true,(2967/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[247, 262, 24, 54, 16, 5],⟨areaIndex (4,7,8),true,(60233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[247, 2, 33, 282, 305, 9, 21],⟨areaIndex (0,5,6),true,(37477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[244, 11, 273, 275, 9, 288, 19],⟨areaIndex (1,5,7),true,(110369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[243, 55, 271, 274, 25, 11, 23],⟨areaIndex (0,5,7),true,(38619/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[179, 264, 14, 269, 290, 1],⟨areaIndex (1,5,8),true,(199587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[238, 263, 58, 267, 13, 25],⟨areaIndex (0,5,8),true,(36829/250000)⟩⟩, .regular ⟨.polynomial 40,[304, 4, 276],⟨areaIndex (0,2,5),true,(74677/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(74677/200000)⟩, ⟨areaIndex (0,5,8),true,(36829/250000)⟩, ⟨areaIndex (1,5,8),true,(199587/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(38619/100000)⟩, ⟨areaIndex (1,5,7),true,(110369/250000)⟩, ⟨areaIndex (0,5,6),true,(37477/200000)⟩,
   ⟨areaIndex (4,7,8),true,(60233/500000)⟩, ⟨areaIndex (1,2,6),true,(2967/31250)⟩, ⟨areaIndex (4,6,9),true,(1447/4000)⟩,
   ⟨areaIndex (1,2,7),true,(61373/500000)⟩, ⟨areaIndex (1,6,8),true,(106081/1000000)⟩, ⟨areaIndex (4,6,7),true,(33493/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[301, 1, 269],⟨areaIndex (0,4,5),true,(83329/250000)⟩⟩, .regular ⟨.polynomial 0,[4, 299, 267],⟨areaIndex (0,5,9),true,(57219/100000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 293, 282],⟨areaIndex (1,2,3),true,(154373/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 13, 177],⟨areaIndex (1,2,8),true,(161741/500000)⟩⟩,
   .regular ⟨.polynomial 45,[292, 290, 15],⟨areaIndex (1,4,7),true,(70693/200000)⟩⟩, .regular ⟨.polynomial 59,[274, 11, 272],⟨areaIndex (4,5,7),true,(153233/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 16, 2, 298, 182],⟨areaIndex (1,2,6),true,(18989/200000)⟩⟩, .regular ⟨.polynomial 60,[2, 276, 68, 1, 261],⟨areaIndex (4,7,8),true,(120491/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 273, 6, 277, 248],⟨areaIndex (0,5,8),true,(147723/1000000)⟩⟩, .regular ⟨.polynomial 26,[310, 0, 278],⟨areaIndex (0,4,5),true,(333723/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[279, 2, 277],⟨areaIndex (4,5,7),true,(306491/1000000)⟩⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 200] ⟨areaIndex (4,6,7),true,(41873/250000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(41873/250000)⟩, ⟨areaIndex (4,5,7),true,(306491/1000000)⟩, ⟨areaIndex (0,4,5),true,(333723/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(147723/1000000)⟩, ⟨areaIndex (4,7,8),true,(120491/1000000)⟩, ⟨areaIndex (1,2,6),true,(18989/200000)⟩,
   ⟨areaIndex (4,5,7),true,(153233/500000)⟩, ⟨areaIndex (1,4,7),true,(70693/200000)⟩, ⟨areaIndex (1,2,8),true,(161741/500000)⟩,
   ⟨areaIndex (1,2,3),true,(154373/500000)⟩, ⟨areaIndex (0,5,9),true,(57219/100000)⟩, ⟨areaIndex (0,4,5),true,(83329/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[271, 289, 32, 5, 299, 61, 58],⟨areaIndex (4,6,9),true,(361751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[267, 282, 15, 74, 8, 2],⟨areaIndex (4,7,8),true,(7531/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[267, 1, 53, 302, 325, 4, 12],⟨areaIndex (0,5,6),true,(9387/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[262, 74, 290, 293, 15, 5, 13],⟨areaIndex (0,5,7),true,(193577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[256, 281, 76, 285, 6, 14],⟨areaIndex (0,5,8),true,(147789/1000000)⟩⟩, .regular ⟨.polynomial 40,[322, 2, 294],⟨areaIndex (0,2,5),true,(18687/50000)⟩⟩,
   .regular ⟨.polynomial 41,[319, 1, 287],⟨areaIndex (0,4,5),true,(333789/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 317, 285],⟨areaIndex (0,5,9),true,(286577/500000)⟩⟩,
   .regular ⟨.polynomial 45,[308, 306, 8],⟨areaIndex (1,4,7),true,(88373/250000)⟩⟩, .regular ⟨.polynomial 59,[290, 7, 288],⟨areaIndex (4,5,7),true,(4789/15625)⟩⟩,
   .regular ⟨.polynomial 60,[1, 291, 83, 0, 276],⟨areaIndex (4,7,8),true,(60251/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 288, 3, 292, 263],⟨areaIndex (0,5,8),true,(147957/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(147957/1000000)⟩, ⟨areaIndex (4,7,8),true,(60251/500000)⟩, ⟨areaIndex (4,5,7),true,(4789/15625)⟩,
   ⟨areaIndex (1,4,7),true,(88373/250000)⟩, ⟨areaIndex (0,5,9),true,(286577/500000)⟩, ⟨areaIndex (0,4,5),true,(333789/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18687/50000)⟩, ⟨areaIndex (0,5,8),true,(147789/1000000)⟩, ⟨areaIndex (0,5,7),true,(193577/500000)⟩,
   ⟨areaIndex (0,5,6),true,(9387/50000)⟩, ⟨areaIndex (4,7,8),true,(7531/62500)⟩, ⟨areaIndex (4,6,9),true,(361751/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[325, 0, 293],⟨areaIndex (0,4,5),true,(333957/1000000)⟩⟩, .regular ⟨.polynomial 35,[294, 2, 292],⟨areaIndex (4,5,7),true,(153251/500000)⟩⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 215] ⟨areaIndex (4,6,7),true,(83749/500000)⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[281, 296, 29, 88, 6, 1],⟨areaIndex (4,7,8),true,(120503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[281, 15, 67, 316, 339, 3, 8],⟨areaIndex (0,5,6),true,(93943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[276, 88, 304, 307, 11, 4, 9],⟨areaIndex (0,5,7),true,(12111/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[270, 295, 90, 299, 5, 10],⟨areaIndex (0,5,8),true,(29597/200000)⟩⟩, .regular ⟨.polynomial 40,[336, 2, 308],⟨areaIndex (0,2,5),true,(186943/500000)⟩⟩,
   .regular ⟨.polynomial 41,[333, 1, 301],⟨areaIndex (0,4,5),true,(66797/200000)⟩⟩, .regular ⟨.polynomial 0,[3, 331, 299],⟨areaIndex (0,5,9),true,(35847/62500)⟩⟩,
   .regular ⟨.polynomial 45,[322, 320, 7],⟨areaIndex (1,4,7),true,(176749/500000)⟩⟩, .regular ⟨.polynomial 59,[304, 7, 302],⟨areaIndex (4,5,7),true,(306503/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(306503/1000000)⟩, ⟨areaIndex (1,4,7),true,(176749/500000)⟩, ⟨areaIndex (0,5,9),true,(35847/62500)⟩,
   ⟨areaIndex (0,4,5),true,(66797/200000)⟩, ⟨areaIndex (0,2,5),true,(186943/500000)⟩, ⟨areaIndex (0,5,8),true,(29597/200000)⟩,
   ⟨areaIndex (0,5,7),true,(12111/31250)⟩, ⟨areaIndex (0,5,6),true,(93943/500000)⟩, ⟨areaIndex (4,7,8),true,(120503/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(83749/500000)⟩, ⟨areaIndex (4,5,7),true,(153251/500000)⟩, ⟨areaIndex (0,4,5),true,(333957/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 60,[1, 305, 97, 0, 290],⟨areaIndex (4,7,8),true,(15063/125000)⟩⟩, .regular ⟨.polynomial 10,[4, 302, 3, 306, 277],⟨areaIndex (0,5,8),true,(74027/500000)⟩⟩,
   .regular ⟨.polynomial 26,[339, 0, 307],⟨areaIndex (0,4,5),true,(167027/500000)⟩⟩, .regular ⟨.polynomial 35,[308, 2, 306],⟨areaIndex (4,5,7),true,(38313/125000)⟩⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 229] ⟨areaIndex (4,6,7),true,(67/400)⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[294, 28, 80, 329, 352, 2, 7],⟨areaIndex (0,5,6),true,(187947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[289, 101, 317, 320, 10, 3, 8],⟨areaIndex (0,5,7),true,(96929/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[283, 308, 103, 312, 4, 9],⟨areaIndex (0,5,8),true,(74033/500000)⟩⟩,
   .regular ⟨.polynomial 40,[349, 2, 321],⟨areaIndex (0,2,5),true,(373947/1000000)⟩⟩, .regular ⟨.polynomial 41,[346, 1, 314],⟨areaIndex (0,4,5),true,(167033/500000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 344, 312],⟨areaIndex (0,5,9),true,(143429/250000)⟩⟩, .regular ⟨.polynomial 45,[335, 333, 6],⟨areaIndex (1,4,7),true,(707/2000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(707/2000)⟩, ⟨areaIndex (0,5,9),true,(143429/250000)⟩, ⟨areaIndex (0,4,5),true,(167033/500000)⟩,
   ⟨areaIndex (0,2,5),true,(373947/1000000)⟩, ⟨areaIndex (0,5,8),true,(74033/500000)⟩, ⟨areaIndex (0,5,7),true,(96929/250000)⟩,
   ⟨areaIndex (0,5,6),true,(187947/1000000)⟩, ⟨areaIndex (4,6,7),true,(67/400)⟩, ⟨areaIndex (4,5,7),true,(38313/125000)⟩,
   ⟨areaIndex (0,4,5),true,(167027/500000)⟩, ⟨areaIndex (0,5,8),true,(74027/500000)⟩, ⟨areaIndex (4,7,8),true,(15063/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 60,[0, 317, 109, 8, 302],⟨areaIndex (4,7,8),true,(24101/200000)⟩⟩, .regular ⟨.polynomial 10,[3, 314, 2, 318, 289],⟨areaIndex (0,5,8),true,(74047/500000)⟩⟩,
   .regular ⟨.polynomial 26,[351, 0, 319],⟨areaIndex (0,4,5),true,(167047/500000)⟩⟩, .regular ⟨.polynomial 35,[320, 2, 318],⟨areaIndex (4,5,7),true,(61301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[299, 111, 327, 330, 7, 1, 5],⟨areaIndex (0,5,7),true,(48473/125000)⟩⟩, .regular ⟨.polynomial 0,[0, 351, 319],⟨areaIndex (0,5,9),true,(71723/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(71723/125000)⟩, ⟨areaIndex (0,5,7),true,(48473/125000)⟩, ⟨areaIndex (4,5,7),true,(61301/200000)⟩,
   ⟨areaIndex (0,4,5),true,(167047/500000)⟩, ⟨areaIndex (0,5,8),true,(74047/500000)⟩, ⟨areaIndex (4,7,8),true,(24101/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(71723/125000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(199587/1000000)⟩, ⟨areaIndex (1,6,9),true,(75641/500000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(303027/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(61301/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(399951/1000000)⟩, ⟨areaIndex (4,6,9),true,(361751/1000000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmStage1
