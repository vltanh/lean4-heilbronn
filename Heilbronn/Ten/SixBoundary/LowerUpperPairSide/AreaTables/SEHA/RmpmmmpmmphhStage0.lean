module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((5677/16000),(294881/500000)), ((21139/200000),(201211/500000)), ((557907/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(678767/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9622/15625),(881851/1000000)), ((288927/1000000),(683183/1000000)), ((150967/500000),(308079/500000)), ((179831/500000),(748769/1000000)), ((359433/500000),(1)), ((119863/1000000),(475941/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406641231/500000000)⟩, ⟨areaIndex (3,4,9),false,(100826093913/200000000000)⟩, ⟨areaIndex (2,3,5),false,(948114649/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(73985733/125000000)⟩, ⟨areaIndex (1,5,9),false,(188921916799/200000000000)⟩, ⟨areaIndex (1,4,7),false,(34660830769/50000000000)⟩,
   ⟨areaIndex (1,4,5),false,(678767/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(10323/16000)⟩,
   ⟨areaIndex (0,3,5),false,(10323/16000)⟩, ⟨areaIndex (0,3,4),false,(218603358153/400000000000)⟩, ⟨areaIndex (0,2,5),false,(9100519371/16000000000)⟩,
   ⟨areaIndex (0,1,9),false,(115546337881/200000000000)⟩, ⟨areaIndex (0,1,8),false,(8547489787/20000000000)⟩, ⟨areaIndex (0,1,4),false,(56539977989/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(179356387609/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(41165358509/200000000000)⟩,
   ⟨areaIndex (4,5,7),true,(24886292167/200000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13983543533/50000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(69386617/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(339609916963/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(3597708017/7812500000)⟩,
   ⟨areaIndex (0,2,3),true,(989971593779/2000000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(152547284083/400000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406641231/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100826093913/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948114649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (73985733/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188921916799/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (34660830769/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (678767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (10323/16000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (10323/16000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (218603358153/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (9100519371/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (115546337881/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (8547489787/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (56539977989/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (179356387609/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (41165358509/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (24886292167/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13983543533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (69386617/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (339609916963/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3597708017/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (989971593779/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (152547284083/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,3,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,6,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 3 4 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 1 2 3 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 1 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 8 1 3 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 9 1 4 5 6

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 9 1 5 6 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 3 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 6 3 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 3 1 5 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 3 4 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 4 1 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 7 0 1 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 7 2 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 1 3 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 0 1 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 0 1 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 0 2 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 9 0 4 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 9 1 2 3 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 6 9 0 1 3 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 0 2 3 4

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 8 9 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,6,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,3,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,3,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,3,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,4,5,6)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,4,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,5,6,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,5,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (4,6,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,8)]), ((1),[(6,8,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,5,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,3) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,4,5) 6

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,4,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,4,9) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (1,5,7) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,5,8) 6

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (3,5,6) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (3,5,9) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,8,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨1,5,6,8,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 1 4 3 5 6 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 1 6 0 3 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 3 1 4 7 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,5,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 73, 59],⟨areaIndex (1,6,9),false,(97933/250000)⟩⟩, .regular ⟨.polynomial 1,[13, 67, 63],⟨areaIndex (3,5,8),false,(114797/250000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 50, 32],⟨areaIndex (1,3,8),false,(53433/100000)⟩⟩, .regular ⟨.polynomial 3,[7, 48, 22],⟨areaIndex (1,8,9),false,(57261/100000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 44, 40],⟨areaIndex (3,5,7),false,(115223/200000)⟩⟩, .regular ⟨.polynomial 5,[79, 64, 78, 68, 20],⟨areaIndex (0,4,6),true,(4979/50000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 53, 59, 55, 12],⟨areaIndex (1,3,6),true,(142621/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 47, 59, 48, 17],⟨areaIndex (3,5,7),true,(93/500)⟩⟩,
   .regular ⟨.polynomial 8,[49, 37, 47, 40, 11],⟨areaIndex (3,5,9),true,(170873/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 28, 54, 0, 13],⟨areaIndex (3,5,8),true,(10579/62500)⟩⟩,
   .regular ⟨.polynomial 10,[56, 29, 55, 30, 14],⟨areaIndex (5,7,8),true,(19159/200000)⟩⟩, .regular ⟨.polynomial 11,[63, 31, 57, 37, 6],⟨areaIndex (1,7,9),true,(63521/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(63521/500000)⟩, ⟨areaIndex (5,7,8),true,(19159/200000)⟩, ⟨areaIndex (3,5,8),true,(10579/62500)⟩,
   ⟨areaIndex (3,5,9),true,(170873/500000)⟩, ⟨areaIndex (3,5,7),true,(93/500)⟩, ⟨areaIndex (1,3,6),true,(142621/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(4979/50000)⟩, ⟨areaIndex (3,5,7),false,(115223/200000)⟩, ⟨areaIndex (1,8,9),false,(57261/100000)⟩,
   ⟨areaIndex (1,3,8),false,(53433/100000)⟩, ⟨areaIndex (3,5,8),false,(114797/250000)⟩, ⟨areaIndex (1,6,9),false,(97933/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 33, 0, 36, 17],⟨areaIndex (5,7,9),true,(28977/250000)⟩⟩, .regular ⟨.polynomial 13,[84, 3, 79, 58, 10],⟨areaIndex (0,5,8),true,(6847/50000)⟩⟩,
   .regular ⟨.polynomial 14,[84, 48, 75, 69, 18],⟨areaIndex (0,2,9),true,(109873/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 0, 36, 84, 41, 83, 16],⟨areaIndex (0,2,7),true,(98267/500000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 82, 53, 91, 64, 85, 29],⟨areaIndex (1,2,8),true,(3072/15625)⟩⟩, .regular ⟨.polynomial 17,[62, 82, 36, 92, 61, 83, 29],⟨areaIndex (1,8,9),true,(34457/125000)⟩⟩,
   .regular ⟨.polynomial 17,[63, 83, 37, 93, 62, 84, 14],⟨areaIndex (0,3,5),true,(62119/200000)⟩⟩, .regular ⟨.polynomial 18,[54, 84, 38, 88, 53, 85, 31],⟨areaIndex (2,8,9),true,(151781/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[78, 6, 61, 91, 76, 86, 27],⟨areaIndex (0,2,8),true,(130169/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 92, 67, 87, 73, 7, 28],⟨areaIndex (0,7,8),true,(130453/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 93, 66, 88, 73, 8, 29],⟨areaIndex (0,8,9),true,(200061/1000000)⟩⟩, .regular ⟨.polynomial 22,[73, 82, 70, 86, 72, 84, 38],⟨areaIndex (4,5,6),true,(723/5000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(723/5000)⟩, ⟨areaIndex (0,8,9),true,(200061/1000000)⟩, ⟨areaIndex (0,7,8),true,(130453/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(130169/500000)⟩, ⟨areaIndex (2,8,9),true,(151781/1000000)⟩, ⟨areaIndex (0,3,5),true,(62119/200000)⟩,
   ⟨areaIndex (1,8,9),true,(34457/125000)⟩, ⟨areaIndex (1,2,8),true,(3072/15625)⟩, ⟨areaIndex (0,2,7),true,(98267/500000)⟩,
   ⟨areaIndex (0,2,9),true,(109873/1000000)⟩, ⟨areaIndex (0,5,8),true,(6847/50000)⟩, ⟨areaIndex (5,7,9),true,(28977/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[71, 1, 67, 85, 69, 83, 39],⟨areaIndex (5,6,8),true,(30507/250000)⟩⟩, .regular ⟨.polynomial 24,[6, 73, 15, 99, 91, 75, 33],⟨areaIndex (0,5,8),true,(141767/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[45, 19, 51, 73, 17, 69, 25],⟨areaIndex (3,5,8),true,(45307/250000)⟩⟩, .regular ⟨.polynomial 25,[46, 20, 52, 74, 18, 70, 25],⟨areaIndex (1,6,9),true,(30921/200000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 67, 15, 86, 72, 68, 30],⟨areaIndex (1,7,9),true,(10641/62500)⟩⟩, .regular ⟨.polynomial 27,[53, 68, 50, 70, 52, 69, 32],⟨areaIndex (5,7,9),true,(20117/125000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 59, 49, 84, 12, 62, 34],⟨areaIndex (3,4,8),true,(143701/1000000)⟩⟩, .regular ⟨.polynomial 29,[102, 57, 8, 83, 101, 58, 27],⟨areaIndex (0,3,7),true,(123119/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[73, 53, 66, 63, 71, 56, 32],⟨areaIndex (2,4,7),true,(31373/250000)⟩⟩, .regular ⟨.polynomial 31,[108, 52, 99, 77, 104, 24, 44],⟨areaIndex (1,3,8),true,(30279/100000)⟩⟩,
   .regular ⟨.polynomial 31,[109, 53, 100, 78, 105, 25, 31],⟨areaIndex (0,5,9),true,(365609/1000000)⟩⟩, .regular ⟨.polynomial 32,[109, 54, 83, 0, 106, 58, 39],⟨areaIndex (0,4,8),true,(3883/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(3883/31250)⟩, ⟨areaIndex (0,5,9),true,(365609/1000000)⟩, ⟨areaIndex (1,3,8),true,(30279/100000)⟩,
   ⟨areaIndex (2,4,7),true,(31373/250000)⟩, ⟨areaIndex (0,3,7),true,(123119/1000000)⟩, ⟨areaIndex (3,4,8),true,(143701/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(20117/125000)⟩, ⟨areaIndex (1,7,9),true,(10641/62500)⟩, ⟨areaIndex (1,6,9),true,(30921/200000)⟩,
   ⟨areaIndex (3,5,8),true,(45307/250000)⟩, ⟨areaIndex (0,5,8),true,(141767/1000000)⟩, ⟨areaIndex (5,6,8),true,(30507/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[108, 55, 14, 80, 107, 6, 47],⟨areaIndex (1,7,8),true,(62533/250000)⟩⟩, .regular ⟨.polynomial 34,[21, 56, 15, 71, 16, 7, 48],⟨areaIndex (2,7,8),true,(1871/12500)⟩⟩,
   .regular ⟨.polynomial 35,[102, 57, 16, 61, 2, 8, 49],⟨areaIndex (4,7,8),true,(112827/1000000)⟩⟩, .regular ⟨.polynomial 36,[97, 9, 79, 83, 91, 73, 39],⟨areaIndex (1,2,7),true,(166473/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 99, 106, 12, 111, 68, 58],⟨areaIndex (6,8,9),true,(10487/62500)⟩⟩, .regular ⟨.polynomial 38,[110, 62, 108, 74, 109, 67, 44],⟨areaIndex (0,7,9),true,(193969/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[74, 75, 80, 68, 83, 63, 45],⟨areaIndex (5,7,9),true,(23171/125000)⟩⟩, .regular ⟨.polynomial 40,[85, 62, 75, 23, 81, 68, 45],⟨areaIndex (4,8,9),true,(15783/100000)⟩⟩,
   .regular ⟨.polynomial 41,[117, 103, 16],⟨areaIndex (0,1,9),true,(68121/200000)⟩⟩, .regular ⟨.polynomial 42,[111, 19, 18],⟨areaIndex (0,3,5),true,(83199/200000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 4, 72],⟨areaIndex (0,3,9),true,(51261/125000)⟩⟩, .regular ⟨.polynomial 44,[7, 99, 87],⟨areaIndex (1,2,3),true,(352473/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(352473/1000000)⟩, ⟨areaIndex (0,3,9),true,(51261/125000)⟩, ⟨areaIndex (0,3,5),true,(83199/200000)⟩,
   ⟨areaIndex (0,1,9),true,(68121/200000)⟩, ⟨areaIndex (4,8,9),true,(15783/100000)⟩, ⟨areaIndex (5,7,9),true,(23171/125000)⟩,
   ⟨areaIndex (0,7,9),true,(193969/1000000)⟩, ⟨areaIndex (6,8,9),true,(10487/62500)⟩, ⟨areaIndex (1,2,7),true,(166473/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(112827/1000000)⟩, ⟨areaIndex (2,7,8),true,(1871/12500)⟩, ⟨areaIndex (1,7,8),true,(62533/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[31, 96, 85],⟨areaIndex (1,2,4),true,(23913/62500)⟩⟩, .regular ⟨.polynomial 46,[15, 97, 18],⟨areaIndex (1,3,4),true,(539491/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[58, 16, 98],⟨areaIndex (3,4,8),false,(16227/50000)⟩⟩, .regular ⟨.polynomial 47,[17, 96, 24],⟨areaIndex (1,3,5),true,(381509/500000)⟩⟩,
   .regular ⟨.polynomial 48,[104, 23, 78],⟨areaIndex (1,3,9),true,(11133/31250)⟩⟩, .regular ⟨.polynomial 49,[102, 100, 29],⟨areaIndex (1,4,5),true,(1653/5000)⟩⟩,
   .regular ⟨.polynomial 50,[102, 17, 15],⟨areaIndex (1,4,7),true,(455959/1000000)⟩⟩, .regular ⟨.polynomial 51,[102, 98, 30],⟨areaIndex (1,5,8),true,(77007/250000)⟩⟩,
   .regular ⟨.polynomial 52,[96, 23, 87],⟨areaIndex (2,3,4),true,(77873/250000)⟩⟩, .regular ⟨.polynomial 53,[97, 19, 84],⟨areaIndex (2,3,8),true,(1049/3125)⟩⟩,
   .regular ⟨.polynomial 54,[93, 20, 47],⟨areaIndex (2,5,7),true,(13539/40000)⟩⟩, .regular ⟨.polynomial 55,[51, 85, 16],⟨areaIndex (3,5,9),true,(29023/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(29023/62500)⟩, ⟨areaIndex (2,5,7),true,(13539/40000)⟩, ⟨areaIndex (2,3,8),true,(1049/3125)⟩,
   ⟨areaIndex (2,3,4),true,(77873/250000)⟩, ⟨areaIndex (1,5,8),true,(77007/250000)⟩, ⟨areaIndex (1,4,7),true,(455959/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(1653/5000)⟩, ⟨areaIndex (1,3,9),true,(11133/31250)⟩, ⟨areaIndex (1,3,5),true,(381509/500000)⟩,
   ⟨areaIndex (3,4,8),false,(16227/50000)⟩, ⟨areaIndex (1,3,4),true,(539491/1000000)⟩, ⟨areaIndex (1,2,4),true,(23913/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 56,[82, 16, 19],⟨areaIndex (4,6,9),true,(209311/500000)⟩⟩, .regular ⟨.polynomial 57,[93],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 57,[103],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 58,[6],⟨areaIndex (2,4,5),false,(172127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,1,3, false⟩,[81, 113, 58, 137, 139, 14],⟨areaIndex (1,3,6),true,(151467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,9, true⟩,[81, 108, 125, 138, 18, 12, 90],⟨areaIndex (3,6,9),true,(324337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[81, 38, 125, 139, 20, 14, 6],⟨areaIndex (3,5,6),true,(479643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,3,8, false⟩,[82, 39, 126, 140, 133, 33, 92],⟨areaIndex (3,6,8),true,(19589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[81, 37, 32, 134, 80, 100],⟨areaIndex (3,5,8),false,(186439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,9, false⟩,[82, 38, 33, 135, 128, 3, 8],⟨areaIndex (6,8,9),true,(201009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[82, 43, 44, 136, 25, 17, 114],⟨areaIndex (1,8,9),true,(394983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[81, 111, 123, 31, 142, 50, 137],⟨areaIndex (0,7,8),true,(140349/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(140349/1000000)⟩, ⟨areaIndex (1,8,9),true,(394983/1000000)⟩, ⟨areaIndex (6,8,9),true,(201009/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(186439/500000)⟩, ⟨areaIndex (3,6,8),true,(19589/125000)⟩, ⟨areaIndex (3,5,6),true,(479643/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(324337/1000000)⟩, ⟨areaIndex (1,3,6),true,(151467/1000000)⟩, ⟨areaIndex (2,4,5),false,(172127/250000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,6,9),true,(209311/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[82, 112, 124, 32, 81, 79],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[83, 113, 125, 33, 23, 16],⟨areaIndex (3,4,7),true,(28509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[84, 114, 126, 34, 22, 115],⟨areaIndex (3,5,7),true,(12203/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[85, 115, 127, 35, 21, 113, 107],⟨areaIndex (4,5,7),true,(10313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,4,5, false⟩,[83, 9, 123, 11, 22, 108],⟨areaIndex (4,5,6),true,(84439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[4, 66, 40, 21, 4],⟨areaIndex (1,5,8),false,(482839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,7, false⟩,[0, 53, 121, 125, 124, 41],⟨areaIndex (1,6,7),true,(3637/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,9, false⟩,[1, 54, 122, 126, 123, 8],⟨areaIndex (1,6,9),true,(209749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, true⟩,[2, 55, 123, 127, 88, 17, 29],⟨areaIndex (3,4,6),false,(141073/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,5, true⟩,[3, 56, 124, 128, 88, 12],⟨areaIndex (3,5,6),false,(170139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,9, true⟩,[86, 101, 11, 26, 37, 93],⟨areaIndex (0,8,9),false,(21109/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[87, 102, 12, 27, 33, 115, 112],⟨areaIndex (3,4,8),true,(197611/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(197611/1000000)⟩, ⟨areaIndex (0,8,9),false,(21109/62500)⟩, ⟨areaIndex (3,5,6),false,(170139/250000)⟩,
   ⟨areaIndex (3,4,6),false,(141073/250000)⟩, ⟨areaIndex (1,6,9),true,(209749/1000000)⟩, ⟨areaIndex (1,6,7),true,(3637/20000)⟩,
   ⟨areaIndex (1,5,8),false,(482839/1000000)⟩, ⟨areaIndex (4,5,6),true,(84439/500000)⟩, ⟨areaIndex (4,5,7),true,(10313/62500)⟩,
   ⟨areaIndex (3,5,7),true,(12203/62500)⟩, ⟨areaIndex (3,4,7),true,(28509/250000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[88, 103, 13, 28, 32, 24],⟨areaIndex (3,5,8),true,(226547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[89, 104, 14, 29, 30, 9, 106],⟨areaIndex (4,7,8),true,(39711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,5,7, true⟩,[90, 105, 15, 30, 132, 43],⟨areaIndex (5,7,8),true,(128773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[25, 12, 28, 127, 101, 99],⟨areaIndex (0,5,7),false,(281293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[26, 3, 123, 30, 126, 120],⟨areaIndex (4,5,8),true,(26909/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[25, 0, 124, 126, 122, 110, 46],⟨areaIndex (7,8,9),true,(26369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,5,6, false⟩,[9, 112, 22, 6, 23, 13],⟨areaIndex (5,6,8),true,(31487/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[92, 112, 117, 17, 43, 42, 146],⟨areaIndex (1,2,7),true,(48573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[10, 1, 24, 7, 144, 138, 13],⟨areaIndex (1,7,8),true,(260969/1000000)⟩⟩, .regular ⟨.polynomial 59,[136, 23],⟨areaIndex (1,5,9),true,(800859/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[167, 153, 14],⟨areaIndex (0,1,9),true,(395749/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 23, 8],⟨areaIndex (0,5,8),false,(36683/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(36683/125000)⟩, ⟨areaIndex (0,1,9),true,(395749/1000000)⟩, ⟨areaIndex (1,5,9),true,(800859/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(260969/1000000)⟩, ⟨areaIndex (1,2,7),true,(48573/250000)⟩, ⟨areaIndex (5,6,8),true,(31487/250000)⟩,
   ⟨areaIndex (7,8,9),true,(26369/250000)⟩, ⟨areaIndex (4,5,8),true,(26909/250000)⟩, ⟨areaIndex (0,5,7),false,(281293/500000)⟩,
   ⟨areaIndex (5,7,8),true,(128773/1000000)⟩, ⟨areaIndex (4,7,8),true,(39711/250000)⟩, ⟨areaIndex (3,5,8),true,(226547/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[4, 148, 136],⟨areaIndex (1,2,3),true,(95073/250000)⟩⟩, .regular ⟨.polynomial 2,[105, 145, 13],⟨areaIndex (1,3,8),false,(429719/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[64, 42, 13],⟨areaIndex (1,3,5),true,(167473/200000)⟩⟩, .regular ⟨.polynomial 63,[148, 146, 22],⟨areaIndex (1,4,5),true,(177439/500000)⟩⟩,
   .regular ⟨.polynomial 64,[148, 7, 14],⟨areaIndex (1,4,7),true,(512813/1000000)⟩⟩, .regular ⟨.polynomial 65,[149, 30, 57],⟨areaIndex (1,4,9),true,(645813/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[29, 9, 15],⟨areaIndex (1,5,8),false,(27439/62500)⟩⟩, .regular ⟨.polynomial 67,[150, 146, 12],⟨areaIndex (1,5,8),true,(77987/250000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 36, 13],⟨areaIndex (3,5,6),true,(509207/1000000)⟩⟩, .regular ⟨.polynomial 69,[30, 131, 62],⟨areaIndex (3,5,9),true,(29601/62500)⟩⟩,
   .regular ⟨.polynomial 70,[133, 132, 16],⟨areaIndex (3,8,9),true,(72869/250000)⟩⟩, .regular ⟨.polynomial 71,[178, 60, 12, 173, 24],⟨areaIndex (0,1,3),true,(447733/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(447733/1000000)⟩, ⟨areaIndex (3,8,9),true,(72869/250000)⟩, ⟨areaIndex (3,5,9),true,(29601/62500)⟩,
   ⟨areaIndex (3,5,6),true,(509207/1000000)⟩, ⟨areaIndex (1,5,8),true,(77987/250000)⟩, ⟨areaIndex (1,5,8),false,(27439/62500)⟩,
   ⟨areaIndex (1,4,9),true,(645813/1000000)⟩, ⟨areaIndex (1,4,7),true,(512813/1000000)⟩, ⟨areaIndex (1,4,5),true,(177439/500000)⟩,
   ⟨areaIndex (1,3,5),true,(167473/200000)⟩, ⟨areaIndex (1,3,8),false,(429719/1000000)⟩, ⟨areaIndex (1,2,3),true,(95073/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[155, 37, 14, 151, 5],⟨areaIndex (1,6,9),true,(253319/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 128, 5, 3, 113],⟨areaIndex (3,5,8),true,(3732/15625)⟩⟩,
   .regular ⟨.polynomial 13,[181, 0, 176, 6, 12],⟨areaIndex (0,5,8),true,(111293/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 13, 177, 7, 182],⟨areaIndex (3,5,8),false,(174007/500000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 14, 178, 41, 183],⟨areaIndex (3,8,9),false,(388537/1000000)⟩⟩, .regular ⟨.polynomial 74,[8, 161, 45, 13, 3, 162, 121],⟨areaIndex (5,6,8),true,(34757/200000)⟩⟩,
   .regular ⟨.polynomial 75,[180, 5, 7, 187, 67, 157, 31],⟨areaIndex (1,3,6),true,(262933/1000000)⟩⟩, .regular ⟨.polynomial 25,[134, 0, 8, 162, 9, 158, 114],⟨areaIndex (3,5,8),true,(12203/50000)⟩⟩,
   .regular ⟨.polynomial 25,[135, 1, 9, 163, 10, 159, 4],⟨areaIndex (1,6,9),true,(274719/1000000)⟩⟩, .regular ⟨.polynomial 76,[16, 156, 138, 20, 15, 157, 120],⟨areaIndex (1,7,9),true,(120901/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 137, 184, 24, 189, 12, 129],⟨areaIndex (1,3,8),true,(24049/62500)⟩⟩, .regular ⟨.polynomial 41,[192, 178, 2],⟨areaIndex (0,1,9),true,(460719/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(460719/1000000)⟩, ⟨areaIndex (1,3,8),true,(24049/62500)⟩, ⟨areaIndex (1,7,9),true,(120901/500000)⟩,
   ⟨areaIndex (1,6,9),true,(274719/1000000)⟩, ⟨areaIndex (3,5,8),true,(12203/50000)⟩, ⟨areaIndex (1,3,6),true,(262933/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(34757/200000)⟩, ⟨areaIndex (3,8,9),false,(388537/1000000)⟩, ⟨areaIndex (3,5,8),false,(174007/500000)⟩,
   ⟨areaIndex (0,5,8),true,(111293/500000)⟩, ⟨areaIndex (3,5,8),true,(3732/15625)⟩, ⟨areaIndex (1,6,9),true,(253319/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[172, 2, 146],⟨areaIndex (1,3,9),true,(213901/500000)⟩⟩, .regular ⟨.polynomial 77,[2, 0, 8],⟨areaIndex (1,8,9),true,(424049/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[169, 165, 8],⟨areaIndex (1,5,8),true,(71957/200000)⟩⟩, .regular ⟨.polynomial 78,[0, 127, 142],⟨areaIndex (1,8,9),false,(19673/40000)⟩⟩,
   .regular ⟨.polynomial 78,[1, 2, 143],⟨areaIndex (1,5,9),true,(438417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[137, 9, 14, 191, 5, 4, 0],⟨areaIndex (1,8,9),true,(504979/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(504979/1000000)⟩, ⟨areaIndex (1,5,9),true,(438417/500000)⟩, ⟨areaIndex (1,8,9),false,(19673/40000)⟩,
   ⟨areaIndex (1,5,8),true,(71957/200000)⟩, ⟨areaIndex (1,8,9),true,(424049/1000000)⟩, ⟨areaIndex (1,3,9),true,(213901/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (1,8,9)) (low := (504979/1000000))
    (high := (19673/40000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphhStage0
