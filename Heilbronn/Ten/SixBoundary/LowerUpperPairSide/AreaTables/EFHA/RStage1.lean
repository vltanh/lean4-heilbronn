module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/r-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((153363/500000),(907/1000)), ((21133/200000),(174079/250000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(13326799509/20000000000)⟩, ⟨areaIndex (3,7,9),false,(134404429887/250000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,8),false,(6759779553/10000000000)⟩, ⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (2,8,9),false,(120191316619/157000000000)⟩,
   ⟨areaIndex (2,7,9),false,(23995060899/39250000000)⟩, ⟨areaIndex (2,5,7),false,(218101/250000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,7),false,(154871157/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,8,9),false,(12597208393899/15700000000000)⟩, ⟨areaIndex (1,7,9),false,(785807463237/1000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,5,7),false,(179434073/200000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,7),false,(144648162907/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩,
   ⟨areaIndex (1,2,7),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(787137/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(798284259/1000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,7),false,(86659231301/125000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,7),false,(817193046239/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,1,8),false,(120583166101/200000000000)⟩, ⟨areaIndex (0,1,7),false,(754587892199/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(19796047149/25000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(122059557801/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(118414404761/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (13326799509/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (134404429887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (6759779553/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116534508677/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (120191316619/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (23995060899/39250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (218101/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26065194889/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (154871157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (12597208393899/15700000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (785807463237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (179434073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (144648162907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46222782209/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (798284259/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) true false
      [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8])] (86659231301/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (817193046239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (114865754018243/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (120583166101/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (754587892199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19796047149/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (268607632813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83465491323/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (122059557801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (118414404761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37522456427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,7) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (3,4,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def terms2 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause2 : Clause := [(terms2.index facts).getD []]

theorem clause2_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause2).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms3 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms4 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms5 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   clause2_holds S hbox hs,
   clause3_holds S hbox hs,
   clause4_holds S hbox hs,
   clause5_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[30, 96, 50],⟨areaIndex (0,5,8),false,(122457/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 59, 53],⟨areaIndex (3,4,7),false,(244989/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 65, 54],⟨areaIndex (3,7,8),false,(244989/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 66, 61],⟨areaIndex (4,7,8),false,(244989/500000)⟩⟩,
   .regular ⟨.polynomial 2,[57],⟨areaIndex (2,5,9),false,(907/1000)⟩⟩, .regular ⟨.polynomial 3,[66],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[70],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 5,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,2, true⟩,[38, 58, 104, 106, 47, 46],⟨areaIndex (0,2,8),false,(717181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[39, 59, 105, 107, 124, 95, 94],⟨areaIndex (1,3,8),true,(2759/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[40, 60, 106, 108, 123, 26],⟨areaIndex (1,5,8),false,(42331/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[41, 61, 107, 109, 123, 90, 88],⟨areaIndex (1,8,9),true,(19277/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(19277/200000)⟩, ⟨areaIndex (1,5,8),false,(42331/62500)⟩, ⟨areaIndex (1,3,8),true,(2759/20000)⟩,
   ⟨areaIndex (0,2,8),false,(717181/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(907/1000)⟩, ⟨areaIndex (4,7,8),false,(244989/500000)⟩,
   ⟨areaIndex (3,7,8),false,(244989/500000)⟩, ⟨areaIndex (3,4,7),false,(244989/500000)⟩, ⟨areaIndex (0,5,8),false,(122457/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[42, 62, 108, 110, 123, 87, 86],⟨areaIndex (2,3,8),true,(73373/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[43, 63, 109, 111, 122, 20],⟨areaIndex (2,5,8),false,(6583/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 74, 83, 1, 130, 129, 127],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[7, 75, 84, 2, 126, 50],⟨areaIndex (0,3,8),false,(338031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[8, 76, 85, 3, 109, 37],⟨areaIndex (1,3,8),false,(777579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[9, 77, 86, 4, 107, 102, 33],⟨areaIndex (1,7,8),false,(138823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 78, 87, 5, 10],⟨areaIndex (2,3,8),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[11, 79, 88, 6, 11],⟨areaIndex (3,5,8),false,(333627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[12, 80, 89, 7, 30, 13],⟨areaIndex (3,8,9),false,(169101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[13, 81, 90, 8, 29, 82, 15],⟨areaIndex (4,8,9),false,(1457/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[25, 74, 80, 85, 137, 136, 7],⟨areaIndex (0,1,7),true,(10707/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[26, 75, 81, 86, 134, 133, 131],⟨areaIndex (0,2,7),true,(62433/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(62433/500000)⟩, ⟨areaIndex (0,1,7),true,(10707/100000)⟩, ⟨areaIndex (4,8,9),false,(1457/2000)⟩,
   ⟨areaIndex (3,8,9),false,(169101/250000)⟩, ⟨areaIndex (3,5,8),false,(333627/500000)⟩, ⟨areaIndex (2,3,8),false,(721/1000)⟩,
   ⟨areaIndex (1,7,8),false,(138823/200000)⟩, ⟨areaIndex (1,3,8),false,(777579/1000000)⟩, ⟨areaIndex (0,3,8),false,(338031/500000)⟩,
   ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (2,5,8),false,(6583/10000)⟩, ⟨areaIndex (2,3,8),true,(73373/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[27, 76, 82, 87, 108, 106, 12],⟨areaIndex (1,7,9),true,(18693/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,5, false⟩,[28, 77, 83, 88, 17, 34, 11],⟨areaIndex (2,5,7),false,(869287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[29, 78, 84, 89, 30, 26],⟨areaIndex (4,5,7),false,(140789/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[30, 79, 85, 90, 6, 5],⟨areaIndex (7,8,9),false,(621107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[58, 78, 124, 126, 140, 107, 3],⟨areaIndex (1,8,9),true,(96439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[59, 79, 125, 127, 138, 3],⟨areaIndex (2,5,8),false,(655909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, true⟩,[60, 80, 126, 128, 62, 3],⟨areaIndex (4,5,8),false,(66073/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[23, 91, 100, 18, 7, 135, 61],⟨areaIndex (0,7,8),false,(7653/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[35, 84, 90, 95, 116, 114, 3],⟨areaIndex (1,7,9),true,(93473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,5, false⟩,[36, 85, 91, 96, 25, 42, 3],⟨areaIndex (2,5,7),false,(434479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[37, 86, 92, 97, 38, 3],⟨areaIndex (4,5,7),false,(559089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[65, 85, 131, 133, 147, 114, 2],⟨areaIndex (1,8,9),true,(2411/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(2411/25000)⟩, ⟨areaIndex (4,5,7),false,(559089/1000000)⟩, ⟨areaIndex (2,5,7),false,(434479/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93473/1000000)⟩, ⟨areaIndex (0,7,8),false,(7653/12500)⟩, ⟨areaIndex (4,5,8),false,(66073/100000)⟩,
   ⟨areaIndex (2,5,8),false,(655909/1000000)⟩, ⟨areaIndex (1,8,9),true,(96439/1000000)⟩, ⟨areaIndex (7,8,9),false,(621107/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(140789/250000)⟩, ⟨areaIndex (2,5,7),false,(869287/1000000)⟩, ⟨areaIndex (1,7,9),true,(18693/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[66, 86, 132, 134, 145, 2],⟨areaIndex (2,5,8),false,(655657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, true⟩,[67, 87, 133, 135, 69, 2],⟨areaIndex (4,5,8),false,(20633/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,5, false⟩,[41, 90, 96, 101, 30, 47, 1],⟨areaIndex (2,5,7),false,(868923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[42, 91, 97, 102, 43, 1],⟨areaIndex (4,5,7),false,(279373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[70, 90, 136, 138, 149, 1],⟨areaIndex (2,5,8),false,(65563/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, true⟩,[71, 91, 137, 139, 73, 1],⟨areaIndex (4,5,8),false,(82527/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,5, false⟩,[45, 94, 100, 105, 34, 51, 1],⟨areaIndex (2,5,7),false,(21723/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[46, 95, 101, 106, 47, 1],⟨areaIndex (4,5,7),false,(558717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[47, 96, 102, 107, 24, 2],⟨areaIndex (5,7,8),false,(287243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[75, 95, 141, 143, 154, 2],⟨areaIndex (2,5,8),false,(163907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, true⟩,[76, 96, 142, 144, 78, 2],⟨areaIndex (4,5,8),false,(660213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[4, 97, 114, 116, 154, 76, 75],⟨areaIndex (0,8,9),false,(766029/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(766029/1000000)⟩, ⟨areaIndex (4,5,8),false,(660213/1000000)⟩, ⟨areaIndex (2,5,8),false,(163907/250000)⟩,
   ⟨areaIndex (5,7,8),false,(287243/500000)⟩, ⟨areaIndex (4,5,7),false,(558717/1000000)⟩, ⟨areaIndex (2,5,7),false,(21723/25000)⟩,
   ⟨areaIndex (4,5,8),false,(82527/125000)⟩, ⟨areaIndex (2,5,8),false,(65563/100000)⟩, ⟨areaIndex (4,5,7),false,(279373/500000)⟩,
   ⟨areaIndex (2,5,7),false,(868923/1000000)⟩, ⟨areaIndex (4,5,8),false,(20633/31250)⟩, ⟨areaIndex (2,5,8),false,(655657/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[5, 98, 115, 117, 73, 72],⟨areaIndex (1,2,8),false,(685117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,5, false⟩,[52, 101, 107, 112, 41, 58, 3],⟨areaIndex (2,5,7),false,(868919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[53, 102, 108, 113, 54, 3],⟨areaIndex (4,5,7),false,(111743/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[81, 101, 147, 149, 160, 1],⟨areaIndex (2,5,8),false,(655627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,7, true⟩,[44, 112, 121, 39, 126, 2],⟨areaIndex (2,7,8),false,(681193/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(681193/1000000)⟩, ⟨areaIndex (2,5,8),false,(655627/1000000)⟩, ⟨areaIndex (4,5,7),false,(111743/200000)⟩,
   ⟨areaIndex (2,5,7),false,(868919/1000000)⟩, ⟨areaIndex (1,2,8),false,(685117/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(19796047149/25000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(10707/100000)⟩,
   ⟨areaIndex (0,1,7),false,(754587892199/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(120583166101/200000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(62433/500000)⟩,
   ⟨areaIndex (0,2,7),false,(817193046239/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),false,(717181/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(118414404761/1000000000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(86659231301/125000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),false,(338031/500000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,7),false,(798284259/1000000000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(122457/200000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),false,(7653/12500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(787137/1000000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),false,(766029/1000000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,7),false,(351862487/500000000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),false,(685117/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),false,(144648162907/200000000000)⟩, ⟨areaIndex (1,3,8),true,(2759/20000)⟩, ⟨areaIndex (1,3,8),false,(777579/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,7),false,(179434073/200000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),false,(42331/62500)⟩, ⟨areaIndex (1,5,9),true,(122059557801/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),false,(138823/200000)⟩, ⟨areaIndex (1,7,9),true,(93473/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(785807463237/1000000000000)⟩, ⟨areaIndex (1,8,9),true,(2411/25000)⟩, ⟨areaIndex (1,8,9),false,(12597208393899/15700000000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(154871157/250000000)⟩,
   ⟨areaIndex (2,3,8),true,(73373/500000)⟩, ⟨areaIndex (2,3,8),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),false,(868919/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(655627/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(907/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),false,(681193/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(23995060899/39250000000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(120191316619/157000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(244989/500000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(6759779553/10000000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(333627/500000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(244989/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(134404429887/250000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),false,(169101/250000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),false,(111743/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(660213/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(244989/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(1457/2000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(287243/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(621107/1000000)⟩]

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
  have hsub : exported.all (state4.contains) = true := by decide +kernel
  intro e he
  exact hb5 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RStage1
