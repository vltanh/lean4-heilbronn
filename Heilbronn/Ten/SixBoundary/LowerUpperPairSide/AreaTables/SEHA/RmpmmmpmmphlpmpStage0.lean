module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(391227/1000000)), ((119209/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(656277/1000000)), ((226711/250000),(1)), ((118337/1000000),(18593/50000)), ((420273/1000000),(380137/500000)), ((788513/1000000),(881851/1000000)), ((73077/200000),(683183/1000000)), ((346809/1000000),(594187/1000000)), ((9537/25000),(710643/1000000)), ((788513/1000000),(1)), ((119863/1000000),(433817/1000000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (6,7,8) true, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,6,7) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(512726602329/1000000000000)⟩, ⟨areaIndex (5,6,7),false,(118435415337/250000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩,
   ⟨areaIndex (3,5,7),false,(561283291/1000000000)⟩, ⟨areaIndex (3,5,6),false,(568721659/1000000000)⟩, ⟨areaIndex (3,4,6),false,(460140274617/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(188913563/200000000)⟩, ⟨areaIndex (2,3,4),false,(58833903/100000000)⟩, ⟨areaIndex (1,5,9),false,(188031457563/200000000000)⟩,
   ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,4,7),false,(6712685819/10000000000)⟩,
   ⟨areaIndex (1,4,5),false,(656277/1000000)⟩, ⟨areaIndex (1,3,8),false,(489401796161/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),false,(776149693587/1000000000000)⟩,
   ⟨areaIndex (0,4,7),false,(679719700477/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(577613669949/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(824816688037/1000000000000)⟩,
   ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(44474240833/200000000000)⟩, ⟨areaIndex (4,5,8),true,(109366262959/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(96358670817/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(4575170483/12500000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(789169569259/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(7367453/20000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(475640100207/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(331537231263/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(240855694209/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(3308407377/8000000000)⟩, ⟨areaIndex (0,2,4),true,(55274036749/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(120463981509/1000000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (512726602329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,6,7) true false
      [((1),[6, 9]), ((-1),[5, 6]), ((-1),[7, 8]), ((1),[5, 8])] (118435415337/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806805291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (561283291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (568721659/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (460140274617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (188913563/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (58833903/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188031457563/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (169673005437/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42994856361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (6712685819/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (656277/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (489401796161/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (776149693587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (679719700477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (577613669949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (824816688037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (44474240833/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (109366262959/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (96358670817/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (4575170483/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (789169569259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (7367453/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (475640100207/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (331537231263/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (240855694209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3308407377/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (55274036749/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (94513533719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (120463981509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((1),[(0,6,8)]), ((1),[(6,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,6) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,6) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (5,6,7) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,6,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,0,3,5,6⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨8,3,4,6,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 2 3 4 6 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 4 1 3 5 6

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 4 3 6 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 3 5 6 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 4 3 5 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 5 0 3 4 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 3 1 5 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 3 4 5 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 4 0 5 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 5 0 1 4 6

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 3 6 0 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 6 1 5 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 8 1 4 5 6

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 7 0 1 3 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 7 0 1 4 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 0 1 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 9 0 2 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 9 0 3 6 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 9 1 2 3 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 5 9 3 4 6 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 9 4 6 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 6 8 0 1 3 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 6 8 0 2 3 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 6 8 0 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 6 8 0 3 5 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 6 8 0 3 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 0 2 3 4

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,5,6)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,5,6,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,4,5,6)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,5,6,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (3,5,6,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,5,7,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (5,6,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (5,6,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,7)]), ((1),[(0,6,8)]), ((-1),[(6,7,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 7 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (0,5,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,5,8) 6

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨0,5,6,7,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨6,0,1,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨6,0,3,5,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 64],⟨areaIndex (6,8,9),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[76, 73, 52],⟨areaIndex (0,2,3),true,(85371/200000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 43, 36],⟨areaIndex (3,4,6),true,(141179/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 44, 34],⟨areaIndex (3,5,8),false,(191361/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 34, 31],⟨areaIndex (5,6,8),false,(143871/500000)⟩⟩, .regular ⟨.polynomial 5,[82, 73, 81, 76, 27],⟨areaIndex (0,2,6),true,(155579/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 57, 66, 58, 24],⟨areaIndex (3,5,7),true,(198753/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 50, 57, 52, 14],⟨areaIndex (3,5,9),true,(171903/500000)⟩⟩,
   .regular ⟨.polynomial 8,[91, 5, 79, 70, 32],⟨areaIndex (1,4,6),true,(107109/1000000)⟩⟩, .regular ⟨.polynomial 9,[91, 41, 76, 65, 18],⟨areaIndex (0,5,6),true,(53331/500000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 38, 76, 2, 29],⟨areaIndex (3,5,8),true,(45579/250000)⟩⟩, .regular ⟨.polynomial 11,[78, 39, 77, 40, 30],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (3,5,8),true,(45579/250000)⟩, ⟨areaIndex (0,5,6),true,(53331/500000)⟩,
   ⟨areaIndex (1,4,6),true,(107109/1000000)⟩, ⟨areaIndex (3,5,9),true,(171903/500000)⟩, ⟨areaIndex (3,5,7),true,(198753/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(155579/1000000)⟩, ⟨areaIndex (5,6,8),false,(143871/500000)⟩, ⟨areaIndex (3,5,8),false,(191361/500000)⟩,
   ⟨areaIndex (3,4,6),true,(141179/500000)⟩, ⟨areaIndex (0,2,3),true,(85371/200000)⟩, ⟨areaIndex (6,8,9),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 5, 67, 57, 26],⟨areaIndex (4,5,7),true,(138651/1000000)⟩⟩, .regular ⟨.polynomial 13,[74, 45, 69, 6, 22],⟨areaIndex (3,5,6),true,(7033/25000)⟩⟩,
   .regular ⟨.polynomial 14,[94, 7, 81, 74, 23],⟨areaIndex (0,3,7),true,(1043/10000)⟩⟩, .regular ⟨.polynomial 15,[0, 44, 82, 54, 18],⟨areaIndex (0,7,9),true,(132271/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 49, 0, 3, 37],⟨areaIndex (5,7,9),true,(60967/500000)⟩⟩, .regular ⟨.polynomial 17,[77, 0, 72, 56, 20],⟨areaIndex (1,7,9),true,(135193/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 51, 0, 5, 29],⟨areaIndex (5,7,9),true,(124073/1000000)⟩⟩, .regular ⟨.polynomial 19,[85, 60, 83, 8, 14],⟨areaIndex (0,3,8),true,(1491/10000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 48, 86, 58, 16],⟨areaIndex (0,8,9),true,(119809/500000)⟩⟩, .regular ⟨.polynomial 21,[65, 49, 59, 58, 17],⟨areaIndex (4,8,9),true,(103141/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 0, 60, 56, 21],⟨areaIndex (3,4,8),true,(25359/200000)⟩⟩, .regular ⟨.polynomial 23,[57, 21, 64, 100, 0, 17, 28],⟨areaIndex (0,2,8),true,(240859/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(240859/1000000)⟩, ⟨areaIndex (3,4,8),true,(25359/200000)⟩, ⟨areaIndex (4,8,9),true,(103141/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(119809/500000)⟩, ⟨areaIndex (0,3,8),true,(1491/10000)⟩, ⟨areaIndex (5,7,9),true,(124073/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(135193/1000000)⟩, ⟨areaIndex (5,7,9),true,(60967/500000)⟩, ⟨areaIndex (0,7,9),true,(132271/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(1043/10000)⟩, ⟨areaIndex (3,5,6),true,(7033/25000)⟩, ⟨areaIndex (4,5,7),true,(138651/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[85, 95, 10, 107, 80, 98, 46],⟨areaIndex (1,3,6),true,(248677/1000000)⟩⟩, .regular ⟨.polynomial 25,[66, 94, 63, 96, 65, 95, 24],⟨areaIndex (0,3,4),true,(85741/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 83, 67, 84, 15, 17, 41],⟨areaIndex (5,6,8),true,(22137/200000)⟩⟩, .regular ⟨.polynomial 27,[55, 89, 65, 85, 19, 84, 37],⟨areaIndex (3,5,8),true,(195779/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 84, 25, 110, 99, 89, 40],⟨areaIndex (0,3,6),true,(40089/200000)⟩⟩, .regular ⟨.polynomial 29,[84, 79, 10, 92, 82, 80, 35],⟨areaIndex (1,7,9),true,(173307/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 80, 63, 82, 66, 81, 37],⟨areaIndex (5,7,9),true,(166769/1000000)⟩⟩, .regular ⟨.polynomial 31,[97, 74, 59, 5, 10, 76, 50],⟨areaIndex (3,4,8),true,(3/20)⟩⟩,
   .regular ⟨.polynomial 32,[115, 18, 103, 93, 113, 77, 55],⟨areaIndex (1,4,6),true,(34499/250000)⟩⟩, .regular ⟨.polynomial 33,[100, 74, 21, 4, 99, 75, 37],⟨areaIndex (0,7,8),true,(39069/200000)⟩⟩,
   .regular ⟨.polynomial 34,[88, 74, 62, 9, 87, 75, 38],⟨areaIndex (1,8,9),true,(291021/1000000)⟩⟩, .regular ⟨.polynomial 35,[93, 76, 91, 3, 2, 7, 48],⟨areaIndex (4,5,6),true,(7663/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(7663/50000)⟩, ⟨areaIndex (1,8,9),true,(291021/1000000)⟩, ⟨areaIndex (0,7,8),true,(39069/200000)⟩,
   ⟨areaIndex (1,4,6),true,(34499/250000)⟩, ⟨areaIndex (3,4,8),true,(3/20)⟩, ⟨areaIndex (5,7,9),true,(166769/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(173307/1000000)⟩, ⟨areaIndex (0,3,6),true,(40089/200000)⟩, ⟨areaIndex (3,5,8),true,(195779/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(22137/200000)⟩, ⟨areaIndex (0,3,4),true,(85741/250000)⟩, ⟨areaIndex (1,3,6),true,(248677/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[120, 5, 95, 103, 114, 29, 45],⟨areaIndex (0,3,9),true,(7101/25000)⟩⟩, .regular ⟨.polynomial 37,[120, 69, 108, 92, 118, 24, 57],⟨areaIndex (1,4,6),true,(37533/250000)⟩⟩,
   .regular ⟨.polynomial 38,[121, 26, 95, 105, 117, 25, 47],⟨areaIndex (0,4,8),true,(3383/31250)⟩⟩, .regular ⟨.polynomial 39,[114, 67, 5, 86, 15, 8, 58],⟨areaIndex (2,7,8),true,(133011/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 68, 81, 105, 104, 32, 40],⟨areaIndex (0,3,8),true,(224597/1000000)⟩⟩, .regular ⟨.polynomial 41,[104, 10, 92, 94, 101, 88, 43],⟨areaIndex (1,2,7),true,(169827/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 70, 76, 34, 83, 78, 42],⟨areaIndex (3,4,8),true,(15391/100000)⟩⟩, .regular ⟨.polynomial 43,[78, 71, 70, 79, 77, 12, 43],⟨areaIndex (4,7,8),true,(121189/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[128, 17, 105, 108, 126, 85, 67],⟨areaIndex (1,6,8),true,(114751/1000000)⟩⟩, .regular ⟨.polynomial 45,[43, 18, 97, 109, 121, 86, 68],⟨areaIndex (2,6,8),true,(17071/100000)⟩⟩,
   .regular ⟨.polynomial 46,[89, 110, 115, 87, 9, 80, 45],⟨areaIndex (0,3,4),true,(86159/250000)⟩⟩, .regular ⟨.polynomial 47,[40, 111, 114, 88, 32, 20, 70],⟨areaIndex (6,7,8),true,(107449/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(107449/1000000)⟩, ⟨areaIndex (0,3,4),true,(86159/250000)⟩, ⟨areaIndex (2,6,8),true,(17071/100000)⟩,
   ⟨areaIndex (1,6,8),true,(114751/1000000)⟩, ⟨areaIndex (4,7,8),true,(121189/1000000)⟩, ⟨areaIndex (3,4,8),true,(15391/100000)⟩,
   ⟨areaIndex (1,2,7),true,(169827/1000000)⟩, ⟨areaIndex (0,3,8),true,(224597/1000000)⟩, ⟨areaIndex (2,7,8),true,(133011/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3383/31250)⟩, ⟨areaIndex (1,4,6),true,(37533/250000)⟩, ⟨areaIndex (0,3,9),true,(7101/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[40, 112, 113, 89, 11, 21, 71],⟨areaIndex (6,8,9),true,(7269/50000)⟩⟩, .regular ⟨.polynomial 49,[47, 82, 2, 95, 126, 88, 56],⟨areaIndex (0,7,9),true,(52331/250000)⟩⟩,
   .regular ⟨.polynomial 50,[95, 96, 99, 89, 102, 83, 57],⟨areaIndex (5,7,9),true,(93243/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 12, 8],⟨areaIndex (0,3,4),true,(486763/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 118, 24],⟨areaIndex (0,3,5),true,(43711/62500)⟩⟩, .regular ⟨.polynomial 53,[38, 3, 92],⟨areaIndex (0,3,9),true,(12707/31250)⟩⟩,
   .regular ⟨.polynomial 54,[125, 44, 18],⟨areaIndex (0,4,5),true,(176461/500000)⟩⟩, .regular ⟨.polynomial 55,[16, 21, 11],⟨areaIndex (0,4,7),true,(42479/100000)⟩⟩,
   .regular ⟨.polynomial 56,[46, 120, 29],⟨areaIndex (0,5,8),true,(310347/1000000)⟩⟩, .regular ⟨.polynomial 57,[117, 27, 96],⟨areaIndex (1,3,9),true,(359307/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 114, 22],⟨areaIndex (1,4,5),true,(49549/125000)⟩⟩, .regular ⟨.polynomial 59,[115, 14, 32],⟨areaIndex (1,5,8),true,(79609/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(79609/250000)⟩, ⟨areaIndex (1,4,5),true,(49549/125000)⟩, ⟨areaIndex (1,3,9),true,(359307/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(310347/1000000)⟩, ⟨areaIndex (0,4,7),true,(42479/100000)⟩, ⟨areaIndex (0,4,5),true,(176461/500000)⟩,
   ⟨areaIndex (0,3,9),true,(12707/31250)⟩, ⟨areaIndex (0,3,5),true,(43711/62500)⟩, ⟨areaIndex (0,3,4),true,(486763/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93243/500000)⟩, ⟨areaIndex (0,7,9),true,(52331/250000)⟩, ⟨areaIndex (6,8,9),true,(7269/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 60,[0, 25, 88],⟨areaIndex (1,5,9),true,(702457/1000000)⟩⟩, .regular ⟨.polynomial 61,[109, 21, 49],⟨areaIndex (2,5,7),true,(328823/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[34, 103, 35],⟨areaIndex (3,5,6),true,(49933/125000)⟩⟩, .regular ⟨.polynomial 63,[56, 102, 12],⟨areaIndex (3,5,9),true,(478239/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[37, 52, 16],⟨areaIndex (5,6,7),true,(160473/500000)⟩⟩, .regular ⟨.polynomial 65,[38, 93, 16],⟨areaIndex (5,6,9),true,(69813/200000)⟩⟩,
   .regular ⟨.polynomial 66,[111],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[93, 118, 52, 142, 92, 90],⟨areaIndex (0,5,7),false,(19193/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[94, 119, 53, 143, 151, 85, 83],⟨areaIndex (1,4,7),false,(656381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[95, 120, 54, 144, 14, 118, 114],⟨areaIndex (4,5,7),true,(160211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,4,5, false⟩,[93, 7, 60, 41, 15, 115],⟨areaIndex (4,5,6),true,(171449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[94, 43, 14, 30, 56, 138],⟨areaIndex (0,7,8),true,(1711/8000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1711/8000)⟩, ⟨areaIndex (4,5,6),true,(171449/1000000)⟩, ⟨areaIndex (4,5,7),true,(160211/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(656381/1000000)⟩, ⟨areaIndex (0,5,7),false,(19193/25000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (5,6,9),true,(69813/200000)⟩, ⟨areaIndex (5,6,7),true,(160473/500000)⟩, ⟨areaIndex (3,5,9),true,(478239/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(49933/125000)⟩, ⟨areaIndex (2,5,7),true,(328823/1000000)⟩, ⟨areaIndex (1,5,9),true,(702457/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[95, 44, 15, 31, 18, 137],⟨areaIndex (0,8,9),true,(160239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[96, 45, 16, 32, 153, 133, 128],⟨areaIndex (1,7,8),true,(126237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[97, 46, 17, 33, 152, 16, 13],⟨areaIndex (1,8,9),true,(17151/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[97, 4, 65, 146, 154, 132, 15],⟨areaIndex (1,6,8),true,(8081/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,5, true⟩,[98, 5, 66, 147, 99, 121],⟨areaIndex (3,5,6),false,(55873/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[9, 65, 5, 20, 9],⟨areaIndex (0,5,8),false,(451033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,7, false⟩,[0, 51, 142, 68, 145, 6],⟨areaIndex (0,6,7),true,(48419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[1, 52, 143, 69, 159, 134, 5],⟨areaIndex (1,6,7),true,(269941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[99, 108, 7, 23, 28, 125, 123],⟨areaIndex (3,4,8),true,(3128/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[100, 109, 8, 24, 28, 17],⟨areaIndex (3,5,8),true,(60633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[101, 110, 9, 25, 26, 12, 115],⟨areaIndex (4,7,8),true,(152531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[102, 111, 10, 26, 150, 32],⟨areaIndex (5,7,8),true,(8693/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(8693/62500)⟩, ⟨areaIndex (4,7,8),true,(152531/1000000)⟩, ⟨areaIndex (3,5,8),true,(60633/250000)⟩,
   ⟨areaIndex (3,4,8),true,(3128/15625)⟩, ⟨areaIndex (1,6,7),true,(269941/1000000)⟩, ⟨areaIndex (0,6,7),true,(48419/250000)⟩,
   ⟨areaIndex (0,5,8),false,(451033/1000000)⟩, ⟨areaIndex (3,5,6),false,(55873/100000)⟩, ⟨areaIndex (1,6,8),true,(8081/62500)⟩,
   ⟨areaIndex (1,8,9),true,(17151/50000)⟩, ⟨areaIndex (1,7,8),true,(126237/500000)⟩, ⟨areaIndex (0,8,9),true,(160239/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[102, 135, 144, 42, 100, 98],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[103, 136, 145, 43, 26, 134, 130],⟨areaIndex (4,5,7),true,(6953/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[104, 137, 146, 44, 10, 40, 127],⟨areaIndex (6,7,8),true,(108277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[18, 4, 13, 144, 168, 158, 8],⟨areaIndex (0,6,8),true,(1676/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[3, 23, 8, 144, 170, 155],⟨areaIndex (0,5,6),true,(28473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,7, true⟩,[4, 24, 9, 145, 4],⟨areaIndex (1,6,7),false,(20741/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[5, 25, 10, 146, 31, 4],⟨areaIndex (4,5,6),true,(173011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[6, 7, 17, 31, 6],⟨areaIndex (1,5,8),false,(109301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,9, false⟩,[0, 65, 16, 148, 31, 17],⟨areaIndex (1,6,9),true,(56141/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,3, true⟩,[101, 27, 0, 149, 177, 116, 39],⟨areaIndex (0,3,6),false,(45311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[27, 87, 32, 145, 119, 117],⟨areaIndex (0,5,7),false,(191763/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,5,6, false⟩,[100, 129, 136, 14, 32, 4],⟨areaIndex (5,6,8),true,(14463/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(14463/125000)⟩, ⟨areaIndex (0,5,7),false,(191763/250000)⟩, ⟨areaIndex (0,3,6),false,(45311/125000)⟩,
   ⟨areaIndex (1,6,9),true,(56141/200000)⟩, ⟨areaIndex (1,5,8),false,(109301/250000)⟩, ⟨areaIndex (4,5,6),true,(173011/1000000)⟩,
   ⟨areaIndex (1,6,7),false,(20741/50000)⟩, ⟨areaIndex (0,5,6),true,(28473/250000)⟩, ⟨areaIndex (0,6,8),true,(1676/15625)⟩,
   ⟨areaIndex (6,7,8),true,(108277/1000000)⟩, ⟨areaIndex (4,5,7),true,(6953/40000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,0,7, false⟩,[19, 0, 137, 14, 81, 163, 17],⟨areaIndex (0,7,8),true,(241251/1000000)⟩⟩, .regular ⟨.polynomial 67,[9, 10],⟨areaIndex (0,5,7),true,(722391/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[3, 1, 14],⟨areaIndex (0,5,8),false,(386713/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 10, 11],⟨areaIndex (5,6,8),false,(165557/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[18, 141, 4],⟨areaIndex (3,5,6),true,(112809/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 17, 14],⟨areaIndex (5,6,7),true,(363069/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 5, 4, 14, 3],⟨areaIndex (0,6,7),true,(271423/1000000)⟩⟩, .regular ⟨.polynomial 71,[184, 1, 0, 159, 13],⟨areaIndex (0,5,6),true,(142249/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 145, 16, 3, 4],⟨areaIndex (0,3,6),true,(372261/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(372261/1000000)⟩, ⟨areaIndex (0,5,6),true,(142249/1000000)⟩, ⟨areaIndex (0,6,7),true,(271423/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(363069/1000000)⟩, ⟨areaIndex (3,5,6),true,(112809/250000)⟩, ⟨areaIndex (5,6,8),false,(165557/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(386713/1000000)⟩, ⟨areaIndex (0,5,7),true,(722391/1000000)⟩, ⟨areaIndex (0,7,8),true,(241251/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 11)
    (index := areaIndex (0,3,6)) (low := (372261/1000000))
    (high := (45311/125000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmpStage0
