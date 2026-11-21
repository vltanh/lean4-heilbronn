module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmmStage0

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
   Bracket.fact (6,7,8) false, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,6,7) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (3,6,8) true, Bracket.fact (6,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(693989568831/1000000000000)⟩, ⟨areaIndex (3,5,7),false,(561283291/1000000000)⟩, ⟨areaIndex (2,6,9),false,(257177167553/500000000000)⟩,
   ⟨areaIndex (2,6,7),false,(33978303463/62500000000)⟩, ⟨areaIndex (2,5,9),false,(132505890753/200000000000)⟩, ⟨areaIndex (2,3,5),false,(188913563/200000000)⟩,
   ⟨areaIndex (2,3,4),false,(58833903/100000000)⟩, ⟨areaIndex (1,6,9),false,(169600382881/250000000000)⟩, ⟨areaIndex (1,5,9),false,(188031457563/200000000000)⟩,
   ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩, ⟨areaIndex (1,4,7),false,(6712685819/10000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,6,9),false,(640411/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(522965963619/1000000000000)⟩, ⟨areaIndex (0,4,7),false,(679719700477/1000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(577613669949/1000000000000)⟩, ⟨areaIndex (0,3,6),false,(291437893637/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(824816688037/1000000000000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(44474240833/200000000000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,6),true,(54425060449/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(4575170483/12500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(789169569259/1000000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(331537231263/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(240855694209/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(3308407377/8000000000)⟩, ⟨areaIndex (0,2,4),true,(55274036749/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(120463981509/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,6,9) true false
      [((1),[6, 13]), ((-1),[3, 6]), ((-1),[13]), ((-1),[7, 12]), ((1),[7]), ((1),[3, 12])] (693989568831/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (257177167553/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,7) false false
      [((-1),[6, 9]), ((1),[2, 9]), ((1),[7, 8]), ((-1),[2, 7])] (33978303463/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (132505890753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (169600382881/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (6712685819/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (640411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (522965963619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,6) true false
      [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6])] (291437893637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (44474240833/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (54425060449/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (789169569259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(3,6,8)]), ((-1),[(5,6,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,6,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,6,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,6,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,6,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,6,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨6,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨6,3,5,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨8,1,3,5,6⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,3,5,6,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 3 1 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 3 2 6 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 3 4 5 6 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 3 5 6 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 8 1 3 5 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 3 0 5 7 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 3 1 5 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 3 4 5 6 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 3 4 5 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 3 4 6 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 3 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 6 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 3 6 8 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 6 3 5 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 7 2 5 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 0 1 3 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 6 8 0 5 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 6 8 1 2 3 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 6 8 2 3 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 6 9 0 2 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 6 9 0 5 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 6 9 1 3 5 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 2 3 4

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 9 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,3,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,5,6,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,5,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,3,6,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,5,6,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,5,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,6,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,6,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (3,5,7,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 27],⟨areaIndex (3,6,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[70, 67, 46],⟨areaIndex (0,2,3),true,(85371/200000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 67, 62],⟨areaIndex (3,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[17, 61, 26],⟨areaIndex (0,8,9),false,(454411/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 42, 27],⟨areaIndex (2,8,9),false,(65671/200000)⟩⟩, .regular ⟨.polynomial 5,[3, 65, 75, 70, 25],⟨areaIndex (0,2,8),true,(179009/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 46, 50, 47, 11],⟨areaIndex (2,6,8),true,(95799/1000000)⟩⟩, .regular ⟨.polynomial 7,[82, 41, 72, 62, 27],⟨areaIndex (1,3,8),true,(101483/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 53, 62, 55, 21],⟨areaIndex (3,5,7),true,(198753/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 44, 52, 45, 9],⟨areaIndex (2,3,4),true,(29359/100000)⟩⟩,
   .regular ⟨.polynomial 9,[56, 45, 53, 46, 16],⟨areaIndex (3,6,9),true,(43289/125000)⟩⟩, .regular ⟨.polynomial 10,[73, 37, 72, 38, 27],⟨areaIndex (5,6,7),true,(139953/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(139953/1000000)⟩, ⟨areaIndex (3,6,9),true,(43289/125000)⟩, ⟨areaIndex (2,3,4),true,(29359/100000)⟩,
   ⟨areaIndex (3,5,7),true,(198753/1000000)⟩, ⟨areaIndex (1,3,8),true,(101483/1000000)⟩, ⟨areaIndex (2,6,8),true,(95799/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(179009/1000000)⟩, ⟨areaIndex (2,8,9),false,(65671/200000)⟩, ⟨areaIndex (0,8,9),false,(454411/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,2,3),true,(85371/200000)⟩, ⟨areaIndex (3,6,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 53, 63, 59, 24],⟨areaIndex (3,5,6),true,(88889/500000)⟩⟩, .regular ⟨.polynomial 12,[66, 4, 63, 50, 24],⟨areaIndex (4,5,7),true,(138651/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[60, 37, 7, 3, 13],⟨areaIndex (2,6,9),true,(87159/250000)⟩⟩, .regular ⟨.polynomial 13,[61, 38, 8, 4, 17],⟨areaIndex (3,6,8),true,(94991/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 39, 5, 43, 15],⟨areaIndex (5,6,9),true,(86947/500000)⟩⟩, .regular ⟨.polynomial 15,[91, 8, 78, 71, 26],⟨areaIndex (0,3,7),true,(1043/10000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 43, 79, 50, 19],⟨areaIndex (0,7,9),true,(132271/1000000)⟩⟩, .regular ⟨.polynomial 17,[80, 47, 0, 5, 36],⟨areaIndex (5,7,9),true,(60967/500000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 0, 70, 52, 21],⟨areaIndex (1,7,9),true,(135193/1000000)⟩⟩, .regular ⟨.polynomial 19,[71, 49, 0, 7, 31],⟨areaIndex (5,7,9),true,(124073/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[87, 46, 82, 53, 18],⟨areaIndex (3,5,8),true,(95167/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 50, 72, 7, 20],⟨areaIndex (1,6,8),true,(24577/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(24577/200000)⟩, ⟨areaIndex (3,5,8),true,(95167/500000)⟩, ⟨areaIndex (5,7,9),true,(124073/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(135193/1000000)⟩, ⟨areaIndex (5,7,9),true,(60967/500000)⟩, ⟨areaIndex (0,7,9),true,(132271/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(1043/10000)⟩, ⟨areaIndex (5,6,9),true,(86947/500000)⟩, ⟨areaIndex (3,6,8),true,(94991/500000)⟩,
   ⟨areaIndex (2,6,9),true,(87159/250000)⟩, ⟨areaIndex (4,5,7),true,(138651/1000000)⟩, ⟨areaIndex (3,5,6),true,(88889/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[1, 47, 55, 51, 23],⟨areaIndex (5,8,9),true,(77863/500000)⟩⟩, .regular ⟨.polynomial 23,[74, 89, 0, 100, 73, 90, 45],⟨areaIndex (1,8,9),true,(192073/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 90, 49, 24, 11, 91, 21],⟨areaIndex (0,3,6),true,(301041/1000000)⟩⟩, .regular ⟨.polynomial 25,[57, 9, 15, 95, 13, 0, 47],⟨areaIndex (4,6,7),true,(111163/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 92, 51, 95, 11, 93, 47],⟨areaIndex (5,8,9),true,(182991/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 102, 79, 94, 83, 89, 40],⟨areaIndex (0,7,8),true,(55027/500000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 73, 8, 28, 89, 75, 35],⟨areaIndex (0,7,9),true,(24091/125000)⟩⟩, .regular ⟨.polynomial 29,[81, 74, 9, 87, 79, 76, 36],⟨areaIndex (1,7,9),true,(173307/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 75, 15, 22, 61, 78, 37],⟨areaIndex (4,6,9),true,(56647/250000)⟩⟩, .regular ⟨.polynomial 31,[19, 76, 61, 80, 62, 78, 39],⟨areaIndex (5,7,9),true,(166769/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 77, 62, 80, 1, 79, 40],⟨areaIndex (6,7,9),true,(163091/1000000)⟩⟩, .regular ⟨.polynomial 33,[100, 74, 66, 105, 99, 75, 40],⟨areaIndex (0,8,9),true,(177091/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(177091/1000000)⟩, ⟨areaIndex (6,7,9),true,(163091/1000000)⟩, ⟨areaIndex (5,7,9),true,(166769/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(56647/250000)⟩, ⟨areaIndex (1,7,9),true,(173307/1000000)⟩, ⟨areaIndex (0,7,9),true,(24091/125000)⟩,
   ⟨areaIndex (0,7,8),true,(55027/500000)⟩, ⟨areaIndex (5,8,9),true,(182991/1000000)⟩, ⟨areaIndex (4,6,7),true,(111163/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(301041/1000000)⟩, ⟨areaIndex (1,8,9),true,(192073/1000000)⟩, ⟨areaIndex (5,8,9),true,(77863/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[59, 106, 0, 77, 93, 76, 40],⟨areaIndex (0,6,8),true,(15259/125000)⟩⟩, .regular ⟨.polynomial 35,[60, 84, 68, 78, 26, 77, 36],⟨areaIndex (2,5,9),true,(437751/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 23, 4, 84, 70, 79, 41],⟨areaIndex (3,5,9),true,(71251/200000)⟩⟩, .regular ⟨.polynomial 37,[79, 71, 10, 84, 1, 72, 34],⟨areaIndex (3,5,7),true,(202153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[115, 11, 105, 88, 113, 1, 55],⟨areaIndex (1,3,8),true,(7329/50000)⟩⟩, .regular ⟨.polynomial 39,[102, 64, 7, 4, 10, 68, 56],⟨areaIndex (6,7,8),true,(58413/500000)⟩⟩,
   .regular ⟨.polynomial 40,[98, 0, 87, 18, 96, 35, 41],⟨areaIndex (1,2,7),true,(188849/1000000)⟩⟩, .regular ⟨.polynomial 41,[88, 66, 75, 36, 86, 1, 42],⟨areaIndex (2,7,9),true,(101407/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[113, 67, 14, 29, 38, 9, 58],⟨areaIndex (2,7,8),true,(140477/1000000)⟩⟩, .regular ⟨.polynomial 43,[106, 68, 15, 28, 105, 10, 59],⟨areaIndex (5,7,8),true,(201717/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[101, 69, 95, 35, 5, 29, 53],⟨areaIndex (3,5,8),true,(144091/500000)⟩⟩, .regular ⟨.polynomial 45,[45, 75, 115, 3, 118, 79, 53],⟨areaIndex (0,7,9),true,(21199/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(21199/100000)⟩, ⟨areaIndex (3,5,8),true,(144091/500000)⟩, ⟨areaIndex (5,7,8),true,(201717/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(140477/1000000)⟩, ⟨areaIndex (2,7,9),true,(101407/1000000)⟩, ⟨areaIndex (1,2,7),true,(188849/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(58413/500000)⟩, ⟨areaIndex (1,3,8),true,(7329/50000)⟩, ⟨areaIndex (3,5,7),true,(202153/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(71251/200000)⟩, ⟨areaIndex (2,5,9),true,(437751/1000000)⟩, ⟨areaIndex (0,6,8),true,(15259/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[85, 4, 90, 80, 95, 76, 54],⟨areaIndex (5,7,9),true,(37563/200000)⟩⟩, .regular ⟨.polynomial 47,[31, 1, 81],⟨areaIndex (0,3,9),true,(40929/100000)⟩⟩,
   .regular ⟨.polynomial 48,[112, 13, 77],⟨areaIndex (0,5,8),true,(38509/125000)⟩⟩, .regular ⟨.polynomial 49,[0, 66, 22],⟨areaIndex (0,8,9),false,(194537/500000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 106, 97],⟨areaIndex (1,2,3),true,(374849/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 29, 37],⟨areaIndex (1,3,6),true,(459447/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[108, 22, 86],⟨areaIndex (1,3,9),true,(359307/1000000)⟩⟩, .regular ⟨.polynomial 53,[106, 31, 82],⟨areaIndex (1,5,8),true,(61777/200000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 64, 27],⟨areaIndex (1,8,9),false,(224141/500000)⟩⟩, .regular ⟨.polynomial 55,[33, 31, 80],⟨areaIndex (1,6,9),true,(203979/500000)⟩⟩,
   .regular ⟨.polynomial 56,[51, 13, 16],⟨areaIndex (2,6,7),true,(176551/500000)⟩⟩, .regular ⟨.polynomial 57,[19, 91, 10],⟨areaIndex (3,5,9),true,(60371/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(60371/125000)⟩, ⟨areaIndex (2,6,7),true,(176551/500000)⟩, ⟨areaIndex (1,6,9),true,(203979/500000)⟩,
   ⟨areaIndex (1,8,9),false,(224141/500000)⟩, ⟨areaIndex (1,5,8),true,(61777/200000)⟩, ⟨areaIndex (1,3,9),true,(359307/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(459447/1000000)⟩, ⟨areaIndex (1,2,3),true,(374849/1000000)⟩, ⟨areaIndex (0,8,9),false,(194537/500000)⟩,
   ⟨areaIndex (0,5,8),true,(38509/125000)⟩, ⟨areaIndex (0,3,9),true,(40929/100000)⟩, ⟨areaIndex (5,7,9),true,(37563/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[97],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[83, 106, 43, 130, 82, 81],⟨areaIndex (0,5,7),false,(19193/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[82, 15, 11, 127, 12, 121],⟨areaIndex (0,8,9),true,(108297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[83, 16, 12, 128, 137, 117, 113],⟨areaIndex (1,7,8),true,(165497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[84, 17, 13, 129, 136, 9, 112],⟨areaIndex (1,8,9),true,(250543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[83, 95, 127, 128, 138, 117, 9],⟨areaIndex (1,6,8),true,(127759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[4, 20, 36, 15, 4],⟨areaIndex (0,5,8),false,(455949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, true⟩,[0, 94, 30, 129, 82, 15],⟨areaIndex (0,6,9),false,(300227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,3,5, false⟩,[1, 95, 31, 130, 135, 21],⟨areaIndex (3,5,6),true,(40067/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[2, 96, 32, 131, 130, 23],⟨areaIndex (5,6,7),true,(182699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 8,3,5, false⟩,[2, 93, 7, 33, 137, 1, 10],⟨areaIndex (3,5,8),true,(167127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 8,5,7, true⟩,[3, 94, 8, 34, 132, 1, 22],⟨areaIndex (5,7,8),true,(26293/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26293/100000)⟩, ⟨areaIndex (3,5,8),true,(167127/500000)⟩, ⟨areaIndex (5,6,7),true,(182699/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(40067/200000)⟩, ⟨areaIndex (0,6,9),false,(300227/500000)⟩, ⟨areaIndex (0,5,8),false,(455949/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(127759/1000000)⟩, ⟨areaIndex (1,8,9),true,(250543/1000000)⟩, ⟨areaIndex (1,7,8),true,(165497/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(108297/500000)⟩, ⟨areaIndex (0,5,7),false,(19193/25000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[85, 117, 126, 29, 84, 83],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,6, false⟩,[86, 118, 127, 30, 19, 119],⟨areaIndex (3,6,7),true,(19321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[1, 2, 10, 18, 1],⟨areaIndex (1,5,8),false,(400339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,7, true⟩,[2, 3, 11, 19, 2],⟨areaIndex (1,7,8),false,(256951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,1,7, true⟩,[1, 103, 10, 127, 3, 0],⟨areaIndex (1,6,7),false,(503407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,1,9, true⟩,[2, 104, 11, 128, 85, 20],⟨areaIndex (1,6,9),false,(151873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,5, false⟩,[3, 105, 12, 129, 133, 7],⟨areaIndex (3,5,6),true,(130487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,5,7, true⟩,[4, 106, 13, 130, 129, 7],⟨areaIndex (5,6,7),true,(222297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,5,9, true⟩,[5, 107, 14, 131, 128, 51],⟨areaIndex (5,6,9),true,(203727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,3, true⟩,[89, 0, 23, 132, 94, 20, 124],⟨areaIndex (2,3,6),false,(30477/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,6), 8,2,3, false⟩,[5, 40, 18, 16, 29, 128, 127],⟨areaIndex (2,3,8),true,(355989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 8,3,5, false⟩,[5, 106, 18, 17, 138, 4, 23],⟨areaIndex (3,5,8),true,(388521/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(388521/1000000)⟩, ⟨areaIndex (2,3,8),true,(355989/1000000)⟩, ⟨areaIndex (2,3,6),false,(30477/40000)⟩,
   ⟨areaIndex (5,6,9),true,(203727/1000000)⟩, ⟨areaIndex (5,6,7),true,(222297/1000000)⟩, ⟨areaIndex (3,5,6),true,(130487/500000)⟩,
   ⟨areaIndex (1,6,9),false,(151873/250000)⟩, ⟨areaIndex (1,6,7),false,(503407/1000000)⟩, ⟨areaIndex (1,7,8),false,(256951/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(400339/1000000)⟩, ⟨areaIndex (3,6,7),true,(19321/125000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,6), 8,5,7, true⟩,[6, 107, 19, 18, 134, 4, 35],⟨areaIndex (5,7,8),true,(279527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[24, 1, 125, 2, 24],⟨areaIndex (3,5,8),false,(458011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,5,8, true⟩,[4, 12, 27, 131, 126, 0, 113],⟨areaIndex (5,7,8),false,(11159/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(11159/40000)⟩, ⟨areaIndex (3,5,8),false,(458011/1000000)⟩, ⟨areaIndex (5,7,8),true,(279527/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (5,7,8)) (low := (279527/1000000))
    (high := (11159/40000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmmStage0
