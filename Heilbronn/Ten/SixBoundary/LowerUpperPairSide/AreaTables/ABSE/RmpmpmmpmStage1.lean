module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((29407/100000),(7689/10000)), ((131741/1000000),(201211/500000)), ((50467/100000),(44061/50000)), ((79249/125000),(907/1000)), ((131741/1000000),(845889/1000000)), ((79249/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224741/1000000),(16091/25000)), ((1851/10000),(156111/250000)), ((114221/250000),(44061/50000)), ((11627/50000),(67581/100000)), ((825741/1000000),(1)), ((62043/500000),(67471/125000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(398665938217/500000000000)⟩, ⟨areaIndex (3,5,9),false,(799120087/1000000000)⟩, ⟨areaIndex (2,5,9),false,(9596683957/12500000000)⟩,
   ⟨areaIndex (2,3,5),false,(95306569/100000000)⟩, ⟨areaIndex (1,4,9),false,(868259/1000000)⟩, ⟨areaIndex (1,3,9),false,(339886063363/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(987748087/1000000000)⟩, ⟨areaIndex (1,3,4),false,(868259/1000000)⟩, ⟨areaIndex (1,2,3),false,(679777453/1000000000)⟩,
   ⟨areaIndex (0,4,9),false,(6638418717/7812500000)⟩, ⟨areaIndex (0,3,9),false,(391457/500000)⟩, ⟨areaIndex (0,2,9),false,(16331598839/25000000000)⟩,
   ⟨areaIndex (0,2,3),false,(445298241/500000000)⟩, ⟨areaIndex (0,1,9),false,(184678480297/250000000000)⟩, ⟨areaIndex (0,1,8),false,(66530628831/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(7434037763/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(15915789787/50000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(79249/125000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1142827291/10000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(169425832101/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (398665938217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (799120087/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9596683957/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95306569/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868259/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (339886063363/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (987748087/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (868259/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (679777453/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (6638418717/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (391457/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (16331598839/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (445298241/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (184678480297/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (66530628831/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7434037763/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (15915789787/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (79249/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1142827291/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (169425832101/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,1,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 4 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 0 3 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 0 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 9 1 2 3 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,7,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (4,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,3) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,5,8) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,8) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 1 3 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,3,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 8 9 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 8 9 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,2,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 57, 34],⟨areaIndex (0,3,7),false,(518597/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 38, 20],⟨areaIndex (1,4,8),false,(682259/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 39, 42, 40, 0],⟨areaIndex (1,7,9),true,(107277/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 33, 61, 37, 6],⟨areaIndex (0,2,7),true,(18989/200000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 37, 63, 46, 12],⟨areaIndex (0,3,8),true,(141303/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 38, 47, 40, 13],⟨areaIndex (3,5,8),true,(181681/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 28, 55, 40, 5],⟨areaIndex (2,7,9),true,(12639/125000)⟩⟩, .regular ⟨.polynomial 7,[47, 25, 46, 26, 7],⟨areaIndex (1,8,9),true,(4723/40000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 53, 27, 52, 28, 50, 13],⟨areaIndex (4,5,8),true,(163077/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 67, 58, 44, 63, 39, 11],⟨areaIndex (0,3,7),true,(151661/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 1, 65, 41, 68, 34, 13],⟨areaIndex (0,4,8),true,(68449/500000)⟩⟩, .regular ⟨.polynomial 11,[58, 29, 44, 50, 53, 39, 12],⟨areaIndex (1,2,8),true,(101983/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(101983/1000000)⟩, ⟨areaIndex (0,4,8),true,(68449/500000)⟩, ⟨areaIndex (0,3,7),true,(151661/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(163077/1000000)⟩, ⟨areaIndex (1,8,9),true,(4723/40000)⟩, ⟨areaIndex (2,7,9),true,(12639/125000)⟩,
   ⟨areaIndex (3,5,8),true,(181681/1000000)⟩, ⟨areaIndex (0,3,8),true,(141303/1000000)⟩, ⟨areaIndex (0,2,7),true,(18989/200000)⟩,
   ⟨areaIndex (1,7,9),true,(107277/1000000)⟩, ⟨areaIndex (1,4,8),false,(682259/1000000)⟩, ⟨areaIndex (0,3,7),false,(518597/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 61, 67, 9, 74, 34, 28],⟨areaIndex (5,7,9),true,(23017/200000)⟩⟩, .regular ⟨.polynomial 13,[9, 62, 6],⟨areaIndex (0,2,9),true,(289057/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 62, 35],⟨areaIndex (0,3,9),true,(327303/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 57, 48],⟨areaIndex (1,2,3),true,(287983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 8, 37],⟨areaIndex (1,3,9),true,(12163/40000)⟩⟩, .regular ⟨.polynomial 17,[11, 38, 35],⟨areaIndex (3,5,9),true,(367681/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 37, 36],⟨areaIndex (4,5,9),true,(349077/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(287983/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[57],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[36, 60, 72, 83, 8, 68, 48],⟨areaIndex (2,7,9),true,(24081/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[34, 0, 72, 19, 78, 58, 5],⟨areaIndex (3,5,7),true,(218481/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(218481/1000000)⟩, ⟨areaIndex (2,7,9),true,(24081/200000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(287983/1000000)⟩, ⟨areaIndex (4,5,9),true,(349077/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(367681/1000000)⟩, ⟨areaIndex (1,3,9),true,(12163/40000)⟩, ⟨areaIndex (1,2,3),true,(287983/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(327303/1000000)⟩, ⟨areaIndex (0,2,9),true,(289057/1000000)⟩, ⟨areaIndex (5,7,9),true,(23017/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[35, 1, 73, 20, 75, 53, 42],⟨areaIndex (5,7,8),true,(119479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[35, 46, 73, 20, 89, 9, 71],⟨areaIndex (1,2,8),true,(116161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[35, 45, 74, 15, 41, 39],⟨areaIndex (0,1,8),false,(132257/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[35, 60, 69, 1, 7, 6],⟨areaIndex (2,5,8),false,(619429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[7, 4, 58, 62, 8, 72],⟨areaIndex (1,5,7),true,(134377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 4, 56, 59, 93, 91, 89],⟨areaIndex (0,1,7),true,(4837/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 5, 57, 60, 66, 55, 54],⟨areaIndex (3,4,7),true,(32219/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[32, 49, 52, 25, 21, 83, 80],⟨areaIndex (0,7,8),true,(49913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[33, 50, 53, 26, 16, 12, 78],⟨areaIndex (1,2,8),true,(138383/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 56],⟨areaIndex (0,2,3),true,(174919/250000)⟩⟩,
   .regular ⟨.polynomial 23,[57, 9],⟨areaIndex (2,3,5),true,(719329/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 3, 73],⟨areaIndex (0,1,8),true,(313751/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(313751/1000000)⟩, ⟨areaIndex (2,3,5),true,(719329/1000000)⟩, ⟨areaIndex (0,2,3),true,(174919/250000)⟩,
   ⟨areaIndex (1,2,8),true,(138383/1000000)⟩, ⟨areaIndex (0,7,8),true,(49913/500000)⟩, ⟨areaIndex (3,4,7),true,(32219/250000)⟩,
   ⟨areaIndex (0,1,7),true,(4837/40000)⟩, ⟨areaIndex (1,5,7),true,(134377/1000000)⟩, ⟨areaIndex (2,5,8),false,(619429/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(132257/200000)⟩, ⟨areaIndex (1,2,8),true,(116161/1000000)⟩, ⟨areaIndex (5,7,8),true,(119479/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[3, 78, 69],⟨areaIndex (1,2,3),true,(324383/1000000)⟩⟩, .regular ⟨.polynomial 26,[80, 78, 6],⟨areaIndex (1,3,4),true,(78719/250000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 76, 13],⟨areaIndex (1,5,8),true,(43357/125000)⟩⟩, .regular ⟨.polynomial 28,[69, 66, 14],⟨areaIndex (2,5,8),true,(305479/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[70, 17, 27],⟨areaIndex (2,5,9),true,(32849/100000)⟩⟩, .regular ⟨.polynomial 3,[7, 71, 99, 75, 20],⟨areaIndex (0,2,7),true,(100349/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 2, 22, 75, 21],⟨areaIndex (1,2,8),true,(138781/1000000)⟩⟩, .regular ⟨.polynomial 5,[87, 76, 85, 8, 51],⟨areaIndex (3,5,8),true,(185147/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[106, 9, 99, 24, 50],⟨areaIndex (0,2,5),true,(47421/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 70, 98, 10, 23],⟨areaIndex (0,3,5),true,(105017/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 8, 65, 90, 27, 88, 51],⟨areaIndex (4,5,8),true,(44393/250000)⟩⟩, .regular ⟨.polynomial 9,[69, 2, 96, 12, 32, 77, 49],⟨areaIndex (0,3,7),true,(129/800)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(129/800)⟩, ⟨areaIndex (4,5,8),true,(44393/250000)⟩, ⟨areaIndex (0,3,5),true,(105017/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47421/500000)⟩, ⟨areaIndex (3,5,8),true,(185147/1000000)⟩, ⟨areaIndex (1,2,8),true,(138781/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(100349/1000000)⟩, ⟨areaIndex (2,5,9),true,(32849/100000)⟩, ⟨areaIndex (2,5,8),true,(305479/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(43357/125000)⟩, ⟨areaIndex (1,3,4),true,(78719/250000)⟩, ⟨areaIndex (1,2,3),true,(324383/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[91, 7, 70, 28, 31, 78, 27],⟨areaIndex (1,7,9),true,(76723/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 2, 3, 80, 4, 73, 28],⟨areaIndex (0,4,8),true,(78737/500000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 99, 4, 1, 112, 72, 66],⟨areaIndex (5,7,9),true,(122529/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 3, 94],⟨areaIndex (0,1,3),true,(15007/40000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 101, 29],⟨areaIndex (0,2,9),true,(156877/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 95, 86],⟨areaIndex (1,2,3),true,(324781/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 5, 3],⟨areaIndex (1,5,9),true,(25647/62500)⟩⟩, .regular ⟨.polynomial 17,[11, 76, 73],⟨areaIndex (3,5,9),true,(371147/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 75, 74],⟨areaIndex (4,5,9),true,(90893/250000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(324781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[31, 96, 26, 28, 5, 104, 84],⟨areaIndex (2,7,9),true,(24809/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[32, 97, 27, 29, 115, 21, 83],⟨areaIndex (3,4,7),true,(64743/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(64743/500000)⟩, ⟨areaIndex (2,7,9),true,(24809/200000)⟩, ⟨areaIndex (1,2,5),true,(324781/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(90893/250000)⟩, ⟨areaIndex (3,5,9),true,(371147/1000000)⟩, ⟨areaIndex (1,5,9),true,(25647/62500)⟩,
   ⟨areaIndex (1,2,3),true,(324781/1000000)⟩, ⟨areaIndex (0,2,9),true,(156877/500000)⟩, ⟨areaIndex (0,1,3),true,(15007/40000)⟩,
   ⟨areaIndex (5,7,9),true,(122529/1000000)⟩, ⟨areaIndex (0,4,8),true,(78737/500000)⟩, ⟨areaIndex (1,7,9),true,(76723/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[73, 11, 109, 30, 111, 21, 78],⟨areaIndex (5,7,8),true,(124959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[72, 2, 110, 19, 15, 26, 5],⟨areaIndex (3,5,7),true,(29169/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[71, 81, 110, 12, 77, 75],⟨areaIndex (0,1,8),false,(661171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[71, 96, 105, 20, 11, 29],⟨areaIndex (0,3,8),true,(147049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[72, 97, 106, 21, 6, 43],⟨areaIndex (2,5,8),false,(122879/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[72, 5, 106, 108, 127, 19, 118],⟨areaIndex (0,5,7),true,(94287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[45, 4, 96, 100, 8, 110],⟨areaIndex (1,5,7),true,(74283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[46, 5, 97, 101, 46],⟨areaIndex (2,3,7),false,(72581/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[0, 91, 95, 101, 23, 22, 2],⟨areaIndex (0,5,8),true,(48047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 8, 96, 99, 133, 131, 33],⟨areaIndex (0,1,7),true,(63207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 97, 100, 106, 95, 94],⟨areaIndex (3,4,7),true,(130829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[72, 89, 92, 27, 23, 5, 120],⟨areaIndex (0,7,8),true,(25273/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25273/250000)⟩, ⟨areaIndex (3,4,7),true,(130829/1000000)⟩, ⟨areaIndex (0,1,7),true,(63207/500000)⟩,
   ⟨areaIndex (0,5,8),true,(48047/500000)⟩, ⟨areaIndex (2,3,7),false,(72581/125000)⟩, ⟨areaIndex (1,5,7),true,(74283/500000)⟩,
   ⟨areaIndex (0,5,7),true,(94287/1000000)⟩, ⟨areaIndex (2,5,8),false,(122879/200000)⟩, ⟨areaIndex (0,3,8),true,(147049/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(661171/1000000)⟩, ⟨areaIndex (3,5,7),true,(29169/125000)⟩, ⟨areaIndex (5,7,8),true,(124959/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[73, 90, 93, 28, 18, 14, 118],⟨areaIndex (1,2,8),true,(36737/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, false⟩,[73, 91, 92, 26, 113, 18],⟨areaIndex (1,8,9),true,(12881/100000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 97],⟨areaIndex (0,2,3),true,(350471/500000)⟩⟩, .regular ⟨.polynomial 23,[98, 14],⟨areaIndex (2,3,5),true,(724809/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 124, 97],⟨areaIndex (0,3,9),true,(333049/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 119, 110],⟨areaIndex (1,2,3),true,(83237/250000)⟩⟩,
   .regular ⟨.polynomial 26,[121, 119, 7],⟨areaIndex (1,3,4),true,(316829/1000000)⟩⟩, .regular ⟨.polynomial 37,[121, 5, 100],⟨areaIndex (1,3,9),true,(31481/100000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 118, 19],⟨areaIndex (1,5,8),true,(14661/40000)⟩⟩, .regular ⟨.polynomial 28,[111, 108, 20],⟨areaIndex (2,5,8),true,(310959/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[112, 23, 31],⟨areaIndex (2,5,9),true,(169787/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 113, 38, 117, 62],⟨areaIndex (0,2,7),true,(20209/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20209/200000)⟩, ⟨areaIndex (2,5,9),true,(169787/500000)⟩, ⟨areaIndex (2,5,8),true,(310959/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(14661/40000)⟩, ⟨areaIndex (1,3,9),true,(31481/100000)⟩, ⟨areaIndex (1,3,4),true,(316829/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(83237/250000)⟩, ⟨areaIndex (0,3,9),true,(333049/1000000)⟩, ⟨areaIndex (2,3,5),true,(724809/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(350471/500000)⟩, ⟨areaIndex (1,8,9),true,(12881/100000)⟩, ⟨areaIndex (1,2,8),true,(36737/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[6, 2, 26, 117, 63],⟨areaIndex (1,2,8),true,(2949/20000)⟩⟩, .regular ⟨.polynomial 5,[129, 118, 127, 9, 93],⟨areaIndex (3,5,8),true,(23237/125000)⟩⟩,
   .regular ⟨.polynomial 31,[148, 10, 40, 28, 92],⟨areaIndex (0,2,5),true,(102773/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 112, 140, 11, 65],⟨areaIndex (0,3,5),true,(106747/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[106, 9, 107, 132, 31, 130, 93],⟨areaIndex (4,5,8),true,(89911/500000)⟩⟩, .regular ⟨.polynomial 9,[111, 2, 138, 13, 12, 119, 91],⟨areaIndex (0,3,7),true,(41373/250000)⟩⟩,
   .regular ⟨.polynomial 33,[133, 7, 112, 32, 10, 120, 69],⟨areaIndex (1,7,9),true,(83501/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 2, 3, 122, 4, 115, 70],⟨areaIndex (0,4,8),true,(40113/250000)⟩⟩,
   .regular ⟨.polynomial 12,[136, 141, 4, 1, 154, 114, 108],⟨areaIndex (5,7,9),true,(62303/500000)⟩⟩, .regular ⟨.polynomial 38,[18, 111, 5, 119, 6, 114, 72],⟨areaIndex (0,8,9),true,(46677/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 112, 138, 120, 36, 115, 73],⟨areaIndex (1,8,9),true,(132447/1000000)⟩⟩, .regular ⟨.polynomial 34,[25, 5, 138],⟨areaIndex (0,1,3),true,(192453/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(192453/500000)⟩, ⟨areaIndex (1,8,9),true,(132447/1000000)⟩, ⟨areaIndex (0,8,9),true,(46677/500000)⟩,
   ⟨areaIndex (5,7,9),true,(62303/500000)⟩, ⟨areaIndex (0,4,8),true,(40113/250000)⟩, ⟨areaIndex (1,7,9),true,(83501/500000)⟩,
   ⟨areaIndex (0,3,7),true,(41373/250000)⟩, ⟨areaIndex (4,5,8),true,(89911/500000)⟩, ⟨areaIndex (0,3,5),true,(106747/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(102773/1000000)⟩, ⟨areaIndex (3,5,8),true,(23237/125000)⟩, ⟨areaIndex (1,2,8),true,(2949/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[26, 145, 5],⟨areaIndex (0,1,9),true,(24151/62500)⟩⟩, .regular ⟨.polynomial 13,[13, 146, 38],⟨areaIndex (0,2,9),true,(31809/100000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 140, 131],⟨areaIndex (1,2,3),true,(6669/20000)⟩⟩, .regular ⟨.polynomial 16,[141, 4, 120],⟨areaIndex (1,3,9),true,(318447/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 121, 118],⟨areaIndex (3,5,9),true,(46487/125000)⟩⟩, .regular ⟨.polynomial 18,[12, 120, 119],⟨areaIndex (4,5,9),true,(182911/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(6669/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[40, 141, 31, 33, 5, 149, 129],⟨areaIndex (2,7,9),true,(124661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[117, 13, 153, 34, 35, 23, 122],⟨areaIndex (5,7,8),true,(64067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[116, 1, 154, 21, 17, 29, 4],⟨areaIndex (3,5,7),true,(58937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[115, 125, 12, 14, 121, 119],⟨areaIndex (0,1,8),false,(132231/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[115, 140, 149, 22, 11, 32],⟨areaIndex (0,3,8),true,(74277/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(74277/500000)⟩, ⟨areaIndex (0,1,8),false,(132231/200000)⟩, ⟨areaIndex (3,5,7),true,(58937/250000)⟩,
   ⟨areaIndex (5,7,8),true,(64067/500000)⟩, ⟨areaIndex (2,7,9),true,(124661/1000000)⟩, ⟨areaIndex (1,2,5),true,(6669/20000)⟩,
   ⟨areaIndex (4,5,9),true,(182911/500000)⟩, ⟨areaIndex (3,5,9),true,(46487/125000)⟩, ⟨areaIndex (1,3,9),true,(318447/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6669/20000)⟩, ⟨areaIndex (0,2,9),true,(31809/100000)⟩, ⟨areaIndex (0,1,9),true,(24151/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[116, 141, 150, 23, 5, 87],⟨areaIndex (2,5,8),false,(613209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[116, 38, 150, 152, 171, 21, 162],⟨areaIndex (0,5,7),true,(11809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[89, 4, 140, 144, 7, 154],⟨areaIndex (1,5,7),true,(151677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[90, 5, 141, 145, 90],⟨areaIndex (2,3,7),false,(144563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[0, 135, 139, 145, 25, 24, 2],⟨areaIndex (0,5,8),true,(97781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 8, 140, 143, 149, 138, 137],⟨areaIndex (3,4,7),true,(26373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[116, 21, 10, 144, 178, 176, 17],⟨areaIndex (0,1,7),true,(128543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[116, 133, 136, 29, 25, 5, 164],⟨areaIndex (0,7,8),true,(101607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[117, 134, 137, 30, 17, 13, 162],⟨areaIndex (1,2,8),true,(74483/500000)⟩⟩, .regular ⟨.polynomial 22,[1, 140],⟨areaIndex (0,2,3),true,(701457/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[141, 13],⟨areaIndex (2,3,5),true,(45499/62500)⟩⟩, .regular ⟨.polynomial 36,[11, 25, 140],⟨areaIndex (0,3,9),true,(83727/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(83727/250000)⟩, ⟨areaIndex (2,3,5),true,(45499/62500)⟩, ⟨areaIndex (0,2,3),true,(701457/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(74483/500000)⟩, ⟨areaIndex (0,7,8),true,(101607/1000000)⟩, ⟨areaIndex (0,1,7),true,(128543/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26373/200000)⟩, ⟨areaIndex (0,5,8),true,(97781/1000000)⟩, ⟨areaIndex (2,3,7),false,(144563/250000)⟩,
   ⟨areaIndex (1,5,7),true,(151677/1000000)⟩, ⟨areaIndex (0,5,7),true,(11809/125000)⟩, ⟨areaIndex (2,5,8),false,(613209/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[3, 162, 153],⟨areaIndex (1,2,3),true,(167483/500000)⟩⟩, .regular ⟨.polynomial 26,[164, 162, 7],⟨areaIndex (1,3,4),true,(63573/200000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 160, 17],⟨areaIndex (1,5,8),true,(372811/1000000)⟩⟩, .regular ⟨.polynomial 28,[153, 150, 18],⟨areaIndex (2,5,8),true,(157067/500000)⟩⟩,
   .regular ⟨.polynomial 29,[154, 20, 31],⟨areaIndex (2,5,9),true,(342267/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 155, 38, 159, 104],⟨areaIndex (0,2,7),true,(51769/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 2, 23, 159, 105],⟨areaIndex (1,2,8),true,(37551/250000)⟩⟩, .regular ⟨.polynomial 5,[171, 160, 169, 8, 135],⟨areaIndex (3,5,8),true,(186331/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[190, 9, 40, 25, 134],⟨areaIndex (0,2,5),true,(52289/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 154, 182, 10, 107],⟨areaIndex (0,3,5),true,(10739/100000)⟩⟩,
   .regular ⟨.polynomial 8,[148, 8, 149, 174, 28, 172, 135],⟨areaIndex (4,5,8),true,(11267/62500)⟩⟩, .regular ⟨.polynomial 9,[153, 2, 180, 12, 11, 161, 133],⟨areaIndex (0,3,7),true,(83379/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(83379/500000)⟩, ⟨areaIndex (4,5,8),true,(11267/62500)⟩, ⟨areaIndex (0,3,5),true,(10739/100000)⟩,
   ⟨areaIndex (0,2,5),true,(52289/500000)⟩, ⟨areaIndex (3,5,8),true,(186331/1000000)⟩, ⟨areaIndex (1,2,8),true,(37551/250000)⟩,
   ⟨areaIndex (0,2,7),true,(51769/500000)⟩, ⟨areaIndex (2,5,9),true,(342267/1000000)⟩, ⟨areaIndex (2,5,8),true,(157067/500000)⟩,
   ⟨areaIndex (1,5,8),true,(372811/1000000)⟩, ⟨areaIndex (1,3,4),true,(63573/200000)⟩, ⟨areaIndex (1,2,3),true,(167483/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[175, 7, 154, 29, 32, 162, 111],⟨areaIndex (1,7,9),true,(85159/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 2, 3, 164, 4, 157, 112],⟨areaIndex (0,4,8),true,(161153/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[178, 183, 4, 1, 196, 156, 150],⟨areaIndex (5,7,9),true,(125169/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 153, 5, 161, 6, 156, 114],⟨areaIndex (0,8,9),true,(46829/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 154, 180, 162, 33, 157, 115],⟨areaIndex (1,8,9),true,(133543/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 5, 180],⟨areaIndex (0,1,3),true,(388301/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 187, 5],⟨areaIndex (0,1,9),true,(391861/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 188, 35],⟨areaIndex (0,2,9),true,(321199/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 182, 173],⟨areaIndex (1,2,3),true,(84051/250000)⟩⟩, .regular ⟨.polynomial 16,[183, 4, 162],⟨areaIndex (1,3,9),true,(319543/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 163, 160],⟨areaIndex (3,5,9),true,(372331/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 162, 161],⟨areaIndex (4,5,9),true,(5723/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(5723/15625)⟩, ⟨areaIndex (3,5,9),true,(372331/1000000)⟩, ⟨areaIndex (1,3,9),true,(319543/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(84051/250000)⟩, ⟨areaIndex (0,2,9),true,(321199/1000000)⟩, ⟨areaIndex (0,1,9),true,(391861/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(388301/1000000)⟩, ⟨areaIndex (1,8,9),true,(133543/1000000)⟩, ⟨areaIndex (0,8,9),true,(46829/500000)⟩,
   ⟨areaIndex (5,7,9),true,(125169/1000000)⟩, ⟨areaIndex (0,4,8),true,(161153/1000000)⟩, ⟨areaIndex (1,7,9),true,(85159/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(84051/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[38, 183, 29, 30, 5, 191, 171],⟨areaIndex (2,7,9),true,(125099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[159, 13, 195, 31, 33, 23, 164],⟨areaIndex (5,7,8),true,(8083/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[158, 1, 196, 21, 17, 28, 4],⟨areaIndex (3,5,7),true,(23773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[157, 167, 12, 14, 163, 161],⟨areaIndex (0,1,8),false,(661151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[157, 182, 191, 22, 11, 31],⟨areaIndex (0,3,8),true,(149089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[158, 183, 192, 23, 5, 129],⟨areaIndex (2,5,8),false,(19151/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[158, 37, 192, 194, 213, 21, 204],⟨areaIndex (0,5,7),true,(94541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[131, 4, 182, 186, 7, 196],⟨areaIndex (1,5,7),true,(153127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[132, 5, 183, 187, 132],⟨areaIndex (2,3,7),false,(57627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[133, 26, 30, 187, 13, 9],⟨areaIndex (1,2,8),true,(30183/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 178, 182, 188, 26, 25, 3],⟨areaIndex (0,5,8),true,(49117/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(49117/500000)⟩, ⟨areaIndex (1,2,8),true,(30183/200000)⟩, ⟨areaIndex (2,3,7),false,(57627/100000)⟩,
   ⟨areaIndex (1,5,7),true,(153127/1000000)⟩, ⟨areaIndex (0,5,7),true,(94541/1000000)⟩, ⟨areaIndex (2,5,8),false,(19151/31250)⟩,
   ⟨areaIndex (0,3,8),true,(149089/1000000)⟩, ⟨areaIndex (0,1,8),false,(661151/1000000)⟩, ⟨areaIndex (3,5,7),true,(23773/100000)⟩,
   ⟨areaIndex (5,7,8),true,(8083/62500)⟩, ⟨areaIndex (2,7,9),true,(125099/1000000)⟩, ⟨areaIndex (1,2,5),true,(84051/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 183, 186, 192, 181, 180],⟨areaIndex (3,4,7),true,(33063/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[159, 22, 11, 187, 221, 219, 18],⟨areaIndex (0,1,7),true,(64601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[159, 176, 179, 30, 26, 6, 207],⟨areaIndex (0,7,8),true,(101763/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 182],⟨areaIndex (0,2,3),true,(701613/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[183, 13],⟨areaIndex (2,3,5),true,(364589/500000)⟩⟩, .regular ⟨.polynomial 36,[11, 25, 182],⟨areaIndex (0,3,9),true,(335747/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 204, 195],⟨areaIndex (1,2,3),true,(67383/200000)⟩⟩, .regular ⟨.polynomial 26,[206, 204, 6],⟨areaIndex (1,3,4),true,(79563/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 202, 17],⟨areaIndex (1,5,8),true,(75091/200000)⟩⟩, .regular ⟨.polynomial 28,[195, 192, 18],⟨areaIndex (2,5,8),true,(4927/15625)⟩⟩,
   .regular ⟨.polynomial 29,[196, 20, 31],⟨areaIndex (2,5,9),true,(85817/250000)⟩⟩, .regular ⟨.polynomial 3,[7, 197, 38, 201, 146],⟨areaIndex (0,2,7),true,(104109/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(104109/1000000)⟩, ⟨areaIndex (2,5,9),true,(85817/250000)⟩, ⟨areaIndex (2,5,8),true,(4927/15625)⟩,
   ⟨areaIndex (1,5,8),true,(75091/200000)⟩, ⟨areaIndex (1,3,4),true,(79563/250000)⟩, ⟨areaIndex (1,2,3),true,(67383/200000)⟩,
   ⟨areaIndex (0,3,9),true,(335747/1000000)⟩, ⟨areaIndex (2,3,5),true,(364589/500000)⟩, ⟨areaIndex (0,2,3),true,(701613/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101763/1000000)⟩, ⟨areaIndex (0,1,7),true,(64601/500000)⟩, ⟨areaIndex (3,4,7),true,(33063/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[5, 2, 23, 201, 147],⟨areaIndex (1,2,8),true,(37901/250000)⟩⟩, .regular ⟨.polynomial 5,[213, 202, 211, 8, 177],⟨areaIndex (3,5,8),true,(93247/500000)⟩⟩,
   .regular ⟨.polynomial 31,[232, 9, 40, 25, 176],⟨areaIndex (0,2,5),true,(105207/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 196, 224, 10, 149],⟨areaIndex (0,3,5),true,(861/8000)⟩⟩,
   .regular ⟨.polynomial 8,[190, 8, 191, 216, 28, 214, 177],⟨areaIndex (4,5,8),true,(90193/500000)⟩⟩, .regular ⟨.polynomial 9,[195, 2, 222, 12, 11, 203, 175],⟨areaIndex (0,3,7),true,(167233/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[217, 7, 196, 29, 32, 204, 153],⟨areaIndex (1,7,9),true,(8569/50000)⟩⟩, .regular ⟨.polynomial 10,[15, 2, 3, 206, 4, 199, 154],⟨areaIndex (0,4,8),true,(161361/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[220, 225, 4, 1, 238, 198, 192],⟨areaIndex (5,7,9),true,(31339/250000)⟩⟩, .regular ⟨.polynomial 38,[17, 195, 5, 203, 6, 198, 156],⟨areaIndex (0,8,9),true,(93763/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 196, 222, 204, 33, 199, 157],⟨areaIndex (1,8,9),true,(5361/40000)⟩⟩, .regular ⟨.polynomial 34,[21, 5, 222],⟨areaIndex (0,1,3),true,(77887/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(77887/200000)⟩, ⟨areaIndex (1,8,9),true,(5361/40000)⟩, ⟨areaIndex (0,8,9),true,(93763/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(31339/250000)⟩, ⟨areaIndex (0,4,8),true,(161361/1000000)⟩, ⟨areaIndex (1,7,9),true,(8569/50000)⟩,
   ⟨areaIndex (0,3,7),true,(167233/1000000)⟩, ⟨areaIndex (4,5,8),true,(90193/500000)⟩, ⟨areaIndex (0,3,5),true,(861/8000)⟩,
   ⟨areaIndex (0,2,5),true,(105207/1000000)⟩, ⟨areaIndex (3,5,8),true,(93247/500000)⟩, ⟨areaIndex (1,2,8),true,(37901/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[22, 229, 5],⟨areaIndex (0,1,9),true,(196791/500000)⟩⟩, .regular ⟨.polynomial 13,[13, 230, 35],⟨areaIndex (0,2,9),true,(10069/31250)⟩⟩,
   .regular ⟨.polynomial 15,[13, 224, 215],⟨areaIndex (1,2,3),true,(84401/250000)⟩⟩, .regular ⟨.polynomial 16,[225, 4, 204],⟨areaIndex (1,3,9),true,(12801/40000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 205, 202],⟨areaIndex (3,5,9),true,(186247/500000)⟩⟩, .regular ⟨.polynomial 18,[12, 204, 203],⟨areaIndex (4,5,9),true,(183193/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(84401/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[38, 225, 28, 29, 5, 233, 213],⟨areaIndex (2,7,9),true,(125241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[201, 13, 237, 30, 32, 23, 206],⟨areaIndex (5,7,8),true,(129773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[200, 1, 238, 21, 17, 28, 4],⟨areaIndex (3,5,7),true,(119161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[199, 209, 12, 14, 205, 203],⟨areaIndex (0,1,8),false,(13223/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[199, 224, 233, 22, 11, 31],⟨areaIndex (0,3,8),true,(29853/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(29853/200000)⟩, ⟨areaIndex (0,1,8),false,(13223/20000)⟩, ⟨areaIndex (3,5,7),true,(119161/500000)⟩,
   ⟨areaIndex (5,7,8),true,(129773/1000000)⟩, ⟨areaIndex (2,7,9),true,(125241/1000000)⟩, ⟨areaIndex (1,2,5),true,(84401/250000)⟩,
   ⟨areaIndex (4,5,9),true,(183193/500000)⟩, ⟨areaIndex (3,5,9),true,(186247/500000)⟩, ⟨areaIndex (1,3,9),true,(12801/40000)⟩,
   ⟨areaIndex (1,2,3),true,(84401/250000)⟩, ⟨areaIndex (0,2,9),true,(10069/31250)⟩, ⟨areaIndex (0,1,9),true,(196791/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[200, 225, 234, 23, 5, 171],⟨areaIndex (2,5,8),false,(612641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[200, 36, 234, 236, 255, 21, 246],⟨areaIndex (0,5,7),true,(47283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[173, 4, 224, 228, 7, 238],⟨areaIndex (1,5,7),true,(30743/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[174, 5, 225, 229, 174],⟨areaIndex (2,3,7),false,(287839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[175, 26, 30, 229, 13, 9],⟨areaIndex (1,2,8),true,(37997/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 220, 224, 230, 26, 25, 3],⟨areaIndex (0,5,8),true,(49197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 225, 228, 234, 223, 222],⟨areaIndex (3,4,7),true,(132399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[201, 22, 11, 229, 263, 261, 18],⟨areaIndex (0,1,7),true,(129411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[201, 218, 221, 30, 26, 6, 249],⟨areaIndex (0,7,8),true,(101821/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 224],⟨areaIndex (0,2,3),true,(701671/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[225, 13],⟨areaIndex (2,3,5),true,(729623/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 25, 224],⟨areaIndex (0,3,9),true,(84007/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(84007/250000)⟩, ⟨areaIndex (2,3,5),true,(729623/1000000)⟩, ⟨areaIndex (0,2,3),true,(701671/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101821/1000000)⟩, ⟨areaIndex (0,1,7),true,(129411/1000000)⟩, ⟨areaIndex (3,4,7),true,(132399/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49197/500000)⟩, ⟨areaIndex (1,2,8),true,(37997/250000)⟩, ⟨areaIndex (2,3,7),false,(287839/500000)⟩,
   ⟨areaIndex (1,5,7),true,(30743/200000)⟩, ⟨areaIndex (0,5,7),true,(47283/500000)⟩, ⟨areaIndex (2,5,8),false,(612641/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[7, 246, 237],⟨areaIndex (1,2,3),true,(84497/250000)⟩⟩, .regular ⟨.polynomial 26,[248, 246, 6],⟨areaIndex (1,3,4),true,(318399/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 244, 17],⟨areaIndex (1,5,8),true,(47061/125000)⟩⟩, .regular ⟨.polynomial 28,[237, 234, 18],⟨areaIndex (2,5,8),true,(315773/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[238, 20, 31],⟨areaIndex (2,5,9),true,(343597/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 239, 38, 243, 188],⟨areaIndex (0,2,7),true,(26077/250000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 2, 23, 243, 189],⟨areaIndex (1,2,8),true,(152287/1000000)⟩⟩, .regular ⟨.polynomial 5,[255, 244, 253, 8, 219],⟨areaIndex (3,5,8),true,(37311/200000)⟩⟩,
   .regular ⟨.polynomial 31,[274, 9, 40, 25, 218],⟨areaIndex (0,2,5),true,(105481/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 238, 266, 10, 191],⟨areaIndex (0,3,5),true,(107717/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[232, 8, 233, 258, 28, 256, 219],⟨areaIndex (4,5,8),true,(90211/500000)⟩⟩, .regular ⟨.polynomial 9,[237, 2, 264, 12, 11, 245, 217],⟨areaIndex (0,3,7),true,(8371/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(8371/50000)⟩, ⟨areaIndex (4,5,8),true,(90211/500000)⟩, ⟨areaIndex (0,3,5),true,(107717/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(105481/1000000)⟩, ⟨areaIndex (3,5,8),true,(37311/200000)⟩, ⟨areaIndex (1,2,8),true,(152287/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26077/250000)⟩, ⟨areaIndex (2,5,9),true,(343597/1000000)⟩, ⟨areaIndex (2,5,8),true,(315773/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(47061/125000)⟩, ⟨areaIndex (1,3,4),true,(318399/1000000)⟩, ⟨areaIndex (1,2,3),true,(84497/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[259, 7, 238, 29, 32, 246, 195],⟨areaIndex (1,7,9),true,(85947/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 2, 3, 248, 4, 241, 196],⟨areaIndex (0,4,8),true,(80719/500000)⟩⟩,
   .regular ⟨.polynomial 12,[262, 267, 4, 1, 280, 240, 234],⟨areaIndex (5,7,9),true,(62721/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 237, 5, 245, 6, 240, 198],⟨areaIndex (0,8,9),true,(46903/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 238, 264, 246, 33, 241, 199],⟨areaIndex (1,8,9),true,(134279/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 5, 264],⟨areaIndex (0,1,3),true,(389831/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 271, 5],⟨areaIndex (0,1,9),true,(78861/200000)⟩⟩, .regular ⟨.polynomial 13,[13, 272, 35],⟨areaIndex (0,2,9),true,(322549/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 266, 257],⟨areaIndex (1,2,3),true,(338287/1000000)⟩⟩, .regular ⟨.polynomial 16,[267, 4, 246],⟨areaIndex (1,3,9),true,(320279/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 247, 244],⟨areaIndex (3,5,9),true,(74511/200000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(338287/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(338287/1000000)⟩, ⟨areaIndex (3,5,9),true,(74511/200000)⟩, ⟨areaIndex (1,3,9),true,(320279/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(338287/1000000)⟩, ⟨areaIndex (0,2,9),true,(322549/1000000)⟩, ⟨areaIndex (0,1,9),true,(78861/200000)⟩,
   ⟨areaIndex (0,1,3),true,(389831/1000000)⟩, ⟨areaIndex (1,8,9),true,(134279/1000000)⟩, ⟨areaIndex (0,8,9),true,(46903/500000)⟩,
   ⟨areaIndex (5,7,9),true,(62721/500000)⟩, ⟨areaIndex (0,4,8),true,(80719/500000)⟩, ⟨areaIndex (1,7,9),true,(85947/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[37, 266, 27, 28, 4, 274, 254],⟨areaIndex (2,7,9),true,(125289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[242, 12, 278, 29, 31, 22, 247],⟨areaIndex (5,7,8),true,(16243/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[241, 1, 279, 20, 16, 27, 3],⟨areaIndex (3,5,7),true,(11927/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[240, 250, 11, 13, 246, 244],⟨areaIndex (0,1,8),false,(661149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[240, 265, 274, 21, 10, 30],⟨areaIndex (0,3,8),true,(149327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[241, 266, 275, 22, 5, 212],⟨areaIndex (2,5,8),false,(612547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[241, 35, 275, 277, 296, 20, 287],⟨areaIndex (0,5,7),true,(5911/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[214, 4, 265, 269, 7, 279],⟨areaIndex (1,5,7),true,(19247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[215, 5, 266, 270, 215],⟨areaIndex (2,3,7),false,(28773/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[216, 25, 29, 270, 12, 9],⟨areaIndex (1,2,8),true,(152461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 261, 265, 271, 25, 24, 3],⟨areaIndex (0,5,8),true,(49231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 266, 269, 275, 264, 263],⟨areaIndex (3,4,7),true,(132457/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(132457/1000000)⟩, ⟨areaIndex (0,5,8),true,(49231/500000)⟩, ⟨areaIndex (1,2,8),true,(152461/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(28773/50000)⟩, ⟨areaIndex (1,5,7),true,(19247/125000)⟩, ⟨areaIndex (0,5,7),true,(5911/62500)⟩,
   ⟨areaIndex (2,5,8),false,(612547/1000000)⟩, ⟨areaIndex (0,3,8),true,(149327/1000000)⟩, ⟨areaIndex (0,1,8),false,(661149/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11927/50000)⟩, ⟨areaIndex (5,7,8),true,(16243/125000)⟩, ⟨areaIndex (2,7,9),true,(125289/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[242, 21, 11, 270, 304, 302, 17],⟨areaIndex (0,1,7),true,(64749/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[242, 259, 262, 29, 25, 6, 290],⟨areaIndex (0,7,8),true,(25461/250000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 265],⟨areaIndex (0,2,3),true,(350847/500000)⟩⟩, .regular ⟨.polynomial 23,[266, 13],⟨areaIndex (2,3,5),true,(364897/500000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 24, 265],⟨areaIndex (0,3,9),true,(336133/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 287, 278],⟨areaIndex (1,2,3),true,(338461/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 284, 16],⟨areaIndex (1,5,8),true,(9423/25000)⟩⟩, .regular ⟨.polynomial 28,[277, 274, 17],⟨areaIndex (2,5,8),true,(39493/125000)⟩⟩,
   .regular ⟨.polynomial 29,[278, 19, 29],⟨areaIndex (2,5,9),true,(343731/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 279, 36, 283, 228],⟨areaIndex (0,2,7),true,(20879/200000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 2, 22, 283, 229],⟨areaIndex (1,2,8),true,(30517/200000)⟩⟩, .regular ⟨.polynomial 5,[295, 284, 293, 7, 259],⟨areaIndex (3,5,8),true,(93289/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(93289/500000)⟩, ⟨areaIndex (1,2,8),true,(30517/200000)⟩, ⟨areaIndex (0,2,7),true,(20879/200000)⟩,
   ⟨areaIndex (2,5,9),true,(343731/1000000)⟩, ⟨areaIndex (2,5,8),true,(39493/125000)⟩, ⟨areaIndex (1,5,8),true,(9423/25000)⟩,
   ⟨areaIndex (1,2,3),true,(338461/1000000)⟩, ⟨areaIndex (0,3,9),true,(336133/1000000)⟩, ⟨areaIndex (2,3,5),true,(364897/500000)⟩,
   ⟨areaIndex (0,2,3),true,(350847/500000)⟩, ⟨areaIndex (0,7,8),true,(25461/250000)⟩, ⟨areaIndex (0,1,7),true,(64749/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[314, 8, 38, 24, 258],⟨areaIndex (0,2,5),true,(105603/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 278, 306, 9, 231],⟨areaIndex (0,3,5),true,(21551/200000)⟩⟩,
   .regular ⟨.polynomial 9,[276, 1, 303, 10, 9, 284, 256],⟨areaIndex (0,3,7),true,(83749/500000)⟩⟩, .regular ⟨.polynomial 33,[298, 6, 277, 27, 29, 285, 234],⟨areaIndex (1,7,9),true,(10759/62500)⟩⟩,
   .regular ⟨.polynomial 12,[300, 305, 2, 0, 318, 278, 272],⟨areaIndex (5,7,9),true,(125483/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 275, 3, 283, 4, 278, 236],⟨areaIndex (0,8,9),true,(3753/40000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 276, 302, 284, 30, 279, 237],⟨areaIndex (1,8,9),true,(134397/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 4, 302],⟨areaIndex (0,1,3),true,(97499/250000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 309, 4],⟨areaIndex (0,1,9),true,(197321/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 310, 32],⟨areaIndex (0,2,9),true,(80671/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 304, 295],⟨areaIndex (1,2,3),true,(67717/200000)⟩⟩, .regular ⟨.polynomial 16,[305, 4, 284],⟨areaIndex (1,3,9),true,(320397/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(320397/1000000)⟩, ⟨areaIndex (1,2,3),true,(67717/200000)⟩, ⟨areaIndex (0,2,9),true,(80671/250000)⟩,
   ⟨areaIndex (0,1,9),true,(197321/500000)⟩, ⟨areaIndex (0,1,3),true,(97499/250000)⟩, ⟨areaIndex (1,8,9),true,(134397/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(3753/40000)⟩, ⟨areaIndex (5,7,9),true,(125483/1000000)⟩, ⟨areaIndex (1,7,9),true,(10759/62500)⟩,
   ⟨areaIndex (0,3,7),true,(83749/500000)⟩, ⟨areaIndex (0,3,5),true,(21551/200000)⟩, ⟨areaIndex (0,2,5),true,(105603/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 17,[12, 285, 282],⟨areaIndex (3,5,9),true,(186289/500000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(67717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[34, 304, 24, 25, 4, 312, 292],⟨areaIndex (2,7,9),true,(31327/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[280, 11, 316, 26, 28, 20, 285],⟨areaIndex (5,7,8),true,(4063/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[279, 1, 317, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(238629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[277, 302, 311, 18, 9, 26],⟨areaIndex (0,3,8),true,(149353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[278, 303, 312, 19, 4, 249],⟨areaIndex (2,5,8),false,(306253/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[278, 31, 312, 314, 333, 17, 324],⟨areaIndex (0,5,7),true,(4729/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[251, 3, 302, 306, 29, 19],⟨areaIndex (0,2,7),true,(104433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[252, 4, 303, 307, 7, 317],⟨areaIndex (1,5,7),true,(154087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[253, 5, 304, 308, 253],⟨areaIndex (2,3,7),false,(575371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[254, 23, 27, 308, 12, 9],⟨areaIndex (1,2,8),true,(152659/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(152659/1000000)⟩, ⟨areaIndex (2,3,7),false,(575371/1000000)⟩, ⟨areaIndex (1,5,7),true,(154087/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(104433/1000000)⟩, ⟨areaIndex (0,5,7),true,(4729/50000)⟩, ⟨areaIndex (2,5,8),false,(306253/500000)⟩,
   ⟨areaIndex (0,3,8),true,(149353/1000000)⟩, ⟨areaIndex (3,5,7),true,(238629/1000000)⟩, ⟨areaIndex (5,7,8),true,(4063/31250)⟩,
   ⟨areaIndex (2,7,9),true,(31327/250000)⟩, ⟨areaIndex (1,2,5),true,(67717/200000)⟩, ⟨areaIndex (3,5,9),true,(186289/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 299, 303, 309, 23, 22, 4],⟨areaIndex (0,5,8),true,(98491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 9, 304, 307, 313, 302, 301],⟨areaIndex (3,4,7),true,(66241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[280, 21, 11, 308, 342, 340, 17],⟨areaIndex (0,1,7),true,(129539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[280, 297, 300, 27, 24, 7, 328],⟨areaIndex (0,7,8),true,(101853/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 303],⟨areaIndex (0,2,3),true,(701703/1000000)⟩⟩, .regular ⟨.polynomial 23,[304, 13],⟨areaIndex (2,3,5),true,(364933/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 331, 15],⟨areaIndex (0,2,9),true,(322741/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 25, 304],⟨areaIndex (0,3,9),true,(168089/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 326, 317],⟨areaIndex (1,2,3),true,(338659/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 323, 17],⟨areaIndex (1,5,8),true,(377103/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[316, 313, 18],⟨areaIndex (2,5,8),true,(19751/62500)⟩⟩, .regular ⟨.polynomial 29,[317, 20, 30],⟨areaIndex (2,5,9),true,(343791/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(343791/1000000)⟩, ⟨areaIndex (2,5,8),true,(19751/62500)⟩, ⟨areaIndex (1,5,8),true,(377103/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(338659/1000000)⟩, ⟨areaIndex (0,3,9),true,(168089/500000)⟩, ⟨areaIndex (0,2,9),true,(322741/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(364933/500000)⟩, ⟨areaIndex (0,2,3),true,(701703/1000000)⟩, ⟨areaIndex (0,7,8),true,(101853/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(129539/1000000)⟩, ⟨areaIndex (3,4,7),true,(66241/500000)⟩, ⟨areaIndex (0,5,8),true,(98491/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[3, 1, 22, 321, 267],⟨areaIndex (1,2,8),true,(19089/125000)⟩⟩, .regular ⟨.polynomial 5,[333, 322, 331, 7, 297],⟨areaIndex (3,5,8),true,(46647/250000)⟩⟩,
   .regular ⟨.polynomial 31,[352, 8, 36, 24, 296],⟨areaIndex (0,2,5),true,(13207/125000)⟩⟩, .regular ⟨.polynomial 32,[0, 316, 344, 9, 269],⟨areaIndex (0,3,5),true,(107771/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[314, 1, 341, 10, 8, 322, 294],⟨areaIndex (0,3,7),true,(167531/1000000)⟩⟩, .regular ⟨.polynomial 33,[336, 5, 315, 27, 29, 323, 272],⟨areaIndex (1,7,9),true,(86127/500000)⟩⟩,
   .regular ⟨.polynomial 12,[338, 343, 2, 0, 356, 316, 310],⟨areaIndex (5,7,9),true,(251/2000)⟩⟩, .regular ⟨.polynomial 38,[14, 313, 3, 321, 4, 316, 274],⟨areaIndex (0,8,9),true,(93833/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 314, 340, 322, 30, 317, 275],⟨areaIndex (1,8,9),true,(8403/62500)⟩⟩, .regular ⟨.polynomial 34,[18, 4, 340],⟨areaIndex (0,1,3),true,(39007/100000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 347, 4],⟨areaIndex (0,1,9),true,(394793/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 341, 332],⟨areaIndex (1,2,3),true,(42339/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(42339/125000)⟩, ⟨areaIndex (0,1,9),true,(394793/1000000)⟩, ⟨areaIndex (0,1,3),true,(39007/100000)⟩,
   ⟨areaIndex (1,8,9),true,(8403/62500)⟩, ⟨areaIndex (0,8,9),true,(93833/1000000)⟩, ⟨areaIndex (5,7,9),true,(251/2000)⟩,
   ⟨areaIndex (1,7,9),true,(86127/500000)⟩, ⟨areaIndex (0,3,7),true,(167531/1000000)⟩, ⟨areaIndex (0,3,5),true,(107771/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13207/125000)⟩, ⟨areaIndex (3,5,8),true,(46647/250000)⟩, ⟨areaIndex (1,2,8),true,(19089/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[342, 3, 321],⟨areaIndex (1,3,9),true,(5007/15625)⟩⟩, .regular ⟨.polynomial 17,[11, 322, 319],⟨areaIndex (3,5,9),true,(93147/250000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(42339/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[71, 341, 23, 24, 20, 349, 329],⟨areaIndex (2,7,9),true,(31329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[317, 10, 353, 25, 27, 18, 322],⟨areaIndex (5,7,8),true,(130047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[316, 1, 354, 32, 13, 23, 3],⟨areaIndex (3,5,7),true,(59667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[314, 339, 348, 17, 8, 25],⟨areaIndex (0,3,8),true,(37341/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[314, 29, 348, 350, 369, 15, 360],⟨areaIndex (0,5,7),true,(47291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[287, 2, 338, 342, 27, 17],⟨areaIndex (0,2,7),true,(2089/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[288, 3, 339, 343, 6, 353],⟨areaIndex (1,5,7),true,(30827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[289, 4, 340, 344, 289],⟨areaIndex (2,3,7),false,(143833/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[290, 21, 24, 344, 11, 8],⟨areaIndex (1,2,8),true,(152743/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(152743/1000000)⟩, ⟨areaIndex (2,3,7),false,(143833/250000)⟩, ⟨areaIndex (1,5,7),true,(30827/200000)⟩,
   ⟨areaIndex (0,2,7),true,(2089/20000)⟩, ⟨areaIndex (0,5,7),true,(47291/500000)⟩, ⟨areaIndex (0,3,8),true,(37341/250000)⟩,
   ⟨areaIndex (3,5,7),true,(59667/250000)⟩, ⟨areaIndex (5,7,8),true,(130047/1000000)⟩, ⟨areaIndex (2,7,9),true,(31329/250000)⟩,
   ⟨areaIndex (1,2,5),true,(42339/125000)⟩, ⟨areaIndex (3,5,9),true,(93147/250000)⟩, ⟨areaIndex (1,3,9),true,(5007/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 335, 339, 345, 21, 20, 4],⟨areaIndex (0,5,8),true,(12313/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[315, 18, 9, 343, 377, 375, 14],⟨areaIndex (0,1,7),true,(129557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[315, 332, 335, 24, 21, 6, 363],⟨areaIndex (0,7,8),true,(101857/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 338],⟨areaIndex (0,2,3),true,(701707/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[339, 11],⟨areaIndex (2,3,5),true,(729897/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 366, 13],⟨areaIndex (0,2,9),true,(161383/500000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 22, 339],⟨areaIndex (0,3,9),true,(336197/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 361, 352],⟨areaIndex (1,2,3),true,(338743/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 358, 15],⟨areaIndex (1,5,8),true,(188591/500000)⟩⟩, .regular ⟨.polynomial 28,[351, 348, 16],⟨areaIndex (2,5,8),true,(316047/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[352, 18, 27],⟨areaIndex (2,5,9),true,(42977/125000)⟩⟩, .regular ⟨.polynomial 30,[3, 1, 20, 356, 302],⟨areaIndex (1,2,8),true,(76383/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(76383/500000)⟩, ⟨areaIndex (2,5,9),true,(42977/125000)⟩, ⟨areaIndex (2,5,8),true,(316047/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(188591/500000)⟩, ⟨areaIndex (1,2,3),true,(338743/1000000)⟩, ⟨areaIndex (0,3,9),true,(336197/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(161383/500000)⟩, ⟨areaIndex (2,3,5),true,(729897/1000000)⟩, ⟨areaIndex (0,2,3),true,(701707/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101857/1000000)⟩, ⟨areaIndex (0,1,7),true,(129557/1000000)⟩, ⟨areaIndex (0,5,8),true,(12313/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 5,[368, 357, 366, 7, 332],⟨areaIndex (3,5,8),true,(5831/31250)⟩⟩, .regular ⟨.polynomial 31,[387, 8, 33, 22, 331],⟨areaIndex (0,2,5),true,(52839/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 351, 379, 9, 304],⟨areaIndex (0,3,5),true,(53889/500000)⟩⟩, .regular ⟨.polynomial 9,[349, 1, 376, 10, 8, 357, 329],⟨areaIndex (0,3,7),true,(83773/500000)⟩⟩,
   .regular ⟨.polynomial 33,[371, 5, 350, 25, 27, 358, 307],⟨areaIndex (1,7,9),true,(172301/1000000)⟩⟩, .regular ⟨.polynomial 12,[373, 378, 2, 0, 391, 351, 345],⟨areaIndex (5,7,9),true,(31377/250000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 348, 374, 356, 27, 351, 309],⟨areaIndex (1,8,9),true,(13447/100000)⟩⟩, .regular ⟨.polynomial 40,[17, 380, 2],⟨areaIndex (0,1,9),true,(197429/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 374, 365],⟨areaIndex (1,2,3),true,(169383/500000)⟩⟩, .regular ⟨.polynomial 16,[375, 2, 354],⟨areaIndex (1,3,9),true,(32047/100000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 355, 352],⟨areaIndex (3,5,9),true,(23287/62500)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(169383/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(169383/500000)⟩, ⟨areaIndex (3,5,9),true,(23287/62500)⟩, ⟨areaIndex (1,3,9),true,(32047/100000)⟩,
   ⟨areaIndex (1,2,3),true,(169383/500000)⟩, ⟨areaIndex (0,1,9),true,(197429/500000)⟩, ⟨areaIndex (1,8,9),true,(13447/100000)⟩,
   ⟨areaIndex (5,7,9),true,(31377/250000)⟩, ⟨areaIndex (1,7,9),true,(172301/1000000)⟩, ⟨areaIndex (0,3,7),true,(83773/500000)⟩,
   ⟨areaIndex (0,3,5),true,(53889/500000)⟩, ⟨areaIndex (0,2,5),true,(52839/500000)⟩, ⟨areaIndex (3,5,8),true,(5831/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[104, 374, 21, 22, 18, 382, 362],⟨areaIndex (2,7,9),true,(125319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[350, 8, 386, 23, 24, 16, 355],⟨areaIndex (5,7,8),true,(6503/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[349, 1, 387, 29, 11, 21, 3],⟨areaIndex (3,5,7),true,(47737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[318, 0, 369, 373, 23, 13],⟨areaIndex (0,2,7),true,(104457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[319, 15, 18, 373, 7, 4],⟨areaIndex (1,2,8),true,(152779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[343, 11, 4, 371, 405, 403, 9],⟨areaIndex (0,1,7),true,(25913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[343, 360, 363, 17, 14, 34, 391],⟨areaIndex (0,7,8),true,(101859/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 366],⟨areaIndex (0,2,3),true,(701709/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[367, 6],⟨areaIndex (2,3,5),true,(72991/100000)⟩⟩, .regular ⟨.polynomial 41,[5, 394, 8],⟨areaIndex (0,2,9),true,(40347/125000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 388, 379],⟨areaIndex (1,2,3),true,(338779/1000000)⟩⟩, .regular ⟨.polynomial 28,[377, 374, 9],⟨areaIndex (2,5,8),true,(15803/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(15803/50000)⟩, ⟨areaIndex (1,2,3),true,(338779/1000000)⟩, ⟨areaIndex (0,2,9),true,(40347/125000)⟩,
   ⟨areaIndex (2,3,5),true,(72991/100000)⟩, ⟨areaIndex (0,2,3),true,(701709/1000000)⟩, ⟨areaIndex (0,7,8),true,(101859/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25913/200000)⟩, ⟨areaIndex (1,2,8),true,(152779/1000000)⟩, ⟨areaIndex (0,2,7),true,(104457/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(47737/200000)⟩, ⟨areaIndex (5,7,8),true,(6503/50000)⟩, ⟨areaIndex (2,7,9),true,(125319/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 29,[378, 11, 18],⟨areaIndex (2,5,9),true,(343827/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 1, 13, 382, 328],⟨areaIndex (1,2,8),true,(152789/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[394, 383, 392, 5, 358],⟨areaIndex (3,5,8),true,(93297/500000)⟩⟩, .regular ⟨.polynomial 31,[413, 6, 24, 15, 357],⟨areaIndex (0,2,5),true,(13211/125000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 377, 405, 7, 330],⟨areaIndex (0,3,5),true,(107781/1000000)⟩⟩, .regular ⟨.polynomial 33,[396, 4, 375, 17, 19, 383, 332],⟨areaIndex (1,7,9),true,(172321/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 372, 398, 380, 18, 375, 333],⟨areaIndex (1,8,9),true,(134479/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 404, 1],⟨areaIndex (0,1,9),true,(197443/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 398, 389],⟨areaIndex (1,2,3),true,(338789/1000000)⟩⟩, .regular ⟨.polynomial 16,[399, 2, 378],⟨areaIndex (1,3,9),true,(320479/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 379, 376],⟨areaIndex (3,5,9),true,(186297/500000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(338789/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(338789/1000000)⟩, ⟨areaIndex (3,5,9),true,(186297/500000)⟩, ⟨areaIndex (1,3,9),true,(320479/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(338789/1000000)⟩, ⟨areaIndex (0,1,9),true,(197443/500000)⟩, ⟨areaIndex (1,8,9),true,(134479/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(172321/1000000)⟩, ⟨areaIndex (0,3,5),true,(107781/1000000)⟩, ⟨areaIndex (0,2,5),true,(13211/125000)⟩,
   ⟨areaIndex (3,5,8),true,(93297/500000)⟩, ⟨areaIndex (1,2,8),true,(152789/1000000)⟩, ⟨areaIndex (2,5,9),true,(343827/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[128, 398, 17, 18, 14, 406, 386],⟨areaIndex (2,7,9),true,(125321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[372, 0, 410, 21, 8, 16, 2],⟨areaIndex (3,5,7),true,(59673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[341, 0, 392, 396, 5, 2],⟨areaIndex (1,2,7),true,(17369/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(17369/125000)⟩, ⟨areaIndex (3,5,7),true,(59673/250000)⟩, ⟨areaIndex (2,7,9),true,(125321/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(197443/500000)⟩, ⟨areaIndex (0,2,3),true,(701709/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(338789/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(17369/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(320479/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage1
