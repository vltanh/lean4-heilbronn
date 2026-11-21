module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(231741/1000000)), ((21139/200000),(299031/1000000)), ((534627/1000000),(881577/1000000)), ((11257/25000),(907/1000)), ((38009/250000),(27447/62500)), ((51623/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((528577/1000000),(907/1000)), ((387513/1000000),(370497/500000)), ((111897/500000),(530519/1000000)), ((541739/1000000),(786789/1000000)), ((71/100),(1)), ((119863/1000000),(241773/500000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(361944873671/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(1290370269/2500000000)⟩, ⟨areaIndex (2,3,5),false,(950279689/1000000000)⟩, ⟨areaIndex (2,3,4),false,(812383037/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(888750428717/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(21835964363/25000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),false,(296490328951/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(207475430247/250000000000)⟩, ⟨areaIndex (0,2,4),false,(33141864489/40000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(317638129/1000000000)⟩, ⟨areaIndex (1,4,9),true,(171607025467/500000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(8998198943/62500000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(89203205209/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(31907885361/250000000000)⟩,
   ⟨areaIndex (1,2,5),true,(3040543077/15625000000)⟩, ⟨areaIndex (0,4,9),true,(2718020129/6250000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(2175955461/10000000000)⟩, ⟨areaIndex (0,2,5),true,(317689798329/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(445964979069/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(296512849459/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(111249571283/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(30957284963/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (361944873671/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (1290370269/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (950279689/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (812383037/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (888750428717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (21835964363/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (296490328951/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (207475430247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (33141864489/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (317638129/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (171607025467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (8998198943/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (89203205209/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (31907885361/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (3040543077/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (2718020129/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (2175955461/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (317689798329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (445964979069/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (296512849459/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (111249571283/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (30957284963/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 4 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 3 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 5 0 3 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 9 0 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 1 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 7 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 3 4 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,4,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,5,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,8,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 3 1 4 5 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 4 3 5 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 4 2 3 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 0 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 1 3 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 3 4

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 4 3 5 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 1 3 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (3,7,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,4,7) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,3,4) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,3,8) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 4 0 2 3 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 7 1 2 3 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,3,5,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,2,4,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,2,4) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,3,4,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 53, 27],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 42, 36],⟨areaIndex (1,2,4),true,(313631/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 39, 48, 40, 4],⟨areaIndex (1,2,3),true,(1427/12500)⟩⟩, .regular ⟨.polynomial 3,[42, 36, 40, 39, 7],⟨areaIndex (2,4,9),true,(60281/500000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 33, 57, 49, 19],⟨areaIndex (1,3,7),true,(23779/250000)⟩⟩, .regular ⟨.polynomial 5,[65, 33, 60, 42, 10],⟨areaIndex (0,3,9),true,(1133/6250)⟩⟩,
   .regular ⟨.polynomial 6,[66, 33, 59, 44, 20],⟨areaIndex (2,3,7),true,(52331/500000)⟩⟩, .regular ⟨.polynomial 7,[62, 33, 59, 37, 21],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 32, 61, 0, 21],⟨areaIndex (3,4,7),true,(124967/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 33, 62, 35, 22],⟨areaIndex (3,5,7),true,(30857/250000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 38, 6, 40, 15],⟨areaIndex (4,5,9),true,(109619/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 63, 46, 75, 52, 71, 26],⟨areaIndex (1,2,8),true,(156011/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(156011/1000000)⟩, ⟨areaIndex (4,5,9),true,(109619/1000000)⟩, ⟨areaIndex (3,5,7),true,(30857/250000)⟩,
   ⟨areaIndex (3,4,7),true,(124967/1000000)⟩, ⟨areaIndex (3,4,8),true,(25703/250000)⟩, ⟨areaIndex (2,3,7),true,(52331/500000)⟩,
   ⟨areaIndex (0,3,9),true,(1133/6250)⟩, ⟨areaIndex (1,3,7),true,(23779/250000)⟩, ⟨areaIndex (2,4,9),true,(60281/500000)⟩,
   ⟨areaIndex (1,2,3),true,(1427/12500)⟩, ⟨areaIndex (1,2,4),true,(313631/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 6, 29, 72, 45, 64, 26],⟨areaIndex (2,8,9),true,(8683/62500)⟩⟩, .regular ⟨.polynomial 13,[33, 7, 30, 68, 2, 65, 27],⟨areaIndex (4,8,9),true,(25447/200000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 69, 36, 65, 39, 64, 26],⟨areaIndex (3,5,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 56, 0, 78, 67, 57, 23],⟨areaIndex (0,5,8),true,(34183/250000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 61, 38, 58, 41, 57, 22],⟨areaIndex (3,5,8),true,(147011/1000000)⟩⟩, .regular ⟨.polynomial 17,[69, 50, 39, 75, 11, 51, 21],⟨areaIndex (0,8,9),true,(192927/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 37, 51, 9, 55, 39, 18],⟨areaIndex (2,4,7),true,(13273/100000)⟩⟩, .regular ⟨.polynomial 19,[72, 5, 43, 68, 71, 38, 20],⟨areaIndex (0,7,8),true,(56357/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 6, 44, 60, 63, 39, 21],⟨areaIndex (1,7,8),true,(50409/500000)⟩⟩, .regular ⟨.polynomial 21,[76, 39, 71, 11, 73, 42, 20],⟨areaIndex (3,4,8),true,(73449/500000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 40, 52, 2, 73, 46, 36],⟨areaIndex (4,7,8),true,(23767/250000)⟩⟩, .regular ⟨.polynomial 23,[53, 54, 59, 46, 61, 42, 28],⟨areaIndex (5,7,9),true,(122033/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(122033/1000000)⟩, ⟨areaIndex (4,7,8),true,(23767/250000)⟩, ⟨areaIndex (3,4,8),true,(73449/500000)⟩,
   ⟨areaIndex (1,7,8),true,(50409/500000)⟩, ⟨areaIndex (0,7,8),true,(56357/500000)⟩, ⟨areaIndex (2,4,7),true,(13273/100000)⟩,
   ⟨areaIndex (0,8,9),true,(192927/1000000)⟩, ⟨areaIndex (3,5,8),true,(147011/1000000)⟩, ⟨areaIndex (0,5,8),true,(34183/250000)⟩,
   ⟨areaIndex (3,5,8),true,(132293/1000000)⟩, ⟨areaIndex (4,8,9),true,(25447/200000)⟩, ⟨areaIndex (2,8,9),true,(8683/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[77, 4, 48],⟨areaIndex (0,3,8),true,(149357/500000)⟩⟩, .regular ⟨.polynomial 25,[75, 5, 2],⟨areaIndex (0,4,7),true,(150391/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 6, 44],⟨areaIndex (0,5,7),true,(171223/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 68, 62],⟨areaIndex (1,2,4),true,(342011/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 7, 52],⟨areaIndex (1,3,8),true,(144467/500000)⟩⟩, .regular ⟨.polynomial 29,[22, 61, 53],⟨areaIndex (2,3,8),true,(145331/500000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 17, 47],⟨areaIndex (2,5,9),true,(5077/15625)⟩⟩, .regular ⟨.polynomial 31,[22, 54, 50],⟨areaIndex (3,4,9),true,(310967/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[87],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[63],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [28, 1] ⟨areaIndex (1,3,9),true,(25411/200000)⟩, .regular ⟨.polynomial 35,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(25411/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,9),true,(310967/1000000)⟩, ⟨areaIndex (2,5,9),true,(5077/15625)⟩,
   ⟨areaIndex (2,3,8),true,(145331/500000)⟩, ⟨areaIndex (1,3,8),true,(144467/500000)⟩, ⟨areaIndex (1,2,4),true,(342011/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(171223/500000)⟩, ⟨areaIndex (0,4,7),true,(150391/500000)⟩, ⟨areaIndex (0,3,8),true,(149357/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[72],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[52, 28, 11, 90, 101, 82],⟨areaIndex (1,3,7),true,(50539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[53, 16, 88, 13, 103, 35, 10],⟨areaIndex (1,2,8),true,(184999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[53, 29, 12, 92, 99, 77],⟨areaIndex (2,3,7),true,(114913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[54, 30, 13, 93, 96, 77, 9],⟨areaIndex (2,7,9),true,(58753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[55, 24, 25, 16, 97, 78, 10],⟨areaIndex (2,8,9),true,(34343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[53, 59, 24, 26, 97, 72, 10],⟨areaIndex (3,4,8),true,(95183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[54, 60, 25, 27, 17, 64, 62],⟨areaIndex (4,7,8),true,(22991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[53, 79, 85, 5, 54, 7],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[53, 2, 86, 16, 109, 60],⟨areaIndex (0,3,8),false,(21077/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[54, 3, 87, 17, 108, 100, 97],⟨areaIndex (0,5,8),true,(156991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[55, 4, 88, 18, 55],⟨areaIndex (1,3,8),false,(590073/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(590073/1000000)⟩, ⟨areaIndex (0,5,8),true,(156991/1000000)⟩, ⟨areaIndex (0,3,8),false,(21077/40000)⟩,
   ⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,7,8),true,(22991/200000)⟩, ⟨areaIndex (3,4,8),true,(95183/500000)⟩,
   ⟨areaIndex (2,8,9),true,(34343/200000)⟩, ⟨areaIndex (2,7,9),true,(58753/500000)⟩, ⟨areaIndex (2,3,7),true,(114913/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(184999/1000000)⟩, ⟨areaIndex (1,3,7),true,(50539/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[0, 72, 27, 10, 93, 5],⟨areaIndex (3,4,7),true,(35497/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[1, 73, 28, 11, 93, 32],⟨areaIndex (3,5,7),true,(27531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 74, 82, 10, 86, 80, 70],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[54, 71, 85, 86, 10, 70, 27],⟨areaIndex (7,8,9),true,(51323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[53, 71, 75, 3, 22, 87, 10],⟨areaIndex (2,7,8),true,(16949/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[54, 72, 76, 4, 36, 73, 70],⟨areaIndex (5,7,8),true,(100237/1000000)⟩⟩,
   .support 37 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [23, 57] ⟨areaIndex (2,4,9),true,(194969/1000000)⟩, .regular ⟨.polynomial 38,[79, 11],⟨areaIndex (0,3,4),true,(142961/200000)⟩⟩,
   .regular ⟨.polynomial 39,[80, 2],⟨areaIndex (0,3,5),true,(700087/1000000)⟩⟩, .regular ⟨.polynomial 40,[81, 13],⟨areaIndex (1,3,4),true,(142961/200000)⟩⟩,
   .regular ⟨.polynomial 41,[82, 4],⟨areaIndex (2,3,5),true,(700087/1000000)⟩⟩, .regular ⟨.polynomial 42,[74, 112, 10],⟨areaIndex (0,4,7),false,(297457/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(297457/500000)⟩, ⟨areaIndex (2,3,5),true,(700087/1000000)⟩, ⟨areaIndex (1,3,4),true,(142961/200000)⟩,
   ⟨areaIndex (0,3,5),true,(700087/1000000)⟩, ⟨areaIndex (0,3,4),true,(142961/200000)⟩, ⟨areaIndex (2,4,9),true,(194969/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(100237/1000000)⟩, ⟨areaIndex (2,7,8),true,(16949/125000)⟩, ⟨areaIndex (7,8,9),true,(51323/500000)⟩,
   ⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (3,5,7),true,(27531/200000)⟩, ⟨areaIndex (3,4,7),true,(35497/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[21, 101, 95],⟨areaIndex (1,2,4),true,(370999/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 40, 85],⟨areaIndex (1,3,8),true,(18431/62500)⟩⟩,
   .regular ⟨.polynomial 44,[96, 20, 79],⟨areaIndex (2,5,9),true,(71543/200000)⟩⟩, .regular ⟨.polynomial 45,[14, 86, 82],⟨areaIndex (3,4,9),true,(81997/250000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 87, 40],⟨areaIndex (3,5,9),true,(22043/62500)⟩⟩, .regular ⟨.polynomial 47,[89, 88, 13],⟨areaIndex (3,8,9),true,(144323/500000)⟩⟩,
   .regular ⟨.polynomial 48,[131, 110, 128, 63, 33],⟨areaIndex (1,2,5),true,(251581/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 32, 113, 9, 73],⟨areaIndex (1,2,3),true,(25567/200000)⟩⟩,
   .regular ⟨.polynomial 4,[132, 19, 121, 10, 83],⟨areaIndex (1,3,7),true,(13323/125000)⟩⟩, .regular ⟨.polynomial 5,[129, 5, 13, 106, 32],⟨areaIndex (0,3,9),true,(113543/500000)⟩⟩,
   .regular ⟨.polynomial 6,[130, 20, 123, 11, 84],⟨areaIndex (2,3,7),true,(2407/20000)⟩⟩, .regular ⟨.polynomial 8,[15, 95, 124, 28, 25],⟨areaIndex (3,4,7),true,(79879/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(79879/500000)⟩, ⟨areaIndex (2,3,7),true,(2407/20000)⟩, ⟨areaIndex (0,3,9),true,(113543/500000)⟩,
   ⟨areaIndex (1,3,7),true,(13323/125000)⟩, ⟨areaIndex (1,2,3),true,(25567/200000)⟩, ⟨areaIndex (1,2,5),true,(251581/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(144323/500000)⟩, ⟨areaIndex (3,5,9),true,(22043/62500)⟩, ⟨areaIndex (3,4,9),true,(81997/250000)⟩,
   ⟨areaIndex (2,5,9),true,(71543/200000)⟩, ⟨areaIndex (1,3,8),true,(18431/62500)⟩, ⟨areaIndex (1,2,4),true,(370999/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[15, 96, 125, 55, 26],⟨areaIndex (3,5,7),true,(149509/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 9, 15, 110, 36],⟨areaIndex (1,3,9),true,(150353/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[137, 31, 18, 115, 82],⟨areaIndex (0,4,8),true,(25089/250000)⟩⟩, .regular ⟨.polynomial 10,[111, 11, 20, 105, 38],⟨areaIndex (4,5,9),true,(152067/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[118, 51, 96, 140, 117, 19, 91],⟨areaIndex (1,5,8),true,(147619/1000000)⟩⟩, .regular ⟨.polynomial 12,[111, 7, 94, 137, 14, 52, 91],⟨areaIndex (2,8,9),true,(44183/250000)⟩⟩,
   .regular ⟨.polynomial 13,[98, 8, 95, 22, 2, 53, 92],⟨areaIndex (4,8,9),true,(4723/31250)⟩⟩, .regular ⟨.polynomial 53,[6, 4, 25, 23, 103, 130, 19],⟨areaIndex (3,5,8),true,(40049/250000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 19, 17, 22, 117, 122, 44],⟨areaIndex (1,4,9),true,(22047/50000)⟩⟩, .regular ⟨.polynomial 55,[134, 116, 105, 140, 56, 62, 44],⟨areaIndex (0,7,8),true,(12451/100000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 19, 16, 140, 12, 116, 46],⟨areaIndex (0,8,9),true,(242197/1000000)⟩⟩, .regular ⟨.polynomial 56,[21, 20, 17, 16, 9, 117, 47],⟨areaIndex (1,8,9),true,(42357/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(42357/200000)⟩, ⟨areaIndex (0,8,9),true,(242197/1000000)⟩, ⟨areaIndex (0,7,8),true,(12451/100000)⟩,
   ⟨areaIndex (1,4,9),true,(22047/50000)⟩, ⟨areaIndex (3,5,8),true,(40049/250000)⟩, ⟨areaIndex (4,8,9),true,(4723/31250)⟩,
   ⟨areaIndex (2,8,9),true,(44183/250000)⟩, ⟨areaIndex (1,5,8),true,(147619/1000000)⟩, ⟨areaIndex (4,5,9),true,(152067/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(25089/250000)⟩, ⟨areaIndex (1,3,9),true,(150353/1000000)⟩, ⟨areaIndex (3,5,7),true,(149509/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[25, 103, 21, 12, 121, 33, 50],⟨areaIndex (2,4,7),true,(84771/500000)⟩⟩, .regular ⟨.polynomial 20,[16, 6, 109, 4, 23, 104, 86],⟨areaIndex (1,7,8),true,(121817/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[146, 105, 30, 45, 145, 109, 49],⟨areaIndex (0,7,9),true,(106133/500000)⟩⟩, .regular ⟨.polynomial 58,[101, 140, 14],⟨areaIndex (0,5,7),false,(159407/250000)⟩⟩,
   .regular ⟨.polynomial 24,[141, 6, 112],⟨areaIndex (0,3,8),true,(31051/100000)⟩⟩, .regular ⟨.polynomial 25,[14, 7, 45],⟨areaIndex (0,4,7),true,(339821/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[43, 8, 36],⟨areaIndex (0,5,7),true,(190869/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 5, 115],⟨areaIndex (1,3,8),true,(321401/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[133, 8, 13],⟨areaIndex (1,4,9),true,(455921/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 7, 39],⟨areaIndex (1,5,7),true,(369673/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 41, 118],⟨areaIndex (2,3,8),true,(174471/500000)⟩⟩, .regular ⟨.polynomial 30,[129, 17, 112],⟨areaIndex (2,5,9),true,(90683/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(90683/250000)⟩, ⟨areaIndex (2,3,8),true,(174471/500000)⟩, ⟨areaIndex (1,5,7),true,(369673/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(455921/1000000)⟩, ⟨areaIndex (1,3,8),true,(321401/1000000)⟩, ⟨areaIndex (0,5,7),true,(190869/500000)⟩,
   ⟨areaIndex (0,4,7),true,(339821/1000000)⟩, ⟨areaIndex (0,3,8),true,(31051/100000)⟩, ⟨areaIndex (0,5,7),false,(159407/250000)⟩,
   ⟨areaIndex (0,7,9),true,(106133/500000)⟩, ⟨areaIndex (1,7,8),true,(121817/1000000)⟩, ⟨areaIndex (2,4,7),true,(84771/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[24, 119, 115],⟨areaIndex (3,4,9),true,(172879/500000)⟩⟩, .regular ⟨.polynomial 32,[41],⟨areaIndex (0,1,3),false,(57039/200000)⟩⟩,
   .support 34 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [28, 0] ⟨areaIndex (1,3,9),true,(81889/500000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[115, 134, 24, 156, 12, 58, 118],⟨areaIndex (7,8,9),true,(21871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[115, 28, 10, 153, 164, 42],⟨areaIndex (1,3,7),true,(54949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[116, 29, 11, 154, 164, 109],⟨areaIndex (1,4,7),false,(293003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[117, 59, 27, 13, 167, 34, 41],⟨areaIndex (1,2,8),true,(100613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[118, 60, 28, 14, 164, 4, 10],⟨areaIndex (1,8,9),true,(118673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[118, 31, 13, 157, 164, 45],⟨areaIndex (2,3,7),true,(124343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[119, 25, 58, 16, 161, 142, 9],⟨areaIndex (2,8,9),true,(588/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[60, 130, 24, 159, 49, 26],⟨areaIndex (3,5,7),true,(37959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[19, 53, 25, 60, 51, 137, 35],⟨areaIndex (3,4,8),true,(103593/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(103593/500000)⟩, ⟨areaIndex (3,5,7),true,(37959/250000)⟩, ⟨areaIndex (2,8,9),true,(588/3125)⟩,
   ⟨areaIndex (2,3,7),true,(124343/1000000)⟩, ⟨areaIndex (1,8,9),true,(118673/500000)⟩, ⟨areaIndex (1,2,8),true,(100613/500000)⟩,
   ⟨areaIndex (1,4,7),false,(293003/500000)⟩, ⟨areaIndex (1,3,7),true,(54949/500000)⟩, ⟨areaIndex (7,8,9),true,(21871/200000)⟩,
   ⟨areaIndex (1,3,9),true,(81889/500000)⟩, ⟨areaIndex (0,1,3),false,(57039/200000)⟩, ⟨areaIndex (3,4,9),true,(172879/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[119, 125, 25, 61, 18, 57, 127],⟨areaIndex (4,7,8),true,(126619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[117, 1, 150, 17, 173, 124],⟨areaIndex (0,3,8),false,(507963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[118, 2, 151, 18, 172, 53, 161],⟨areaIndex (0,5,8),true,(3941/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[118, 4, 17, 10, 157, 148, 15],⟨areaIndex (2,7,9),true,(122937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[118, 33, 8, 153, 122, 75, 149],⟨areaIndex (2,3,8),false,(631231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 137, 60, 8, 149, 143, 133],⟨areaIndex (4,5,7),true,(120403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[115, 133, 137, 42, 19, 149, 8],⟨areaIndex (2,7,8),true,(149203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[116, 134, 138, 43, 35, 135, 132],⟨areaIndex (5,7,8),true,(25501/250000)⟩⟩,
   .support 37 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [20, 119] ⟨areaIndex (2,4,9),true,(217653/1000000)⟩, .regular ⟨.polynomial 38,[141, 8],⟨areaIndex (0,3,4),true,(726469/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[142, 2],⟨areaIndex (0,3,5),true,(350927/500000)⟩⟩, .regular ⟨.polynomial 40,[143, 10],⟨areaIndex (1,3,4),true,(726469/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(726469/1000000)⟩, ⟨areaIndex (0,3,5),true,(350927/500000)⟩, ⟨areaIndex (0,3,4),true,(726469/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(217653/1000000)⟩, ⟨areaIndex (5,7,8),true,(25501/250000)⟩, ⟨areaIndex (2,7,8),true,(149203/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(120403/1000000)⟩, ⟨areaIndex (2,3,8),false,(631231/1000000)⟩, ⟨areaIndex (2,7,9),true,(122937/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3941/25000)⟩, ⟨areaIndex (0,3,8),false,(507963/1000000)⟩, ⟨areaIndex (4,7,8),true,(126619/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[144, 4],⟨areaIndex (2,3,5),true,(350927/500000)⟩⟩, .regular ⟨.polynomial 1,[18, 162, 156],⟨areaIndex (1,2,4),true,(193613/500000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 36, 146],⟨areaIndex (1,3,8),true,(64943/200000)⟩⟩, .regular ⟨.polynomial 44,[157, 17, 140],⟨areaIndex (2,5,9),true,(4677/12500)⟩⟩,
   .regular ⟨.polynomial 47,[148, 147, 24],⟨areaIndex (3,8,9),true,(59071/200000)⟩⟩, .regular ⟨.polynomial 61,[190, 6, 187, 185, 27],⟨areaIndex (0,2,5),true,(8139/25000)⟩⟩,
   .regular ⟨.polynomial 48,[191, 170, 188, 58, 28],⟨areaIndex (1,2,5),true,(137197/500000)⟩⟩, .regular ⟨.polynomial 49,[5, 28, 173, 7, 133],⟨areaIndex (1,2,3),true,(9211/62500)⟩⟩,
   .regular ⟨.polynomial 4,[192, 56, 181, 8, 143],⟨areaIndex (1,3,7),true,(22241/200000)⟩⟩, .regular ⟨.polynomial 5,[189, 32, 11, 166, 92],⟨areaIndex (0,3,9),true,(235899/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[190, 23, 183, 9, 144],⟨areaIndex (2,3,7),true,(62657/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 155, 184, 23, 21],⟨areaIndex (3,4,7),true,(170937/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(170937/1000000)⟩, ⟨areaIndex (2,3,7),true,(62657/500000)⟩, ⟨areaIndex (0,3,9),true,(235899/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(22241/200000)⟩, ⟨areaIndex (1,2,3),true,(9211/62500)⟩, ⟨areaIndex (1,2,5),true,(137197/500000)⟩,
   ⟨areaIndex (0,2,5),true,(8139/25000)⟩, ⟨areaIndex (3,8,9),true,(59071/200000)⟩, ⟨areaIndex (2,5,9),true,(4677/12500)⟩,
   ⟨areaIndex (1,3,8),true,(64943/200000)⟩, ⟨areaIndex (1,2,4),true,(193613/500000)⟩, ⟨areaIndex (2,3,5),true,(350927/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[13, 156, 185, 52, 22],⟨areaIndex (3,5,7),true,(157827/1000000)⟩⟩, .regular ⟨.polynomial 62,[186, 8, 3, 157, 23],⟨areaIndex (3,7,9),true,(6079/62500)⟩⟩,
   .regular ⟨.polynomial 50,[6, 37, 14, 171, 97],⟨areaIndex (1,3,9),true,(8219/50000)⟩⟩, .regular ⟨.polynomial 51,[198, 27, 17, 176, 143],⟨areaIndex (0,4,8),true,(5187/50000)⟩⟩,
   .regular ⟨.polynomial 10,[172, 39, 19, 166, 99],⟨areaIndex (4,5,9),true,(161869/1000000)⟩⟩, .regular ⟨.polynomial 52,[179, 48, 157, 201, 178, 18, 152],⟨areaIndex (1,5,8),true,(149863/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[172, 8, 155, 198, 14, 49, 152],⟨areaIndex (2,8,9),true,(9413/50000)⟩⟩, .regular ⟨.polynomial 13,[159, 9, 156, 21, 2, 50, 153],⟨areaIndex (4,8,9),true,(31759/200000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 181, 24, 20, 164, 182, 38],⟨areaIndex (3,5,8),true,(174349/1000000)⟩⟩, .regular ⟨.polynomial 55,[194, 176, 165, 200, 52, 56, 104],⟨areaIndex (0,7,8),true,(28507/200000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 177, 166, 20, 19, 57, 105],⟨areaIndex (1,7,8),true,(140647/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 19, 18, 17, 13, 177, 107],⟨areaIndex (0,8,9),true,(32287/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(32287/125000)⟩, ⟨areaIndex (1,7,8),true,(140647/1000000)⟩, ⟨areaIndex (0,7,8),true,(28507/200000)⟩,
   ⟨areaIndex (3,5,8),true,(174349/1000000)⟩, ⟨areaIndex (4,8,9),true,(31759/200000)⟩, ⟨areaIndex (2,8,9),true,(9413/50000)⟩,
   ⟨areaIndex (1,5,8),true,(149863/1000000)⟩, ⟨areaIndex (4,5,9),true,(161869/1000000)⟩, ⟨areaIndex (0,4,8),true,(5187/50000)⟩,
   ⟨areaIndex (1,3,9),true,(8219/50000)⟩, ⟨areaIndex (3,7,9),true,(6079/62500)⟩, ⟨areaIndex (3,5,7),true,(157827/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[21, 20, 19, 17, 9, 178, 108],⟨areaIndex (1,8,9),true,(240161/1000000)⟩⟩, .regular ⟨.polynomial 18,[24, 164, 21, 13, 182, 31, 111],⟨areaIndex (2,4,7),true,(178403/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[206, 165, 28, 34, 205, 12, 109],⟨areaIndex (0,7,9),true,(222277/1000000)⟩⟩, .regular ⟨.polynomial 24,[200, 5, 171],⟨areaIndex (0,3,8),true,(65707/200000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 6, 39],⟨areaIndex (0,4,7),true,(186447/500000)⟩⟩, .regular ⟨.polynomial 26,[38, 7, 33],⟨areaIndex (0,5,7),true,(402179/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 7, 174],⟨areaIndex (1,3,8),true,(86213/250000)⟩⟩, .regular ⟨.polynomial 59,[192, 6, 11],⟨areaIndex (1,4,9),true,(122989/250000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 9, 36],⟨areaIndex (1,5,7),true,(196257/500000)⟩⟩, .regular ⟨.polynomial 29,[22, 38, 177],⟨areaIndex (2,3,8),true,(367517/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[188, 15, 171],⟨areaIndex (2,5,9),true,(18713/50000)⟩⟩, .regular ⟨.polynomial 65,[179, 21, 55],⟨areaIndex (3,8,9),true,(299619/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(299619/1000000)⟩, ⟨areaIndex (2,5,9),true,(18713/50000)⟩, ⟨areaIndex (2,3,8),true,(367517/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(196257/500000)⟩, ⟨areaIndex (1,4,9),true,(122989/250000)⟩, ⟨areaIndex (1,3,8),true,(86213/250000)⟩,
   ⟨areaIndex (0,5,7),true,(402179/1000000)⟩, ⟨areaIndex (0,4,7),true,(186447/500000)⟩, ⟨areaIndex (0,3,8),true,(65707/200000)⟩,
   ⟨areaIndex (0,7,9),true,(222277/1000000)⟩, ⟨areaIndex (2,4,7),true,(178403/1000000)⟩, ⟨areaIndex (1,8,9),true,(240161/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[38],⟨areaIndex (0,1,3),false,(273531/1000000)⟩⟩, .support 34 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [27, 0] ⟨areaIndex (1,3,9),true,(21603/125000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[174, 193, 22, 215, 11, 46, 177],⟨areaIndex (7,8,9),true,(55629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[174, 27, 10, 212, 223, 39],⟨areaIndex (1,3,7),true,(11329/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[175, 28, 11, 213, 223, 168],⟨areaIndex (1,4,7),false,(286371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[176, 53, 25, 13, 226, 33, 39],⟨areaIndex (1,2,8),true,(216273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[177, 54, 26, 14, 223, 4, 10],⟨areaIndex (1,8,9),true,(260913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[177, 30, 13, 216, 223, 42],⟨areaIndex (2,3,7),true,(31833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[178, 23, 53, 16, 178],⟨areaIndex (0,5,8),false,(377253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[179, 24, 54, 17, 221, 202, 10],⟨areaIndex (2,8,9),true,(197987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[56, 190, 24, 219, 180, 1],⟨areaIndex (0,5,7),false,(39183/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[57, 191, 25, 220, 226, 130, 202],⟨areaIndex (2,4,7),false,(358317/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(358317/1000000)⟩, ⟨areaIndex (0,5,7),false,(39183/62500)⟩, ⟨areaIndex (2,8,9),true,(197987/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(377253/1000000)⟩, ⟨areaIndex (2,3,7),true,(31833/250000)⟩, ⟨areaIndex (1,8,9),true,(260913/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(216273/1000000)⟩, ⟨areaIndex (1,4,7),false,(286371/500000)⟩, ⟨areaIndex (1,3,7),true,(11329/100000)⟩,
   ⟨areaIndex (7,8,9),true,(55629/500000)⟩, ⟨areaIndex (1,3,9),true,(21603/125000)⟩, ⟨areaIndex (0,1,3),false,(273531/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[58, 192, 26, 221, 49, 27],⟨areaIndex (3,5,7),true,(80209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[59, 193, 27, 222, 39, 13],⟨areaIndex (3,7,9),true,(24511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 54, 28, 59, 52, 200, 38],⟨areaIndex (3,4,8),true,(43133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[182, 188, 27, 60, 22, 57, 190],⟨areaIndex (4,7,8),true,(130617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[180, 1, 213, 21, 236, 187],⟨areaIndex (0,3,8),false,(124601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[181, 2, 214, 22, 235, 54, 224],⟨areaIndex (0,5,8),true,(39457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[181, 5, 21, 14, 220, 211, 19],⟨areaIndex (2,7,9),true,(6259/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[181, 35, 12, 216, 185, 138, 212],⟨areaIndex (2,3,8),false,(315499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 200, 61, 12, 212, 206, 196],⟨areaIndex (4,5,7),true,(120413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[178, 196, 7, 45, 23, 212, 11],⟨areaIndex (2,7,8),true,(31129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[179, 197, 8, 46, 37, 198, 195],⟨areaIndex (5,7,8),true,(103901/1000000)⟩⟩, .regular ⟨.polynomial 38,[203, 7],⟨areaIndex (0,3,4),true,(730467/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(730467/1000000)⟩, ⟨areaIndex (5,7,8),true,(103901/1000000)⟩, ⟨areaIndex (2,7,8),true,(31129/200000)⟩,
   ⟨areaIndex (4,5,7),true,(120413/1000000)⟩, ⟨areaIndex (2,3,8),false,(315499/500000)⟩, ⟨areaIndex (2,7,9),true,(6259/50000)⟩,
   ⟨areaIndex (0,5,8),true,(39457/250000)⟩, ⟨areaIndex (0,3,8),false,(124601/250000)⟩, ⟨areaIndex (4,7,8),true,(130617/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(43133/200000)⟩, ⟨areaIndex (3,7,9),true,(24511/250000)⟩, ⟨areaIndex (3,5,7),true,(80209/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[204, 1],⟨areaIndex (0,3,5),true,(703751/1000000)⟩⟩, .regular ⟨.polynomial 40,[205, 9],⟨areaIndex (1,3,4),true,(730467/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[206, 3],⟨areaIndex (2,3,5),true,(703751/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 224, 218],⟨areaIndex (1,2,4),true,(402273/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 41, 208],⟨areaIndex (1,3,8),true,(346937/1000000)⟩⟩, .regular ⟨.polynomial 66,[226, 42, 13],⟨areaIndex (1,4,7),true,(45533/125000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 40, 54],⟨areaIndex (2,3,4),true,(7448/15625)⟩⟩, .regular ⟨.polynomial 68,[23, 9, 211],⟨areaIndex (2,3,8),true,(375977/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[222, 22, 205],⟨areaIndex (2,5,9),true,(383987/1000000)⟩⟩, .regular ⟨.polynomial 45,[57, 19, 208],⟨areaIndex (3,4,9),true,(361981/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[214, 20, 31],⟨areaIndex (3,8,9),true,(151151/500000)⟩⟩, .regular ⟨.polynomial 61,[256, 10, 253, 251, 34],⟨areaIndex (0,2,5),true,(340087/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(340087/1000000)⟩, ⟨areaIndex (3,8,9),true,(151151/500000)⟩, ⟨areaIndex (3,4,9),true,(361981/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(383987/1000000)⟩, ⟨areaIndex (2,3,8),true,(375977/1000000)⟩, ⟨areaIndex (2,3,4),true,(7448/15625)⟩,
   ⟨areaIndex (1,4,7),true,(45533/125000)⟩, ⟨areaIndex (1,3,8),true,(346937/1000000)⟩, ⟨areaIndex (1,2,4),true,(402273/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703751/1000000)⟩, ⟨areaIndex (1,3,4),true,(730467/1000000)⟩, ⟨areaIndex (0,3,5),true,(703751/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[257, 236, 254, 64, 35],⟨areaIndex (1,2,5),true,(146369/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 35, 239, 11, 199],⟨areaIndex (1,2,3),true,(154661/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 5, 231, 230, 158],⟨areaIndex (2,4,9),true,(230411/1000000)⟩⟩, .regular ⟨.polynomial 4,[259, 63, 248, 13, 210],⟨areaIndex (1,3,7),true,(56869/500000)⟩⟩,
   .regular ⟨.polynomial 5,[256, 6, 16, 233, 159],⟨areaIndex (0,3,9),true,(121543/500000)⟩⟩, .regular ⟨.polynomial 6,[257, 28, 250, 14, 211],⟨areaIndex (2,3,7),true,(25681/200000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 222, 251, 27, 25],⟨areaIndex (3,4,7),true,(5517/31250)⟩⟩, .regular ⟨.polynomial 9,[18, 223, 252, 58, 26],⟨areaIndex (3,5,7),true,(163849/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[253, 9, 3, 224, 27],⟨areaIndex (3,7,9),true,(101767/1000000)⟩⟩, .regular ⟨.polynomial 51,[264, 30, 21, 242, 209],⟨areaIndex (0,4,8),true,(52623/500000)⟩⟩,
   .regular ⟨.polynomial 10,[238, 12, 7, 232, 165],⟨areaIndex (4,5,9),true,(169793/1000000)⟩⟩, .regular ⟨.polynomial 52,[245, 55, 223, 267, 244, 22, 218],⟨areaIndex (1,5,8),true,(153203/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(153203/1000000)⟩, ⟨areaIndex (4,5,9),true,(169793/1000000)⟩, ⟨areaIndex (0,4,8),true,(52623/500000)⟩,
   ⟨areaIndex (3,7,9),true,(101767/1000000)⟩, ⟨areaIndex (3,5,7),true,(163849/1000000)⟩, ⟨areaIndex (3,4,7),true,(5517/31250)⟩,
   ⟨areaIndex (2,3,7),true,(25681/200000)⟩, ⟨areaIndex (0,3,9),true,(121543/500000)⟩, ⟨areaIndex (1,3,7),true,(56869/500000)⟩,
   ⟨areaIndex (2,4,9),true,(230411/1000000)⟩, ⟨areaIndex (1,2,3),true,(154661/1000000)⟩, ⟨areaIndex (1,2,5),true,(146369/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[238, 7, 221, 264, 15, 56, 218],⟨areaIndex (2,8,9),true,(4007/20000)⟩⟩, .regular ⟨.polynomial 13,[225, 8, 222, 25, 2, 57, 219],⟨areaIndex (4,8,9),true,(133/800)⟩⟩,
   .regular ⟨.polynomial 69,[266, 247, 18, 269, 58, 22, 214],⟨areaIndex (0,2,8),true,(23077/100000)⟩⟩, .regular ⟨.polynomial 63,[7, 248, 28, 25, 231, 249, 46],⟨areaIndex (3,5,8),true,(5703/31250)⟩⟩,
   .regular ⟨.polynomial 55,[261, 243, 232, 267, 60, 62, 171],⟨areaIndex (0,7,8),true,(150811/1000000)⟩⟩, .regular ⟨.polynomial 64,[13, 244, 233, 25, 24, 63, 172],⟨areaIndex (1,7,8),true,(38101/250000)⟩⟩,
   .regular ⟨.polynomial 17,[62, 21, 19, 18, 13, 244, 174],⟨areaIndex (0,8,9),true,(277363/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 22, 20, 18, 53, 245, 175],⟨areaIndex (1,8,9),true,(32771/125000)⟩⟩,
   .regular ⟨.polynomial 70,[18, 231, 249, 26, 258, 13, 44],⟨areaIndex (1,3,9),true,(90253/500000)⟩⟩, .regular ⟨.polynomial 18,[30, 232, 24, 14, 250, 36, 179],⟨areaIndex (2,4,7),true,(183497/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[274, 233, 34, 39, 273, 13, 177],⟨areaIndex (0,7,9),true,(14251/62500)⟩⟩, .regular ⟨.polynomial 24,[268, 6, 239],⟨areaIndex (0,3,8),true,(336811/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(336811/1000000)⟩, ⟨areaIndex (0,7,9),true,(14251/62500)⟩, ⟨areaIndex (2,4,7),true,(183497/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(90253/500000)⟩, ⟨areaIndex (1,8,9),true,(32771/125000)⟩, ⟨areaIndex (0,8,9),true,(277363/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(38101/250000)⟩, ⟨areaIndex (0,7,8),true,(150811/1000000)⟩, ⟨areaIndex (3,5,8),true,(5703/31250)⟩,
   ⟨areaIndex (0,2,8),true,(23077/100000)⟩, ⟨areaIndex (4,8,9),true,(133/800)⟩, ⟨areaIndex (2,8,9),true,(4007/20000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[14, 7, 44],⟨areaIndex (0,4,7),true,(193337/500000)⟩⟩, .regular ⟨.polynomial 26,[43, 8, 38],⟨areaIndex (0,5,7),true,(20627/50000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 8, 242],⟨areaIndex (1,3,8),true,(179571/500000)⟩⟩, .regular ⟨.polynomial 59,[260, 7, 13],⟨areaIndex (1,4,9),true,(260709/500000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 10, 41],⟨areaIndex (1,5,7),true,(102377/250000)⟩⟩, .regular ⟨.polynomial 29,[23, 43, 245],⟨areaIndex (2,3,8),true,(7541/20000)⟩⟩,
   .regular ⟨.polynomial 30,[256, 17, 239],⟨areaIndex (2,5,9),true,(7727/20000)⟩⟩, .regular ⟨.polynomial 65,[247, 22, 64],⟨areaIndex (3,8,9),true,(12241/40000)⟩⟩,
   .regular ⟨.polynomial 32,[44],⟨areaIndex (0,1,3),false,(269533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[241, 260, 23, 18, 10, 50, 244],⟨areaIndex (7,8,9),true,(56121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[241, 27, 9, 279, 290, 44],⟨areaIndex (1,3,7),true,(3587/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[242, 28, 10, 280, 290, 235],⟨areaIndex (1,4,7),false,(566089/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(566089/1000000)⟩, ⟨areaIndex (1,3,7),true,(3587/31250)⟩, ⟨areaIndex (7,8,9),true,(56121/500000)⟩,
   ⟨areaIndex (0,1,3),false,(269533/1000000)⟩, ⟨areaIndex (3,8,9),true,(12241/40000)⟩, ⟨areaIndex (2,5,9),true,(7727/20000)⟩,
   ⟨areaIndex (2,3,8),true,(7541/20000)⟩, ⟨areaIndex (1,5,7),true,(102377/250000)⟩, ⟨areaIndex (1,4,9),true,(260709/500000)⟩,
   ⟨areaIndex (1,3,8),true,(179571/500000)⟩, ⟨areaIndex (0,5,7),true,(20627/50000)⟩, ⟨areaIndex (0,4,7),true,(193337/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[243, 57, 26, 12, 293, 34, 44],⟨areaIndex (1,2,8),true,(7073/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[244, 58, 27, 13, 290, 16, 9],⟨areaIndex (1,8,9),true,(17373/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[244, 30, 12, 283, 290, 47],⟨areaIndex (2,3,7),true,(129561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[245, 23, 57, 15, 245],⟨areaIndex (0,5,8),false,(36083/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[246, 24, 58, 16, 288, 269, 9],⟨areaIndex (2,8,9),true,(205259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[60, 257, 24, 286, 247, 1],⟨areaIndex (0,5,7),false,(619007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[61, 258, 25, 287, 293, 197, 269],⟨areaIndex (2,4,7),false,(351361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[62, 259, 26, 288, 54, 27],⟨areaIndex (3,5,7),true,(165369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[63, 260, 27, 289, 39, 12],⟨areaIndex (3,7,9),true,(102461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 58, 28, 63, 57, 267, 38],⟨areaIndex (3,4,8),true,(2213/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[249, 255, 27, 64, 21, 61, 257],⟨areaIndex (4,7,8),true,(132669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[247, 1, 280, 20, 303, 254],⟨areaIndex (0,3,8),false,(492051/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(492051/1000000)⟩, ⟨areaIndex (4,7,8),true,(132669/1000000)⟩, ⟨areaIndex (3,4,8),true,(2213/10000)⟩,
   ⟨areaIndex (3,7,9),true,(102461/1000000)⟩, ⟨areaIndex (3,5,7),true,(165369/1000000)⟩, ⟨areaIndex (2,4,7),false,(351361/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(619007/1000000)⟩, ⟨areaIndex (2,8,9),true,(205259/1000000)⟩, ⟨areaIndex (0,5,8),false,(36083/100000)⟩,
   ⟨areaIndex (2,3,7),true,(129561/1000000)⟩, ⟨areaIndex (1,8,9),true,(17373/62500)⟩, ⟨areaIndex (1,2,8),true,(7073/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[248, 2, 281, 21, 302, 59, 291],⟨areaIndex (0,5,8),true,(15803/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[248, 5, 20, 14, 287, 278, 18],⟨areaIndex (2,7,9),true,(63503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[248, 36, 12, 283, 252, 205, 279],⟨areaIndex (2,3,8),false,(157693/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 267, 65, 12, 279, 273, 263],⟨areaIndex (4,5,7),true,(120423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[245, 263, 7, 45, 22, 279, 11],⟨areaIndex (2,7,8),true,(159621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[246, 264, 8, 46, 37, 265, 262],⟨areaIndex (5,7,8),true,(3281/31250)⟩⟩,
   .regular ⟨.polynomial 38,[270, 7],⟨areaIndex (0,3,4),true,(732519/1000000)⟩⟩, .regular ⟨.polynomial 39,[271, 1],⟨areaIndex (0,3,5),true,(352421/500000)⟩⟩,
   .regular ⟨.polynomial 40,[272, 9],⟨areaIndex (1,3,4),true,(732519/1000000)⟩⟩, .regular ⟨.polynomial 41,[273, 3],⟨areaIndex (2,3,5),true,(352421/500000)⟩⟩,
   .regular ⟨.polynomial 1,[21, 291, 285],⟨areaIndex (1,2,4),true,(25771/62500)⟩⟩, .regular ⟨.polynomial 43,[24, 41, 275],⟨areaIndex (1,3,8),true,(90047/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(90047/250000)⟩, ⟨areaIndex (1,2,4),true,(25771/62500)⟩, ⟨areaIndex (2,3,5),true,(352421/500000)⟩,
   ⟨areaIndex (1,3,4),true,(732519/1000000)⟩, ⟨areaIndex (0,3,5),true,(352421/500000)⟩, ⟨areaIndex (0,3,4),true,(732519/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(3281/31250)⟩, ⟨areaIndex (2,7,8),true,(159621/1000000)⟩, ⟨areaIndex (4,5,7),true,(120423/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(157693/250000)⟩, ⟨areaIndex (2,7,9),true,(63503/500000)⟩, ⟨areaIndex (0,5,8),true,(15803/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 66,[293, 42, 13],⟨areaIndex (1,4,7),true,(378073/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 8, 277],⟨areaIndex (2,3,8),true,(191091/500000)⟩⟩,
   .regular ⟨.polynomial 44,[288, 21, 271],⟨areaIndex (2,5,9),true,(391259/1000000)⟩⟩, .regular ⟨.polynomial 45,[56, 18, 274],⟨areaIndex (3,4,9),true,(74401/200000)⟩⟩,
   .regular ⟨.polynomial 47,[280, 19, 30],⟨areaIndex (3,8,9),true,(307703/1000000)⟩⟩, .regular ⟨.polynomial 61,[322, 9, 319, 317, 32],⟨areaIndex (0,2,5),true,(86377/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 45, 304, 9, 264],⟨areaIndex (1,2,3),true,(160397/1000000)⟩⟩, .regular ⟨.polynomial 4,[323, 60, 312, 10, 274],⟨areaIndex (1,3,7),true,(57507/500000)⟩⟩,
   .regular ⟨.polynomial 5,[320, 4, 13, 297, 223],⟨areaIndex (0,3,9),true,(247473/1000000)⟩⟩, .regular ⟨.polynomial 6,[321, 25, 314, 11, 275],⟨areaIndex (2,3,7),true,(130189/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 286, 315, 24, 22],⟨areaIndex (3,4,7),true,(45069/250000)⟩⟩, .regular ⟨.polynomial 9,[15, 287, 316, 55, 23],⟨areaIndex (3,5,7),true,(167711/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(167711/1000000)⟩, ⟨areaIndex (3,4,7),true,(45069/250000)⟩, ⟨areaIndex (2,3,7),true,(130189/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(247473/1000000)⟩, ⟨areaIndex (1,3,7),true,(57507/500000)⟩, ⟨areaIndex (1,2,3),true,(160397/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(86377/250000)⟩, ⟨areaIndex (3,8,9),true,(307703/1000000)⟩, ⟨areaIndex (3,4,9),true,(74401/200000)⟩,
   ⟨areaIndex (2,5,9),true,(391259/1000000)⟩, ⟨areaIndex (2,3,8),true,(191091/500000)⟩, ⟨areaIndex (1,4,7),true,(378073/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 62,[317, 7, 3, 288, 24],⟨areaIndex (3,7,9),true,(10493/100000)⟩⟩, .regular ⟨.polynomial 51,[328, 27, 18, 306, 273],⟨areaIndex (0,4,8),true,(53091/500000)⟩⟩,
   .regular ⟨.polynomial 52,[308, 50, 286, 330, 307, 18, 281],⟨areaIndex (1,5,8),true,(154761/1000000)⟩⟩, .regular ⟨.polynomial 12,[301, 6, 284, 327, 12, 51, 281],⟨areaIndex (2,8,9),true,(207207/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[328, 309, 14, 331, 52, 17, 276],⟨areaIndex (0,2,8),true,(59813/250000)⟩⟩, .regular ⟨.polynomial 63,[5, 310, 23, 20, 293, 311, 41],⟨areaIndex (3,5,8),true,(23383/125000)⟩⟩,
   .regular ⟨.polynomial 55,[323, 305, 294, 329, 54, 56, 233],⟨areaIndex (0,7,8),true,(155239/1000000)⟩⟩, .regular ⟨.polynomial 64,[11, 306, 295, 20, 19, 57, 234],⟨areaIndex (1,7,8),true,(15969/100000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 17, 15, 14, 11, 306, 236],⟨areaIndex (0,8,9),true,(143941/500000)⟩⟩, .regular ⟨.polynomial 70,[14, 292, 310, 20, 319, 10, 38],⟨areaIndex (1,3,9),true,(190241/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 293, 19, 11, 311, 30, 240],⟨areaIndex (2,4,7),true,(187113/1000000)⟩⟩, .regular ⟨.polynomial 57,[335, 294, 28, 33, 334, 10, 238],⟨areaIndex (0,7,9),true,(29023/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(29023/125000)⟩, ⟨areaIndex (2,4,7),true,(187113/1000000)⟩, ⟨areaIndex (1,3,9),true,(190241/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(143941/500000)⟩, ⟨areaIndex (1,7,8),true,(15969/100000)⟩, ⟨areaIndex (0,7,8),true,(155239/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23383/125000)⟩, ⟨areaIndex (0,2,8),true,(59813/250000)⟩, ⟨areaIndex (2,8,9),true,(207207/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(154761/1000000)⟩, ⟨areaIndex (0,4,8),true,(53091/500000)⟩, ⟨areaIndex (3,7,9),true,(10493/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[329, 5, 300],⟨areaIndex (0,3,8),true,(341239/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 6, 38],⟨areaIndex (0,4,7),true,(39409/100000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 7, 32],⟨areaIndex (0,5,7),true,(418261/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 7, 303],⟨areaIndex (1,3,8),true,(45963/125000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 8, 34],⟨areaIndex (1,5,7),true,(419443/1000000)⟩⟩, .regular ⟨.polynomial 71,[245, 315, 11],⟨areaIndex (2,3,8),false,(78367/125000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 37, 306],⟨areaIndex (2,3,8),true,(38281/100000)⟩⟩, .regular ⟨.polynomial 30,[317, 15, 300],⟨areaIndex (2,5,9),true,(393207/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[308, 19, 58],⟨areaIndex (3,8,9),true,(77543/250000)⟩⟩, .regular ⟨.polynomial 32,[38],⟨areaIndex (0,1,3),false,(267481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[302, 321, 20, 17, 10, 44, 305],⟨areaIndex (7,8,9),true,(5649/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[302, 24, 9, 340, 351, 38],⟨areaIndex (1,3,7),true,(11571/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(11571/100000)⟩, ⟨areaIndex (7,8,9),true,(5649/50000)⟩, ⟨areaIndex (0,1,3),false,(267481/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(77543/250000)⟩, ⟨areaIndex (2,5,9),true,(393207/1000000)⟩, ⟨areaIndex (2,3,8),true,(38281/100000)⟩,
   ⟨areaIndex (2,3,8),false,(78367/125000)⟩, ⟨areaIndex (1,5,7),true,(419443/1000000)⟩, ⟨areaIndex (1,3,8),true,(45963/125000)⟩,
   ⟨areaIndex (0,5,7),true,(418261/1000000)⟩, ⟨areaIndex (0,4,7),true,(39409/100000)⟩, ⟨areaIndex (0,3,8),true,(341239/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[303, 25, 10, 341, 351, 296],⟨areaIndex (1,4,7),false,(561661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[304, 51, 23, 12, 354, 30, 38],⟨areaIndex (1,2,8),true,(232927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[304, 26, 11, 343, 350, 40],⟨areaIndex (2,3,7),true,(65489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[305, 21, 50, 14, 305],⟨areaIndex (0,5,8),false,(175917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[306, 22, 51, 15, 348, 329, 8],⟨areaIndex (2,8,9),true,(209393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[53, 317, 22, 346, 307, 1],⟨areaIndex (0,5,7),false,(38371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[54, 318, 23, 347, 353, 257, 329],⟨areaIndex (2,4,7),false,(346589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[55, 319, 24, 348, 47, 25],⟨areaIndex (3,5,7),true,(84287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[56, 320, 25, 349, 35, 11],⟨areaIndex (3,7,9),true,(105397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 51, 26, 56, 50, 327, 34],⟨areaIndex (3,4,8),true,(3513/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[309, 315, 25, 57, 20, 54, 317],⟨areaIndex (4,7,8),true,(16723/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[307, 1, 340, 19, 363, 314],⟨areaIndex (0,3,8),false,(488069/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(488069/1000000)⟩, ⟨areaIndex (4,7,8),true,(16723/125000)⟩, ⟨areaIndex (3,4,8),true,(3513/15625)⟩,
   ⟨areaIndex (3,7,9),true,(105397/1000000)⟩, ⟨areaIndex (3,5,7),true,(84287/500000)⟩, ⟨areaIndex (2,4,7),false,(346589/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(38371/62500)⟩, ⟨areaIndex (2,8,9),true,(209393/1000000)⟩, ⟨areaIndex (0,5,8),false,(175917/500000)⟩,
   ⟨areaIndex (2,3,7),true,(65489/500000)⟩, ⟨areaIndex (1,2,8),true,(232927/1000000)⟩, ⟨areaIndex (1,4,7),false,(561661/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[308, 2, 341, 20, 362, 52, 351],⟨areaIndex (0,5,8),true,(79073/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[308, 5, 20, 13, 347, 338, 17],⟨areaIndex (2,7,9),true,(128081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[20, 326, 57, 11, 338, 332, 322],⟨areaIndex (4,5,7),true,(120591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[304, 322, 6, 40, 20, 338, 10],⟨areaIndex (2,7,8),true,(16207/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[305, 323, 7, 41, 34, 324, 321],⟨areaIndex (5,7,8),true,(21121/200000)⟩⟩, .regular ⟨.polynomial 38,[329, 6],⟨areaIndex (0,3,4),true,(366817/500000)⟩⟩,
   .regular ⟨.polynomial 39,[330, 1],⟨areaIndex (0,3,5),true,(141091/200000)⟩⟩, .regular ⟨.polynomial 40,[331, 8],⟨areaIndex (1,3,4),true,(366817/500000)⟩⟩,
   .regular ⟨.polynomial 41,[332, 3],⟨areaIndex (2,3,5),true,(141091/200000)⟩⟩, .regular ⟨.polynomial 1,[19, 350, 344],⟨areaIndex (1,2,4),true,(418927/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 38, 334],⟨areaIndex (1,3,8),true,(921/2500)⟩⟩, .regular ⟨.polynomial 66,[352, 39, 12],⟨areaIndex (1,4,7),true,(193237/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(193237/500000)⟩, ⟨areaIndex (1,3,8),true,(921/2500)⟩, ⟨areaIndex (1,2,4),true,(418927/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(141091/200000)⟩, ⟨areaIndex (1,3,4),true,(366817/500000)⟩, ⟨areaIndex (0,3,5),true,(141091/200000)⟩,
   ⟨areaIndex (0,3,4),true,(366817/500000)⟩, ⟨areaIndex (5,7,8),true,(21121/200000)⟩, ⟨areaIndex (2,7,8),true,(16207/100000)⟩,
   ⟨areaIndex (4,5,7),true,(120591/1000000)⟩, ⟨areaIndex (2,7,9),true,(128081/1000000)⟩, ⟨areaIndex (0,5,8),true,(79073/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 68,[21, 8, 336],⟨areaIndex (2,3,8),true,(6032/15625)⟩⟩, .regular ⟨.polynomial 44,[347, 20, 330],⟨areaIndex (2,5,9),true,(395393/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[51, 17, 333],⟨areaIndex (3,4,9),true,(378673/1000000)⟩⟩, .regular ⟨.polynomial 47,[339, 18, 28],⟨areaIndex (3,8,9),true,(311377/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[381, 9, 378, 376, 30],⟨areaIndex (0,2,5),true,(87093/250000)⟩⟩, .regular ⟨.polynomial 49,[7, 43, 363, 9, 323],⟨areaIndex (1,2,3),true,(166441/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[382, 55, 371, 10, 333],⟨areaIndex (1,3,7),true,(23167/200000)⟩⟩, .regular ⟨.polynomial 5,[379, 4, 13, 356, 282],⟨areaIndex (0,3,9),true,(250359/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[380, 24, 373, 11, 334],⟨areaIndex (2,3,7),true,(131333/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 345, 374, 23, 21],⟨areaIndex (3,4,7),true,(22829/125000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 346, 375, 52, 22],⟨areaIndex (3,5,7),true,(85033/500000)⟩⟩, .regular ⟨.polynomial 62,[376, 7, 3, 347, 23],⟨areaIndex (3,7,9),true,(107037/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(107037/1000000)⟩, ⟨areaIndex (3,5,7),true,(85033/500000)⟩, ⟨areaIndex (3,4,7),true,(22829/125000)⟩,
   ⟨areaIndex (2,3,7),true,(131333/1000000)⟩, ⟨areaIndex (0,3,9),true,(250359/1000000)⟩, ⟨areaIndex (1,3,7),true,(23167/200000)⟩,
   ⟨areaIndex (1,2,3),true,(166441/1000000)⟩, ⟨areaIndex (0,2,5),true,(87093/250000)⟩, ⟨areaIndex (3,8,9),true,(311377/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(378673/1000000)⟩, ⟨areaIndex (2,5,9),true,(395393/1000000)⟩, ⟨areaIndex (2,3,8),true,(6032/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[387, 26, 18, 365, 332],⟨areaIndex (0,4,8),true,(427/4000)⟩⟩, .regular ⟨.polynomial 52,[367, 48, 345, 389, 366, 18, 340],⟨areaIndex (1,5,8),true,(155597/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[360, 6, 343, 386, 12, 49, 340],⟨areaIndex (2,8,9),true,(211083/1000000)⟩⟩, .regular ⟨.polynomial 69,[387, 368, 14, 390, 50, 17, 335],⟨areaIndex (0,2,8),true,(24441/100000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 369, 23, 20, 352, 370, 39],⟨areaIndex (3,5,8),true,(94969/500000)⟩⟩, .regular ⟨.polynomial 55,[382, 364, 353, 388, 52, 54, 292],⟨areaIndex (0,7,8),true,(158077/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 365, 354, 20, 19, 55, 293],⟨areaIndex (1,7,8),true,(20573/125000)⟩⟩, .regular ⟨.polynomial 17,[54, 17, 15, 14, 11, 365, 295],⟨areaIndex (0,8,9),true,(147013/500000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 351, 369, 20, 378, 10, 37],⟨areaIndex (1,3,9),true,(24671/125000)⟩⟩, .regular ⟨.polynomial 18,[24, 352, 19, 11, 370, 30, 299],⟨areaIndex (2,4,7),true,(23667/125000)⟩⟩,
   .regular ⟨.polynomial 57,[394, 353, 28, 32, 393, 10, 297],⟨areaIndex (0,7,9),true,(117389/500000)⟩⟩, .regular ⟨.polynomial 24,[388, 5, 359],⟨areaIndex (0,3,8),true,(344077/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(344077/1000000)⟩, ⟨areaIndex (0,7,9),true,(117389/500000)⟩, ⟨areaIndex (2,4,7),true,(23667/125000)⟩,
   ⟨areaIndex (1,3,9),true,(24671/125000)⟩, ⟨areaIndex (0,8,9),true,(147013/500000)⟩, ⟨areaIndex (1,7,8),true,(20573/125000)⟩,
   ⟨areaIndex (0,7,8),true,(158077/1000000)⟩, ⟨areaIndex (3,5,8),true,(94969/500000)⟩, ⟨areaIndex (0,2,8),true,(24441/100000)⟩,
   ⟨areaIndex (2,8,9),true,(211083/1000000)⟩, ⟨areaIndex (1,5,8),true,(155597/1000000)⟩, ⟨areaIndex (0,4,8),true,(427/4000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[11, 6, 37],⟨areaIndex (0,4,7),true,(398611/1000000)⟩⟩, .regular ⟨.polynomial 26,[36, 7, 32],⟨areaIndex (0,5,7),true,(105457/250000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 7, 362],⟨areaIndex (1,3,8),true,(373419/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 8, 34],⟨areaIndex (1,5,7),true,(212893/500000)⟩⟩,
   .regular ⟨.polynomial 71,[304, 374, 11],⟨areaIndex (2,3,8),false,(312031/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 37, 365],⟨areaIndex (2,3,8),true,(386403/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[376, 15, 359],⟨areaIndex (2,5,9),true,(397083/1000000)⟩⟩, .regular ⟨.polynomial 65,[367, 19, 56],⟨areaIndex (3,8,9),true,(313017/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38],⟨areaIndex (0,1,3),false,(133183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[361, 380, 20, 17, 10, 43, 364],⟨areaIndex (7,8,9),true,(113433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[361, 24, 9, 399, 410, 38],⟨areaIndex (1,3,7),true,(4651/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[362, 25, 10, 400, 410, 355],⟨areaIndex (1,4,7),false,(111773/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(111773/200000)⟩, ⟨areaIndex (1,3,7),true,(4651/40000)⟩, ⟨areaIndex (7,8,9),true,(113433/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(133183/500000)⟩, ⟨areaIndex (3,8,9),true,(313017/1000000)⟩, ⟨areaIndex (2,5,9),true,(397083/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(386403/1000000)⟩, ⟨areaIndex (2,3,8),false,(312031/500000)⟩, ⟨areaIndex (1,5,7),true,(212893/500000)⟩,
   ⟨areaIndex (1,3,8),true,(373419/1000000)⟩, ⟨areaIndex (0,5,7),true,(105457/250000)⟩, ⟨areaIndex (0,4,7),true,(398611/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[363, 50, 23, 12, 413, 30, 38],⟨areaIndex (1,2,8),true,(9503/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[363, 26, 11, 402, 409, 40],⟨areaIndex (2,3,7),true,(32959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[364, 21, 49, 14, 364],⟨areaIndex (0,5,8),false,(173061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[365, 22, 50, 15, 407, 388, 8],⟨areaIndex (2,8,9),true,(52969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[52, 376, 22, 405, 366, 1],⟨areaIndex (0,5,7),false,(24427/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[53, 377, 23, 406, 412, 316, 388],⟨areaIndex (2,4,7),false,(171767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[54, 378, 24, 407, 47, 25],⟨areaIndex (3,5,7),true,(85307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[55, 379, 25, 408, 35, 11],⟨areaIndex (3,7,9),true,(107349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 51, 26, 55, 50, 386, 34],⟨areaIndex (3,4,8),true,(226997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[368, 374, 25, 56, 20, 54, 376],⟨areaIndex (4,7,8),true,(134509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[366, 1, 399, 19, 422, 373],⟨areaIndex (0,3,8),false,(121407/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[367, 2, 400, 20, 421, 52, 410],⟨areaIndex (0,5,8),true,(158211/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(158211/1000000)⟩, ⟨areaIndex (0,3,8),false,(121407/250000)⟩, ⟨areaIndex (4,7,8),true,(134509/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(226997/1000000)⟩, ⟨areaIndex (3,7,9),true,(107349/1000000)⟩, ⟨areaIndex (3,5,7),true,(85307/500000)⟩,
   ⟨areaIndex (2,4,7),false,(171767/500000)⟩, ⟨areaIndex (0,5,7),false,(24427/40000)⟩, ⟨areaIndex (2,8,9),true,(52969/250000)⟩,
   ⟨areaIndex (0,5,8),false,(173061/500000)⟩, ⟨areaIndex (2,3,7),true,(32959/250000)⟩, ⟨areaIndex (1,2,8),true,(9503/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[367, 5, 20, 13, 406, 397, 17],⟨areaIndex (2,7,9),true,(32177/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[20, 385, 57, 11, 397, 391, 381],⟨areaIndex (4,5,7),true,(60359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[363, 381, 6, 40, 53, 398, 19],⟨areaIndex (2,5,7),true,(367221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[364, 382, 7, 41, 21, 398, 11],⟨areaIndex (2,7,8),true,(409/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[365, 383, 8, 42, 35, 384, 381],⟨areaIndex (5,7,8),true,(10599/100000)⟩⟩, .regular ⟨.polynomial 38,[389, 7],⟨areaIndex (0,3,4),true,(734359/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[390, 1],⟨areaIndex (0,3,5),true,(8823/12500)⟩⟩, .regular ⟨.polynomial 40,[391, 9],⟨areaIndex (1,3,4),true,(734359/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[392, 3],⟨areaIndex (2,3,5),true,(8823/12500)⟩⟩, .regular ⟨.polynomial 1,[20, 410, 404],⟨areaIndex (1,2,4),true,(16943/40000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 39, 394],⟨areaIndex (1,3,8),true,(373859/1000000)⟩⟩, .regular ⟨.polynomial 66,[412, 40, 13],⟨areaIndex (1,4,7),true,(392093/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(392093/1000000)⟩, ⟨areaIndex (1,3,8),true,(373859/1000000)⟩, ⟨areaIndex (1,2,4),true,(16943/40000)⟩,
   ⟨areaIndex (2,3,5),true,(8823/12500)⟩, ⟨areaIndex (1,3,4),true,(734359/1000000)⟩, ⟨areaIndex (0,3,5),true,(8823/12500)⟩,
   ⟨areaIndex (0,3,4),true,(734359/1000000)⟩, ⟨areaIndex (5,7,8),true,(10599/100000)⟩, ⟨areaIndex (2,7,8),true,(409/2500)⟩,
   ⟨areaIndex (2,5,7),true,(367221/1000000)⟩, ⟨areaIndex (4,5,7),true,(60359/500000)⟩, ⟨areaIndex (2,7,9),true,(32177/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 68,[22, 8, 396],⟨areaIndex (2,3,8),true,(97109/250000)⟩⟩, .regular ⟨.polynomial 44,[407, 21, 390],⟨areaIndex (2,5,9),true,(99469/250000)⟩⟩,
   .regular ⟨.polynomial 45,[52, 18, 393],⟨areaIndex (3,4,9),true,(382981/1000000)⟩⟩, .regular ⟨.polynomial 47,[399, 19, 29],⟨areaIndex (3,8,9),true,(156891/500000)⟩⟩,
   .regular ⟨.polynomial 61,[441, 9, 438, 436, 31],⟨areaIndex (0,2,5),true,(69993/200000)⟩⟩, .regular ⟨.polynomial 49,[7, 44, 423, 9, 383],⟨areaIndex (1,2,3),true,(170909/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[442, 56, 431, 10, 393],⟨areaIndex (1,3,7),true,(29089/250000)⟩⟩, .regular ⟨.polynomial 5,[439, 4, 13, 416, 342],⟨areaIndex (0,3,9),true,(3941/15625)⟩⟩,
   .regular ⟨.polynomial 6,[440, 25, 433, 11, 394],⟨areaIndex (2,3,7),true,(132061/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 405, 434, 24, 22],⟨areaIndex (3,4,7),true,(23013/125000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 406, 435, 53, 23],⟨areaIndex (3,5,7),true,(34309/200000)⟩⟩, .regular ⟨.polynomial 62,[436, 7, 3, 407, 24],⟨areaIndex (3,7,9),true,(13549/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(13549/125000)⟩, ⟨areaIndex (3,5,7),true,(34309/200000)⟩, ⟨areaIndex (3,4,7),true,(23013/125000)⟩,
   ⟨areaIndex (2,3,7),true,(132061/1000000)⟩, ⟨areaIndex (0,3,9),true,(3941/15625)⟩, ⟨areaIndex (1,3,7),true,(29089/250000)⟩,
   ⟨areaIndex (1,2,3),true,(170909/1000000)⟩, ⟨areaIndex (0,2,5),true,(69993/200000)⟩, ⟨areaIndex (3,8,9),true,(156891/500000)⟩,
   ⟨areaIndex (3,4,9),true,(382981/1000000)⟩, ⟨areaIndex (2,5,9),true,(99469/250000)⟩, ⟨areaIndex (2,3,8),true,(97109/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 51,[447, 27, 18, 425, 392],⟨areaIndex (0,4,8),true,(107103/1000000)⟩⟩, .regular ⟨.polynomial 52,[427, 49, 405, 449, 426, 18, 400],⟨areaIndex (1,5,8),true,(156133/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[420, 6, 403, 446, 12, 50, 400],⟨areaIndex (2,8,9),true,(106763/500000)⟩⟩, .regular ⟨.polynomial 69,[447, 428, 14, 450, 51, 17, 395],⟨areaIndex (0,2,8),true,(123953/500000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 429, 23, 20, 412, 430, 40],⟨areaIndex (3,5,8),true,(191777/1000000)⟩⟩, .regular ⟨.polynomial 55,[442, 424, 413, 448, 53, 55, 352],⟨areaIndex (0,7,8),true,(1279/8000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 425, 414, 20, 19, 56, 353],⟨areaIndex (1,7,8),true,(8391/50000)⟩⟩, .regular ⟨.polynomial 17,[55, 17, 15, 14, 11, 425, 355],⟨areaIndex (0,8,9),true,(297871/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 411, 429, 20, 438, 10, 38],⟨areaIndex (1,3,9),true,(202253/1000000)⟩⟩, .regular ⟨.polynomial 18,[24, 412, 19, 11, 430, 31, 359],⟨areaIndex (2,4,7),true,(190717/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[454, 413, 28, 33, 453, 10, 357],⟨areaIndex (0,7,9),true,(236383/1000000)⟩⟩, .regular ⟨.polynomial 72,[7, 10, 430],⟨areaIndex (0,2,4),true,(448009/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(448009/1000000)⟩, ⟨areaIndex (0,7,9),true,(236383/1000000)⟩, ⟨areaIndex (2,4,7),true,(190717/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(202253/1000000)⟩, ⟨areaIndex (0,8,9),true,(297871/1000000)⟩, ⟨areaIndex (1,7,8),true,(8391/50000)⟩,
   ⟨areaIndex (0,7,8),true,(1279/8000)⟩, ⟨areaIndex (3,5,8),true,(191777/1000000)⟩, ⟨areaIndex (0,2,8),true,(123953/500000)⟩,
   ⟨areaIndex (2,8,9),true,(106763/500000)⟩, ⟨areaIndex (1,5,8),true,(156133/1000000)⟩, ⟨areaIndex (0,4,8),true,(107103/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[449, 6, 420],⟨areaIndex (0,3,8),true,(2767/8000)⟩⟩, .regular ⟨.polynomial 25,[12, 7, 39],⟨areaIndex (0,4,7),true,(401487/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 8, 33],⟨areaIndex (0,5,7),true,(106019/250000)⟩⟩, .regular ⟨.polynomial 28,[20, 8, 423],⟨areaIndex (1,3,8),true,(47147/125000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 9, 35],⟨areaIndex (1,5,7),true,(429943/1000000)⟩⟩, .regular ⟨.polynomial 71,[365, 435, 12],⟨areaIndex (2,3,8),false,(622223/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 38, 426],⟨areaIndex (2,3,8),true,(388661/1000000)⟩⟩, .regular ⟨.polynomial 30,[437, 16, 420],⟨areaIndex (2,5,9),true,(199763/500000)⟩⟩,
   .regular ⟨.polynomial 65,[428, 20, 58],⟨areaIndex (3,8,9),true,(12593/40000)⟩⟩, .regular ⟨.polynomial 32,[39],⟨areaIndex (0,1,3),false,(265641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[422, 441, 21, 18, 11, 45, 425],⟨areaIndex (7,8,9),true,(113709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[422, 25, 9, 460, 471, 39],⟨areaIndex (1,3,7),true,(11663/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(11663/100000)⟩, ⟨areaIndex (7,8,9),true,(113709/1000000)⟩, ⟨areaIndex (0,1,3),false,(265641/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(12593/40000)⟩, ⟨areaIndex (2,5,9),true,(199763/500000)⟩, ⟨areaIndex (2,3,8),true,(388661/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(622223/1000000)⟩, ⟨areaIndex (1,5,7),true,(429943/1000000)⟩, ⟨areaIndex (1,3,8),true,(47147/125000)⟩,
   ⟨areaIndex (0,5,7),true,(106019/250000)⟩, ⟨areaIndex (0,4,7),true,(401487/1000000)⟩, ⟨areaIndex (0,3,8),true,(2767/8000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[423, 26, 10, 461, 471, 416],⟨areaIndex (1,4,7),false,(557119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[424, 52, 24, 12, 474, 31, 39],⟨areaIndex (1,2,8),true,(240827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[424, 27, 11, 463, 470, 41],⟨areaIndex (2,3,7),true,(1059/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[425, 22, 51, 14, 425],⟨areaIndex (0,5,8),false,(68497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[53, 436, 22, 465, 426, 0],⟨areaIndex (0,5,7),false,(38039/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[54, 437, 23, 466, 17, 376, 448],⟨areaIndex (2,4,7),false,(68249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[55, 438, 24, 467, 47, 25],⟨areaIndex (3,5,7),true,(171897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[56, 439, 25, 468, 35, 10],⟨areaIndex (3,7,9),true,(6787/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 51, 26, 56, 50, 446, 34],⟨areaIndex (3,4,8),true,(228373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[428, 434, 25, 57, 19, 55, 436],⟨areaIndex (4,7,8),true,(134977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[426, 1, 459, 18, 482, 433],⟨areaIndex (0,3,8),false,(484077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[427, 2, 460, 19, 482, 53],⟨areaIndex (0,4,8),true,(107279/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(107279/1000000)⟩, ⟨areaIndex (0,3,8),false,(484077/1000000)⟩, ⟨areaIndex (4,7,8),true,(134977/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(228373/1000000)⟩, ⟨areaIndex (3,7,9),true,(6787/62500)⟩, ⟨areaIndex (3,5,7),true,(171897/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(68249/200000)⟩, ⟨areaIndex (0,5,7),false,(38039/62500)⟩, ⟨areaIndex (0,5,8),false,(68497/200000)⟩,
   ⟨areaIndex (2,3,7),true,(1059/8000)⟩, ⟨areaIndex (1,2,8),true,(240827/1000000)⟩, ⟨areaIndex (1,4,7),false,(557119/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[428, 3, 461, 20, 482, 53, 471],⟨areaIndex (0,5,8),true,(39563/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[428, 6, 20, 13, 467, 458, 17],⟨areaIndex (2,7,9),true,(25821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[386, 7, 59, 11, 487, 486, 484],⟨areaIndex (0,1,7),true,(23603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[21, 447, 59, 12, 459, 453, 443],⟨areaIndex (4,5,7),true,(151/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[425, 443, 8, 42, 55, 460, 20],⟨areaIndex (2,5,7),true,(92043/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[426, 444, 9, 43, 22, 460, 38],⟨areaIndex (2,7,8),true,(164593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[427, 445, 10, 44, 37, 446, 443],⟨areaIndex (5,7,8),true,(26559/250000)⟩⟩, .regular ⟨.polynomial 38,[451, 9],⟨areaIndex (0,3,4),true,(734827/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[452, 1],⟨areaIndex (0,3,5),true,(353043/500000)⟩⟩, .regular ⟨.polynomial 40,[453, 11],⟨areaIndex (1,3,4),true,(734827/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[454, 3],⟨areaIndex (2,3,5),true,(353043/500000)⟩⟩, .regular ⟨.polynomial 73,[43, 11, 466],⟨areaIndex (0,2,4),true,(89637/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(89637/200000)⟩, ⟨areaIndex (2,3,5),true,(353043/500000)⟩, ⟨areaIndex (1,3,4),true,(734827/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(353043/500000)⟩, ⟨areaIndex (0,3,4),true,(734827/1000000)⟩, ⟨areaIndex (5,7,8),true,(26559/250000)⟩,
   ⟨areaIndex (2,7,8),true,(164593/1000000)⟩, ⟨areaIndex (2,5,7),true,(92043/250000)⟩, ⟨areaIndex (4,5,7),true,(151/1250)⟩,
   ⟨areaIndex (0,1,7),true,(23603/200000)⟩, ⟨areaIndex (2,7,9),true,(25821/200000)⟩, ⟨areaIndex (0,5,8),true,(39563/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 1,[22, 473, 467],⟨areaIndex (1,2,4),true,(426827/1000000)⟩⟩, .regular ⟨.polynomial 43,[25, 42, 457],⟨areaIndex (1,3,8),true,(7549/20000)⟩⟩,
   .regular ⟨.polynomial 66,[475, 43, 16],⟨areaIndex (1,4,7),true,(395797/1000000)⟩⟩, .regular ⟨.polynomial 68,[24, 9, 459],⟨areaIndex (2,3,8),true,(24373/62500)⟩⟩,
   .regular ⟨.polynomial 45,[54, 20, 455],⟨areaIndex (3,4,9),true,(12053/31250)⟩⟩, .regular ⟨.polynomial 47,[461, 21, 30],⟨areaIndex (3,8,9),true,(315301/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[503, 9, 500, 498, 32],⟨areaIndex (0,2,5),true,(175503/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 46, 485, 9, 445],⟨areaIndex (1,2,3),true,(87013/500000)⟩⟩,
   .regular ⟨.polynomial 4,[504, 58, 493, 10, 455],⟨areaIndex (1,3,7),true,(116683/1000000)⟩⟩, .regular ⟨.polynomial 5,[501, 4, 13, 478, 404],⟨areaIndex (0,3,9),true,(253401/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[502, 27, 495, 11, 456],⟨areaIndex (2,3,7),true,(132519/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 467, 496, 26, 24],⟨areaIndex (3,4,7),true,(23131/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(23131/125000)⟩, ⟨areaIndex (2,3,7),true,(132519/1000000)⟩, ⟨areaIndex (0,3,9),true,(253401/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(116683/1000000)⟩, ⟨areaIndex (1,2,3),true,(87013/500000)⟩, ⟨areaIndex (0,2,5),true,(175503/500000)⟩,
   ⟨areaIndex (3,8,9),true,(315301/1000000)⟩, ⟨areaIndex (3,4,9),true,(12053/31250)⟩, ⟨areaIndex (2,3,8),true,(24373/62500)⟩,
   ⟨areaIndex (1,4,7),true,(395797/1000000)⟩, ⟨areaIndex (1,3,8),true,(7549/20000)⟩, ⟨areaIndex (1,2,4),true,(426827/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 9,[15, 468, 497, 55, 25],⟨areaIndex (3,5,7),true,(34499/200000)⟩⟩, .regular ⟨.polynomial 62,[498, 7, 3, 469, 26],⟨areaIndex (3,7,9),true,(54629/500000)⟩⟩,
   .regular ⟨.polynomial 51,[509, 29, 18, 487, 454],⟨areaIndex (0,4,8),true,(107329/1000000)⟩⟩, .regular ⟨.polynomial 52,[489, 50, 467, 511, 488, 18, 462],⟨areaIndex (1,5,8),true,(19559/125000)⟩⟩,
   .regular ⟨.polynomial 12,[482, 6, 465, 508, 44, 51, 462],⟨areaIndex (2,8,9),true,(26889/125000)⟩⟩, .regular ⟨.polynomial 69,[509, 490, 13, 512, 52, 16, 457],⟨areaIndex (0,2,8),true,(250261/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 491, 23, 20, 474, 492, 41],⟨areaIndex (3,5,8),true,(3859/20000)⟩⟩, .regular ⟨.polynomial 55,[504, 486, 475, 19, 54, 57, 414],⟨areaIndex (0,7,8),true,(10081/62500)⟩⟩,
   .regular ⟨.polynomial 64,[11, 487, 476, 19, 18, 58, 415],⟨areaIndex (1,7,8),true,(42487/250000)⟩⟩, .regular ⟨.polynomial 17,[56, 49, 15, 14, 11, 487, 417],⟨areaIndex (0,8,9),true,(150179/500000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 473, 491, 19, 500, 10, 40],⟨areaIndex (1,3,9),true,(102863/500000)⟩⟩, .regular ⟨.polynomial 18,[24, 474, 51, 11, 492, 31, 421],⟨areaIndex (2,4,7),true,(9581/50000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(9581/50000)⟩, ⟨areaIndex (1,3,9),true,(102863/500000)⟩, ⟨areaIndex (0,8,9),true,(150179/500000)⟩,
   ⟨areaIndex (1,7,8),true,(42487/250000)⟩, ⟨areaIndex (0,7,8),true,(10081/62500)⟩, ⟨areaIndex (3,5,8),true,(3859/20000)⟩,
   ⟨areaIndex (0,2,8),true,(250261/1000000)⟩, ⟨areaIndex (2,8,9),true,(26889/125000)⟩, ⟨areaIndex (1,5,8),true,(19559/125000)⟩,
   ⟨areaIndex (0,4,8),true,(107329/1000000)⟩, ⟨areaIndex (3,7,9),true,(54629/500000)⟩, ⟨areaIndex (3,5,7),true,(34499/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 57,[516, 475, 28, 34, 24, 10, 419],⟨areaIndex (0,7,9),true,(237743/1000000)⟩⟩, .regular ⟨.polynomial 74,[472, 510, 13],⟨areaIndex (0,4,7),false,(275927/500000)⟩⟩,
   .regular ⟨.polynomial 24,[511, 6, 482],⟨areaIndex (0,3,8),true,(10853/31250)⟩⟩, .regular ⟨.polynomial 25,[12, 7, 41],⟨areaIndex (0,4,7),true,(201801/500000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 8, 33],⟨areaIndex (0,5,7),true,(53223/125000)⟩⟩, .regular ⟨.polynomial 28,[20, 8, 485],⟨areaIndex (1,3,8),true,(379631/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 9, 35],⟨areaIndex (1,5,7),true,(27041/62500)⟩⟩, .regular ⟨.polynomial 71,[427, 497, 12],⟨areaIndex (2,3,8),false,(12421/20000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 38, 488],⟨areaIndex (2,3,8),true,(12191/31250)⟩⟩, .regular ⟨.polynomial 30,[499, 16, 482],⟨areaIndex (2,5,9),true,(50139/125000)⟩⟩,
   .regular ⟨.polynomial 65,[490, 20, 59],⟨areaIndex (3,8,9),true,(315967/1000000)⟩⟩, .regular ⟨.polynomial 32,[39],⟨areaIndex (0,1,3),false,(265173/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(265173/1000000)⟩, ⟨areaIndex (3,8,9),true,(315967/1000000)⟩, ⟨areaIndex (2,5,9),true,(50139/125000)⟩,
   ⟨areaIndex (2,3,8),true,(12191/31250)⟩, ⟨areaIndex (2,3,8),false,(12421/20000)⟩, ⟨areaIndex (1,5,7),true,(27041/62500)⟩,
   ⟨areaIndex (1,3,8),true,(379631/1000000)⟩, ⟨areaIndex (0,5,7),true,(53223/125000)⟩, ⟨areaIndex (0,4,7),true,(201801/500000)⟩,
   ⟨areaIndex (0,3,8),true,(10853/31250)⟩, ⟨areaIndex (0,4,7),false,(275927/500000)⟩, ⟨areaIndex (0,7,9),true,(237743/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[484, 503, 21, 18, 11, 46, 487],⟨areaIndex (7,8,9),true,(113923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[484, 25, 9, 522, 533, 39],⟨areaIndex (1,3,7),true,(116859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[485, 26, 10, 523, 533, 478],⟨areaIndex (1,4,7),false,(555999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[486, 54, 24, 12, 536, 31, 38],⟨areaIndex (1,2,8),true,(121589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[486, 27, 11, 525, 532, 41],⟨areaIndex (2,3,7),true,(132721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[487, 22, 52, 14, 487],⟨areaIndex (0,5,8),false,(339891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[55, 498, 22, 527, 488, 0],⟨areaIndex (0,5,7),false,(75907/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[56, 499, 23, 528, 46, 24],⟨areaIndex (3,5,7),true,(172721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[57, 500, 24, 529, 34, 9],⟨areaIndex (3,7,9),true,(21877/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 50, 25, 56, 49, 507, 33],⟨areaIndex (3,4,8),true,(229271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[489, 495, 24, 57, 18, 54, 497],⟨areaIndex (4,7,8),true,(67653/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[487, 1, 520, 17, 543, 494],⟨areaIndex (0,3,8),false,(96613/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(96613/200000)⟩, ⟨areaIndex (4,7,8),true,(67653/500000)⟩, ⟨areaIndex (3,4,8),true,(229271/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(21877/200000)⟩, ⟨areaIndex (3,5,7),true,(172721/1000000)⟩, ⟨areaIndex (0,5,7),false,(75907/125000)⟩,
   ⟨areaIndex (0,5,8),false,(339891/1000000)⟩, ⟨areaIndex (2,3,7),true,(132721/1000000)⟩, ⟨areaIndex (1,2,8),true,(121589/500000)⟩,
   ⟨areaIndex (1,4,7),false,(555999/1000000)⟩, ⟨areaIndex (1,3,7),true,(116859/1000000)⟩, ⟨areaIndex (7,8,9),true,(113923/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[488, 2, 521, 18, 543, 52],⟨areaIndex (0,4,8),true,(107443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[489, 3, 522, 19, 543, 52, 532],⟨areaIndex (0,5,8),true,(79139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[489, 6, 19, 12, 528, 519, 16],⟨areaIndex (2,7,9),true,(129363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[12, 4, 30, 524, 60, 25],⟨areaIndex (0,7,8),false,(296531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[448, 8, 59, 11, 549, 548, 546],⟨areaIndex (0,1,7),true,(369/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[21, 509, 59, 12, 521, 515, 505],⟨areaIndex (4,5,7),true,(30213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[487, 505, 9, 42, 21, 521, 37],⟨areaIndex (2,7,8),true,(82687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[488, 506, 10, 43, 36, 507, 504],⟨areaIndex (5,7,8),true,(106393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[512, 9],⟨areaIndex (0,3,4),true,(183789/250000)⟩⟩, .regular ⟨.polynomial 39,[513, 1],⟨areaIndex (0,3,5),true,(706243/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[514, 11],⟨areaIndex (1,3,4),true,(183789/250000)⟩⟩, .regular ⟨.polynomial 41,[515, 3],⟨areaIndex (2,3,5),true,(706243/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(706243/1000000)⟩, ⟨areaIndex (1,3,4),true,(183789/250000)⟩, ⟨areaIndex (0,3,5),true,(706243/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(183789/250000)⟩, ⟨areaIndex (5,7,8),true,(106393/1000000)⟩, ⟨areaIndex (2,7,8),true,(82687/500000)⟩,
   ⟨areaIndex (4,5,7),true,(30213/250000)⟩, ⟨areaIndex (0,1,7),true,(369/3125)⟩, ⟨areaIndex (0,7,8),false,(296531/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129363/1000000)⟩, ⟨areaIndex (0,5,8),true,(79139/500000)⟩, ⟨areaIndex (0,4,8),true,(107443/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 73,[42, 11, 527],⟨areaIndex (0,2,4),true,(28169/62500)⟩⟩, .regular ⟨.polynomial 1,[21, 534, 528],⟨areaIndex (1,2,4),true,(214589/500000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 41, 518],⟨areaIndex (1,3,8),true,(379807/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 8, 519],⟨areaIndex (2,3,8),true,(78219/200000)⟩⟩,
   .regular ⟨.polynomial 45,[52, 19, 515],⟨areaIndex (3,4,9),true,(387433/1000000)⟩⟩, .regular ⟨.polynomial 47,[521, 20, 28],⟨areaIndex (3,8,9),true,(79077/250000)⟩⟩,
   .regular ⟨.polynomial 61,[563, 8, 560, 558, 30],⟨areaIndex (0,2,5),true,(1099/3125)⟩⟩, .regular ⟨.polynomial 49,[5, 44, 545, 8, 505],⟨areaIndex (1,2,3),true,(11017/62500)⟩⟩,
   .regular ⟨.polynomial 4,[564, 56, 553, 9, 515],⟨areaIndex (1,3,7),true,(3653/31250)⟩⟩, .regular ⟨.polynomial 5,[561, 4, 12, 538, 464],⟨areaIndex (0,3,9),true,(127079/500000)⟩⟩,
   .regular ⟨.polynomial 6,[562, 26, 555, 10, 516],⟨areaIndex (2,3,7),true,(66407/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 527, 556, 25, 23],⟨areaIndex (3,4,7),true,(23209/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(23209/125000)⟩, ⟨areaIndex (2,3,7),true,(66407/500000)⟩, ⟨areaIndex (0,3,9),true,(127079/500000)⟩,
   ⟨areaIndex (1,3,7),true,(3653/31250)⟩, ⟨areaIndex (1,2,3),true,(11017/62500)⟩, ⟨areaIndex (0,2,5),true,(1099/3125)⟩,
   ⟨areaIndex (3,8,9),true,(79077/250000)⟩, ⟨areaIndex (3,4,9),true,(387433/1000000)⟩, ⟨areaIndex (2,3,8),true,(78219/200000)⟩,
   ⟨areaIndex (1,3,8),true,(379807/1000000)⟩, ⟨areaIndex (1,2,4),true,(214589/500000)⟩, ⟨areaIndex (0,2,4),true,(28169/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 9,[14, 528, 557, 53, 24],⟨areaIndex (3,5,7),true,(173113/1000000)⟩⟩, .regular ⟨.polynomial 51,[568, 27, 16, 546, 513],⟨areaIndex (0,4,8),true,(53739/500000)⟩⟩,
   .regular ⟨.polynomial 75,[559, 37, 49, 530, 22],⟨areaIndex (3,7,9),true,(110291/1000000)⟩⟩, .regular ⟨.polynomial 52,[549, 48, 527, 571, 548, 17, 522],⟨areaIndex (1,5,8),true,(156737/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[542, 6, 525, 568, 42, 49, 522],⟨areaIndex (2,8,9),true,(108231/500000)⟩⟩, .regular ⟨.polynomial 69,[569, 550, 13, 572, 50, 15, 517],⟨areaIndex (0,2,8),true,(126017/500000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 551, 22, 19, 534, 552, 39],⟨areaIndex (3,5,8),true,(193713/1000000)⟩⟩, .regular ⟨.polynomial 55,[564, 546, 535, 18, 52, 55, 474],⟨areaIndex (0,7,8),true,(162431/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 547, 536, 18, 17, 56, 475],⟨areaIndex (1,7,8),true,(171377/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 47, 15, 14, 11, 547, 477],⟨areaIndex (0,8,9),true,(302293/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 533, 48, 10, 551, 28, 480],⟨areaIndex (2,4,7),true,(12021/62500)⟩⟩, .regular ⟨.polynomial 57,[575, 534, 26, 32, 22, 8, 478],⟨areaIndex (0,7,9),true,(239093/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(239093/1000000)⟩, ⟨areaIndex (2,4,7),true,(12021/62500)⟩, ⟨areaIndex (0,8,9),true,(302293/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(171377/1000000)⟩, ⟨areaIndex (0,7,8),true,(162431/1000000)⟩, ⟨areaIndex (3,5,8),true,(193713/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(126017/500000)⟩, ⟨areaIndex (2,8,9),true,(108231/500000)⟩, ⟨areaIndex (1,5,8),true,(156737/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(110291/1000000)⟩, ⟨areaIndex (0,4,8),true,(53739/500000)⟩, ⟨areaIndex (3,5,7),true,(173113/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 74,[531, 569, 12],⟨areaIndex (0,4,7),false,(55123/100000)⟩⟩, .regular ⟨.polynomial 24,[570, 5, 541],⟨areaIndex (0,3,8),true,(348431/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 6, 39],⟨areaIndex (0,4,7),true,(81043/200000)⟩⟩, .regular ⟨.polynomial 26,[37, 7, 31],⟨areaIndex (0,5,7),true,(213551/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 7, 544],⟨areaIndex (1,3,8),true,(381273/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 8, 33],⟨areaIndex (1,5,7),true,(434507/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 35, 546],⟨areaIndex (2,3,8),true,(97797/250000)⟩⟩, .regular ⟨.polynomial 30,[557, 14, 540],⟨areaIndex (2,5,9),true,(201231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[540, 559, 18, 14, 8, 41, 543],⟨areaIndex (7,8,9),true,(22823/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[540, 21, 6, 578, 589, 34],⟨areaIndex (1,3,7),true,(29253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[541, 22, 7, 579, 589, 534],⟨areaIndex (1,4,7),false,(277629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[542, 49, 21, 9, 592, 27, 33],⟨areaIndex (1,2,8),true,(244927/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(244927/1000000)⟩, ⟨areaIndex (1,4,7),false,(277629/500000)⟩, ⟨areaIndex (1,3,7),true,(29253/250000)⟩,
   ⟨areaIndex (7,8,9),true,(22823/200000)⟩, ⟨areaIndex (2,5,9),true,(201231/500000)⟩, ⟨areaIndex (2,3,8),true,(97797/250000)⟩,
   ⟨areaIndex (1,5,7),true,(434507/1000000)⟩, ⟨areaIndex (1,3,8),true,(381273/1000000)⟩, ⟨areaIndex (0,5,7),true,(213551/500000)⟩,
   ⟨areaIndex (0,4,7),true,(81043/200000)⟩, ⟨areaIndex (0,3,8),true,(348431/1000000)⟩, ⟨areaIndex (0,4,7),false,(55123/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[542, 23, 8, 581, 588, 36],⟨areaIndex (2,3,7),true,(66473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[543, 18, 47, 11, 543],⟨areaIndex (0,5,8),false,(337993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[50, 554, 18, 583, 544, 0],⟨areaIndex (0,5,7),false,(606319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[51, 555, 19, 584, 41, 20],⟨areaIndex (3,5,7),true,(8663/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[1, 44, 20, 50, 43, 562, 28],⟨areaIndex (3,4,8),true,(229873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[544, 550, 19, 51, 14, 47, 552],⟨areaIndex (4,7,8),true,(33889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[542, 1, 575, 13, 598, 549],⟨areaIndex (0,3,8),false,(241193/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[543, 2, 576, 14, 598, 46],⟨areaIndex (0,4,8),true,(21511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[544, 3, 577, 15, 598, 46, 587],⟨areaIndex (0,5,8),true,(31659/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[544, 5, 15, 11, 583, 574, 13],⟨areaIndex (2,7,9),true,(12957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[11, 4, 25, 579, 53, 21],⟨areaIndex (0,7,8),false,(59101/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[540, 558, 32, 35, 16, 574, 30],⟨areaIndex (2,7,8),true,(165989/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(165989/1000000)⟩, ⟨areaIndex (0,7,8),false,(59101/200000)⟩, ⟨areaIndex (2,7,9),true,(12957/100000)⟩,
   ⟨areaIndex (0,5,8),true,(31659/200000)⟩, ⟨areaIndex (0,4,8),true,(21511/200000)⟩, ⟨areaIndex (0,3,8),false,(241193/500000)⟩,
   ⟨areaIndex (4,7,8),true,(33889/250000)⟩, ⟨areaIndex (3,4,8),true,(229873/1000000)⟩, ⟨areaIndex (3,5,7),true,(8663/50000)⟩,
   ⟨areaIndex (0,5,7),false,(606319/1000000)⟩, ⟨areaIndex (0,5,8),false,(337993/1000000)⟩, ⟨areaIndex (2,3,7),true,(66473/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[541, 559, 33, 36, 29, 560, 557],⟨areaIndex (5,7,8),true,(1664/15625)⟩⟩, .regular ⟨.polynomial 38,[565, 7],⟨areaIndex (0,3,4),true,(367703/500000)⟩⟩,
   .regular ⟨.polynomial 39,[566, 1],⟨areaIndex (0,3,5),true,(353173/500000)⟩⟩, .regular ⟨.polynomial 40,[567, 9],⟨areaIndex (1,3,4),true,(367703/500000)⟩⟩,
   .regular ⟨.polynomial 41,[568, 3],⟨areaIndex (2,3,5),true,(353173/500000)⟩⟩, .regular ⟨.polynomial 73,[35, 9, 580],⟨areaIndex (0,2,4),true,(452589/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 587, 581],⟨areaIndex (1,2,4),true,(430927/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 7, 571],⟨areaIndex (2,3,8),true,(78387/200000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 572, 601, 15, 13],⟨areaIndex (3,4,7),true,(186097/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 573, 602, 38, 14],⟨areaIndex (3,5,7),true,(173523/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[613, 17, 8, 591, 558],⟨areaIndex (0,4,8),true,(107581/1000000)⟩⟩, .regular ⟨.polynomial 75,[604, 26, 35, 575, 12],⟨areaIndex (3,7,9),true,(2779/25000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2779/25000)⟩, ⟨areaIndex (0,4,8),true,(107581/1000000)⟩, ⟨areaIndex (3,5,7),true,(173523/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(186097/1000000)⟩, ⟨areaIndex (2,3,8),true,(78387/200000)⟩, ⟨areaIndex (1,2,4),true,(430927/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(452589/1000000)⟩, ⟨areaIndex (2,3,5),true,(353173/500000)⟩, ⟨areaIndex (1,3,4),true,(367703/500000)⟩,
   ⟨areaIndex (0,3,5),true,(353173/500000)⟩, ⟨areaIndex (0,3,4),true,(367703/500000)⟩, ⟨areaIndex (5,7,8),true,(1664/15625)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 69,[612, 593, 4, 615, 34, 5, 560],⟨areaIndex (0,2,8),true,(63349/250000)⟩⟩, .regular ⟨.polynomial 63,[3, 594, 12, 9, 577, 595, 26],⟨areaIndex (3,5,8),true,(12139/62500)⟩⟩,
   .regular ⟨.polynomial 55,[607, 589, 578, 8, 36, 39, 517],⟨areaIndex (0,7,8),true,(81661/500000)⟩⟩, .regular ⟨.polynomial 57,[615, 574, 13, 17, 9, 3, 518],⟨areaIndex (0,7,9),true,(240183/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[609, 1, 580],⟨areaIndex (0,3,8),true,(174661/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 2, 16],⟨areaIndex (0,5,7),true,(428113/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 3, 17],⟨areaIndex (0,5,8),false,(336501/1000000)⟩⟩, .regular ⟨.polynomial 71,[523, 593, 5],⟨areaIndex (2,3,8),false,(9684/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[576, 595, 9, 7, 4, 22, 579],⟨areaIndex (7,8,9),true,(28567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[576, 28, 10, 4, 576],⟨areaIndex (3,4,8),false,(372999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[576, 12, 4, 615, 622, 17],⟨areaIndex (2,3,7),true,(26619/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[28, 587, 8, 616, 577, 4],⟨areaIndex (0,5,7),false,(302823/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(302823/500000)⟩, ⟨areaIndex (2,3,7),true,(26619/200000)⟩, ⟨areaIndex (3,4,8),false,(372999/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(28567/250000)⟩, ⟨areaIndex (2,3,8),false,(9684/15625)⟩, ⟨areaIndex (0,5,8),false,(336501/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(428113/1000000)⟩, ⟨areaIndex (0,3,8),true,(174661/500000)⟩, ⟨areaIndex (0,7,9),true,(240183/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(81661/500000)⟩, ⟨areaIndex (3,5,8),true,(12139/62500)⟩, ⟨areaIndex (0,2,8),true,(63349/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[29, 588, 9, 617, 21, 10],⟨areaIndex (3,5,7),true,(86811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,8, true⟩,[30, 589, 10, 618, 14, 3],⟨areaIndex (4,7,8),false,(208437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 25, 11, 29, 24, 596, 17],⟨areaIndex (3,4,8),true,(57573/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 591, 27, 4, 603, 597, 587],⟨areaIndex (4,5,7),true,(12091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[569, 587, 16, 19, 14, 588, 585],⟨areaIndex (5,7,8),true,(26641/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26641/250000)⟩, ⟨areaIndex (4,5,7),true,(12091/100000)⟩, ⟨areaIndex (3,4,8),true,(57573/250000)⟩,
   ⟨areaIndex (4,7,8),false,(208437/1000000)⟩, ⟨areaIndex (3,5,7),true,(86811/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(81661/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(57573/250000)⟩,
   ⟨areaIndex (3,5,7),true,(86811/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(12091/100000)⟩,
   ⟨areaIndex (4,7,8),false,(208437/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(26641/250000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(28567/250000)⟩]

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
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmpStage2
