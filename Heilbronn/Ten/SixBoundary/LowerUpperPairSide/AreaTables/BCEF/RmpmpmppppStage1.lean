module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((140673/1000000),(310133/500000)), ((1691/15625),(8683/31250)), ((74959/125000),(768917/1000000)), ((736857/1000000),(907/1000)), ((4597/15625),(16803/25000)), ((736857/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11727/25000),(658083/1000000)), ((92121/500000),(68077/200000)), ((109049/250000),(768917/1000000)), ((510877/1000000),(433217/500000)), ((924903/1000000),(1)), ((126137/250000),(674691/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(263143/1000000)⟩, ⟨areaIndex (2,5,9),false,(100615162669/125000000000)⟩, ⟨areaIndex (2,4,9),false,(75802726453/125000000000)⟩,
   ⟨areaIndex (2,4,5),false,(697591452971/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(118028813/125000000)⟩, ⟨areaIndex (2,3,4),false,(84672981/125000000)⟩,
   ⟨areaIndex (1,3,5),false,(15467737/15625000)⟩, ⟨areaIndex (1,2,9),false,(445763620863/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(660693/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(599248551/1000000000)⟩, ⟨areaIndex (0,4,9),false,(11754251/15625000)⟩, ⟨areaIndex (0,3,9),false,(100613/250000)⟩,
   ⟨areaIndex (0,3,5),false,(859327/1000000)⟩, ⟨areaIndex (0,3,4),false,(10686326527/15625000000)⟩, ⟨areaIndex (0,2,9),false,(26484572309/40000000000)⟩,
   ⟨areaIndex (0,2,8),false,(333107915989/500000000000)⟩, ⟨areaIndex (0,2,4),false,(755300275619/1000000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(606450031/3125000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(251447455259/500000000000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(736857/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(302408547029/1000000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(616972800367/1000000000000)⟩,
   ⟨areaIndex (1,5,8),true,(64656044273/250000000000)⟩, ⟨areaIndex (1,5,7),true,(4802437203/25000000000)⟩, ⟨areaIndex (1,4,9),true,(47630078447/125000000000)⟩,
   ⟨areaIndex (1,3,5),true,(736857/1000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(29641546539/125000000000)⟩, ⟨areaIndex (0,4,9),true,(157318492401/500000000000)⟩,
   ⟨areaIndex (0,4,7),true,(16279303373/62500000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(348314528719/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(3892092591/7812500000)⟩, ⟨areaIndex (0,1,9),true,(169488887719/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(25356489401/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(1049897869/7812500000)⟩, ⟨areaIndex (0,1,3),true,(3206162769/15625000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (263143/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (100615162669/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (75802726453/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (697591452971/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118028813/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (84672981/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (15467737/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (445763620863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (660693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (599248551/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (11754251/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (100613/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (859327/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (10686326527/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (26484572309/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (333107915989/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (755300275619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (606450031/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (251447455259/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (736857/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (302408547029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (616972800367/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (64656044273/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (4802437203/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (47630078447/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (736857/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (29641546539/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (157318492401/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (16279303373/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (348314528719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3892092591/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (169488887719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (25356489401/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1049897869/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3206162769/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 8 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 9 0 2 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 9 2 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 9 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 3 0 1 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 3 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 4 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 1 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((123863/250000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,7,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 0 1 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 1 3 5 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 9 0 2 3 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 1 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,5,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,4,7)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,4,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[(1,2,9),(1,2,8)]), ((-1023/1000),[(1,2,9)]), ((-1023/1000),[(2,8,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 8) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .fan (0,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 3 8 2 4 5 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 9 0 1 3 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,3,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,2,4,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 5 1 7 8 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,4,7,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def terms73 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .fan (0,2,9) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,2,9) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (3,4,7) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨1,2,3,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 4 1 3 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 3 8 0 1 2 4

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 3 8 0 2 5 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 3 8 1 2 4 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,2,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,2,4,5)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (3,4,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (1,2,8) 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,3,5) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨8,1,2,3,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 1 7 0 2 4 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 3 8 0 1 2 5

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 7 9 1 2 4 5

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (0,4,7,9)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (1,2,5,7)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (1,2,7,8)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (2,3,5,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 0 9 2 4 5 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 1 5 0 2 4 9

def clause107 : Clause := [(relation107.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   clause73_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 51, 36],⟨areaIndex (0,2,4),true,(111617/250000)⟩⟩, .regular ⟨.polynomial 1,[6, 36, 28],⟨areaIndex (2,3,8),false,(61423/125000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 35, 23],⟨areaIndex (2,4,5),true,(11877/31250)⟩⟩, .regular ⟨.polynomial 3,[4, 36, 32],⟨areaIndex (5,7,9),false,(309461/500000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 37, 42, 40, 7],⟨areaIndex (2,3,7),true,(2771/20000)⟩⟩, .regular ⟨.polynomial 5,[41, 36, 39, 38, 8],⟨areaIndex (2,7,9),true,(52119/500000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 31, 59, 51, 18],⟨areaIndex (1,3,8),true,(1593/15625)⟩⟩, .regular ⟨.polynomial 7,[65, 29, 60, 44, 5],⟨areaIndex (0,3,9),true,(111889/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 30, 61, 45, 19],⟨areaIndex (2,3,8),true,(136613/1000000)⟩⟩, .regular ⟨.polynomial 8,[47, 35, 46, 37, 14],⟨areaIndex (3,5,9),true,(113933/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 27, 60, 45, 12],⟨areaIndex (0,4,8),true,(116721/1000000)⟩⟩, .regular ⟨.polynomial 10,[57, 1, 52, 48, 12],⟨areaIndex (1,3,9),true,(4431/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(4431/40000)⟩, ⟨areaIndex (0,4,8),true,(116721/1000000)⟩, ⟨areaIndex (3,5,9),true,(113933/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(136613/1000000)⟩, ⟨areaIndex (0,3,9),true,(111889/1000000)⟩, ⟨areaIndex (1,3,8),true,(1593/15625)⟩,
   ⟨areaIndex (2,7,9),true,(52119/500000)⟩, ⟨areaIndex (2,3,7),true,(2771/20000)⟩, ⟨areaIndex (5,7,9),false,(309461/500000)⟩,
   ⟨areaIndex (2,4,5),true,(11877/31250)⟩, ⟨areaIndex (2,3,8),false,(61423/125000)⟩, ⟨areaIndex (0,2,4),true,(111617/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[2, 59, 43, 5, 49, 54, 16],⟨areaIndex (1,8,9),true,(28359/250000)⟩⟩, .regular ⟨.polynomial 12,[70, 0, 43, 72, 69, 53, 20],⟨areaIndex (0,7,8),true,(58617/500000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 54, 47, 58, 50, 55, 21],⟨areaIndex (4,5,7),true,(287509/1000000)⟩⟩, .regular ⟨.polynomial 14,[48, 2, 45, 56, 47, 55, 22],⟨areaIndex (5,7,8),true,(210593/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[77, 53, 56, 74, 75, 11, 25],⟨areaIndex (0,7,9),true,(26187/200000)⟩⟩, .regular ⟨.polynomial 16,[71, 52, 42, 16, 70, 14, 22],⟨areaIndex (0,5,8),true,(151781/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[71, 52, 40, 17, 10, 53, 23],⟨areaIndex (0,8,9),true,(114963/1000000)⟩⟩, .regular ⟨.polynomial 18,[42, 68, 59, 57, 7, 52, 20],⟨areaIndex (1,3,7),true,(31333/250000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 69, 60, 17, 64, 53, 21],⟨areaIndex (1,4,7),true,(170131/1000000)⟩⟩, .regular ⟨.polynomial 20,[64, 38, 61, 41, 62, 40, 17],⟨areaIndex (1,4,8),true,(67773/500000)⟩⟩,
   .regular ⟨.polynomial 21,[79, 8, 52],⟨areaIndex (0,2,8),true,(151617/500000)⟩⟩, .regular ⟨.polynomial 22,[12, 4, 40],⟨areaIndex (0,4,9),true,(81171/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(81171/250000)⟩, ⟨areaIndex (0,2,8),true,(151617/500000)⟩, ⟨areaIndex (1,4,8),true,(67773/500000)⟩,
   ⟨areaIndex (1,4,7),true,(170131/1000000)⟩, ⟨areaIndex (1,3,7),true,(31333/250000)⟩, ⟨areaIndex (0,8,9),true,(114963/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(151781/1000000)⟩, ⟨areaIndex (0,7,9),true,(26187/200000)⟩, ⟨areaIndex (5,7,8),true,(210593/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(287509/1000000)⟩, ⟨areaIndex (0,7,8),true,(58617/500000)⟩, ⟨areaIndex (1,8,9),true,(28359/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72, 4, 19],⟨areaIndex (1,2,3),true,(178441/500000)⟩⟩, .regular ⟨.polynomial 24,[73, 4, 61],⟨areaIndex (1,2,4),true,(356131/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 61, 53],⟨areaIndex (2,3,4),true,(322613/1000000)⟩⟩, .regular ⟨.polynomial 26,[63, 60, 12],⟨areaIndex (2,4,5),true,(473509/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[61, 58, 12],⟨areaIndex (2,5,8),true,(396593/1000000)⟩⟩, .regular ⟨.polynomial 28,[54, 53, 13],⟨areaIndex (3,5,7),true,(396593/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(526491/1000000)⟩⟩, .regular ⟨.polynomial 30,[57],⟨areaIndex (4,5,9),false,(100613/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(178441/500000)⟩⟩, .regular ⟨.polynomial 32,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,4,5),false,(677387/1000000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(526491/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(526491/1000000)⟩, ⟨areaIndex (2,4,5),false,(677387/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(178441/500000)⟩, ⟨areaIndex (4,5,9),false,(100613/250000)⟩, ⟨areaIndex (2,4,9),false,(526491/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(396593/1000000)⟩, ⟨areaIndex (2,5,8),true,(396593/1000000)⟩, ⟨areaIndex (2,4,5),true,(473509/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(322613/1000000)⟩, ⟨areaIndex (1,2,4),true,(356131/1000000)⟩, ⟨areaIndex (1,2,3),true,(178441/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[51, 66, 22, 93, 28, 73, 58],⟨areaIndex (3,7,9),true,(23909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[50, 64, 26, 90, 20, 0, 55],⟨areaIndex (7,8,9),true,(125369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[50, 63, 20, 91, 97, 26, 79],⟨areaIndex (1,8,9),true,(21489/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[51, 64, 21, 92, 94, 76, 70],⟨areaIndex (2,8,9),true,(164991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[47, 34, 80, 88, 100, 17, 21],⟨areaIndex (0,7,8),true,(146353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[48, 35, 81, 89, 34, 32, 63],⟨areaIndex (3,7,8),true,(1628/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 12, 75, 37, 107, 106, 104],⟨areaIndex (0,1,7),true,(104503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 68, 14, 34, 108, 107, 105],⟨areaIndex (0,1,8),true,(142057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 29, 77, 80, 18, 11],⟨areaIndex (1,2,7),true,(97891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 30, 78, 81, 18, 83],⟨areaIndex (2,3,7),true,(145457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 31, 79, 82, 12, 74],⟨areaIndex (3,5,7),false,(10081/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[16, 64, 7, 82, 63, 61],⟨areaIndex (0,2,8),false,(605423/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(605423/1000000)⟩, ⟨areaIndex (3,5,7),false,(10081/15625)⟩, ⟨areaIndex (2,3,7),true,(145457/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(97891/1000000)⟩, ⟨areaIndex (0,1,8),true,(142057/1000000)⟩, ⟨areaIndex (0,1,7),true,(104503/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1628/15625)⟩, ⟨areaIndex (0,7,8),true,(146353/1000000)⟩, ⟨areaIndex (2,8,9),true,(164991/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(21489/125000)⟩, ⟨areaIndex (7,8,9),true,(125369/1000000)⟩, ⟨areaIndex (3,7,9),true,(23909/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[17, 65, 8, 83, 47, 24],⟨areaIndex (0,4,8),true,(136217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[18, 66, 9, 84, 13, 86],⟨areaIndex (2,3,8),false,(10127/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, false⟩,[19, 67, 10, 85, 15, 51],⟨areaIndex (2,5,8),false,(622773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 35, 81, 84, 88, 41, 73],⟨areaIndex (3,7,9),true,(769/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 36, 10, 77, 90, 6],⟨areaIndex (2,3,8),true,(139963/1000000)⟩⟩, .regular ⟨.polynomial 34,[110, 12, 83],⟨areaIndex (0,2,8),true,(332353/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 35, 71],⟨areaIndex (0,4,9),true,(17209/50000)⟩⟩, .regular ⟨.polynomial 36,[10, 35, 9],⟨areaIndex (1,2,3),true,(9217/25000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 35, 92],⟨areaIndex (1,2,4),true,(180511/500000)⟩⟩, .regular ⟨.polynomial 38,[35, 18, 74],⟨areaIndex (1,4,9),true,(200229/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 93, 85],⟨areaIndex (2,3,4),true,(325963/1000000)⟩⟩, .regular ⟨.polynomial 39,[94, 19, 76],⟨areaIndex (2,4,9),true,(350991/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(350991/1000000)⟩, ⟨areaIndex (2,3,4),true,(325963/1000000)⟩, ⟨areaIndex (1,4,9),true,(200229/500000)⟩,
   ⟨areaIndex (1,2,4),true,(180511/500000)⟩, ⟨areaIndex (1,2,3),true,(9217/25000)⟩, ⟨areaIndex (0,4,9),true,(17209/50000)⟩,
   ⟨areaIndex (0,2,8),true,(332353/1000000)⟩, ⟨areaIndex (2,3,8),true,(139963/1000000)⟩, ⟨areaIndex (3,7,9),true,(769/8000)⟩,
   ⟨areaIndex (2,5,8),false,(622773/1000000)⟩, ⟨areaIndex (2,3,8),false,(10127/31250)⟩, ⟨areaIndex (0,4,8),true,(136217/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[85, 18, 44],⟨areaIndex (3,5,7),true,(81557/200000)⟩⟩, .regular ⟨.polynomial 41,[80, 78, 23],⟨areaIndex (4,7,9),true,(311369/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 95, 29, 98, 27],⟨areaIndex (1,2,7),true,(49281/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 96, 101, 99, 28],⟨areaIndex (2,3,7),true,(36479/250000)⟩⟩,
   .regular ⟨.polynomial 5,[100, 95, 4, 97, 29],⟨areaIndex (2,7,9),true,(117231/1000000)⟩⟩, .regular ⟨.polynomial 43,[123, 90, 118, 103, 15],⟨areaIndex (0,3,5),true,(354433/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[124, 88, 119, 103, 16],⟨areaIndex (0,3,9),true,(169659/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 89, 60, 104, 17],⟨areaIndex (1,3,9),true,(67531/500000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 85, 13, 103, 37],⟨areaIndex (0,4,8),true,(139661/1000000)⟩⟩, .regular ⟨.polynomial 45,[41, 95, 9, 97, 33],⟨areaIndex (4,5,9),true,(3641/25000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 87, 105, 0, 39],⟨areaIndex (4,5,8),true,(109367/1000000)⟩⟩, .regular ⟨.polynomial 47,[38, 10, 116, 104, 37],⟨areaIndex (1,5,7),true,(236007/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(236007/1000000)⟩, ⟨areaIndex (4,5,8),true,(109367/1000000)⟩, ⟨areaIndex (4,5,9),true,(3641/25000)⟩,
   ⟨areaIndex (0,4,8),true,(139661/1000000)⟩, ⟨areaIndex (1,3,9),true,(67531/500000)⟩, ⟨areaIndex (0,3,9),true,(169659/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(354433/1000000)⟩, ⟨areaIndex (2,7,9),true,(117231/1000000)⟩, ⟨areaIndex (2,3,7),true,(36479/250000)⟩,
   ⟨areaIndex (1,2,7),true,(49281/500000)⟩, ⟨areaIndex (4,7,9),true,(311369/1000000)⟩, ⟨areaIndex (3,5,7),true,(81557/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[44, 112, 105, 14, 108, 113, 79],⟨areaIndex (4,5,7),true,(62211/200000)⟩⟩, .regular ⟨.polynomial 14,[106, 34, 103, 114, 44, 113, 80],⟨areaIndex (5,7,8),true,(247327/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 14, 114, 73, 133, 110, 82],⟨areaIndex (0,7,9),true,(142219/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 110, 100, 74, 128, 47, 39],⟨areaIndex (0,5,8),true,(225113/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[129, 16, 98, 75, 9, 111, 40],⟨areaIndex (0,8,9),true,(10677/62500)⟩⟩, .regular ⟨.polynomial 18,[25, 44, 117, 115, 9, 110, 78],⟨areaIndex (1,3,7),true,(448/3125)⟩⟩,
   .regular ⟨.polynomial 19,[16, 45, 118, 50, 20, 111, 79],⟨areaIndex (1,4,7),true,(23903/100000)⟩⟩, .regular ⟨.polynomial 49,[124, 98, 7, 106, 1, 8, 32],⟨areaIndex (1,4,8),true,(82267/500000)⟩⟩,
   .regular ⟨.polynomial 50,[138, 97, 133, 20, 26, 106, 90],⟨areaIndex (2,3,8),true,(146067/1000000)⟩⟩, .regular ⟨.polynomial 51,[119, 121, 126, 16, 48, 29, 90],⟨areaIndex (5,7,9),true,(157877/500000)⟩⟩,
   .regular ⟨.polynomial 52,[139, 7, 17],⟨areaIndex (0,2,9),true,(7049/20000)⟩⟩, .regular ⟨.polynomial 53,[136, 7, 108],⟨areaIndex (0,3,5),true,(411113/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(411113/1000000)⟩, ⟨areaIndex (0,2,9),true,(7049/20000)⟩, ⟨areaIndex (5,7,9),true,(157877/500000)⟩,
   ⟨areaIndex (2,3,8),true,(146067/1000000)⟩, ⟨areaIndex (1,4,8),true,(82267/500000)⟩, ⟨areaIndex (1,4,7),true,(23903/100000)⟩,
   ⟨areaIndex (1,3,7),true,(448/3125)⟩, ⟨areaIndex (0,8,9),true,(10677/62500)⟩, ⟨areaIndex (0,5,8),true,(225113/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(142219/1000000)⟩, ⟨areaIndex (5,7,8),true,(247327/1000000)⟩, ⟨areaIndex (4,5,7),true,(62211/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[15, 7, 101],⟨areaIndex (0,4,9),true,(403493/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 7, 21],⟨areaIndex (1,2,3),true,(193919/500000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 7, 122],⟨areaIndex (1,2,4),true,(6728/15625)⟩⟩, .regular ⟨.polynomial 25,[6, 122, 114],⟨areaIndex (2,3,4),true,(332067/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[124, 121, 15],⟨areaIndex (2,4,5),true,(99411/200000)⟩⟩, .regular ⟨.polynomial 27,[122, 119, 15],⟨areaIndex (2,5,8),true,(433327/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[123, 25, 8],⟨areaIndex (2,5,9),true,(105197/200000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(100589/200000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (2,4,5),false,(649009/1000000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(193919/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(100589/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[47, 125, 54, 152, 28, 132, 117],⟨areaIndex (3,7,9),true,(4191/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4191/40000)⟩, ⟨areaIndex (2,3,4),false,(100589/200000)⟩, ⟨areaIndex (1,2,5),true,(193919/500000)⟩,
   ⟨areaIndex (2,4,5),false,(649009/1000000)⟩, ⟨areaIndex (2,4,9),false,(100589/200000)⟩, ⟨areaIndex (2,5,9),true,(105197/200000)⟩,
   ⟨areaIndex (2,5,8),true,(433327/1000000)⟩, ⟨areaIndex (2,4,5),true,(99411/200000)⟩, ⟨areaIndex (2,3,4),true,(332067/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6728/15625)⟩, ⟨areaIndex (1,2,3),true,(193919/500000)⟩, ⟨areaIndex (0,4,9),true,(403493/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[109, 123, 27, 149, 21, 0, 34],⟨areaIndex (7,8,9),true,(137959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[109, 122, 21, 150, 156, 29, 138],⟨areaIndex (1,8,9),true,(95471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[110, 123, 22, 151, 15, 135, 7],⟨areaIndex (2,8,9),true,(83969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[106, 34, 139, 36, 163, 157, 32],⟨areaIndex (0,3,7),true,(49509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[107, 35, 140, 37, 56, 46, 23],⟨areaIndex (0,7,8),true,(4703/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[108, 36, 141, 38, 94, 20, 123],⟨areaIndex (3,7,8),true,(4257/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[68, 127, 12, 21, 167, 166, 164],⟨areaIndex (0,1,8),true,(146601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 30, 136, 139, 119, 155],⟨areaIndex (0,4,7),false,(65689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 31, 137, 140, 17, 10],⟨areaIndex (1,2,7),true,(117277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 32, 138, 141, 17, 143],⟨areaIndex (2,3,7),true,(153171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 33, 139, 142, 46, 15],⟨areaIndex (2,7,9),true,(62833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 34, 140, 143, 12, 107],⟨areaIndex (3,4,7),false,(396513/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(396513/1000000)⟩, ⟨areaIndex (2,7,9),true,(62833/500000)⟩, ⟨areaIndex (2,3,7),true,(153171/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117277/1000000)⟩, ⟨areaIndex (0,4,7),false,(65689/125000)⟩, ⟨areaIndex (0,1,8),true,(146601/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4257/40000)⟩, ⟨areaIndex (0,7,8),true,(4703/25000)⟩, ⟨areaIndex (0,3,7),true,(49509/200000)⟩,
   ⟨areaIndex (2,8,9),true,(83969/500000)⟩, ⟨areaIndex (1,8,9),true,(95471/500000)⟩, ⟨areaIndex (7,8,9),true,(137959/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 35, 141, 144, 74, 136],⟨areaIndex (3,5,7),false,(79217/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 36, 142, 145, 16],⟨areaIndex (4,5,7),false,(463009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[18, 127, 11, 145, 126, 124],⟨areaIndex (0,2,8),false,(299203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[19, 128, 12, 146, 110, 26],⟨areaIndex (0,4,8),true,(157167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[20, 129, 13, 147, 120, 119],⟨areaIndex (1,2,8),false,(498781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[21, 130, 14, 148, 18, 150],⟨areaIndex (2,3,8),false,(299749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 40, 12, 139, 152, 8],⟨areaIndex (2,3,8),true,(7311/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 41, 13, 140, 152, 24, 8],⟨areaIndex (2,8,9),true,(85253/500000)⟩⟩,
   .regular ⟨.polynomial 34,[173, 15, 146],⟨areaIndex (0,2,8),true,(9353/25000)⟩⟩, .regular ⟨.polynomial 35,[5, 40, 134],⟨areaIndex (0,4,9),true,(420999/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 40, 12],⟨areaIndex (1,2,3),true,(25863/62500)⟩⟩, .regular ⟨.polynomial 37,[14, 40, 155],⟨areaIndex (1,2,4),true,(449307/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(449307/1000000)⟩, ⟨areaIndex (1,2,3),true,(25863/62500)⟩, ⟨areaIndex (0,4,9),true,(420999/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(9353/25000)⟩, ⟨areaIndex (2,8,9),true,(85253/500000)⟩, ⟨areaIndex (2,3,8),true,(7311/50000)⟩,
   ⟨areaIndex (2,3,8),false,(299749/1000000)⟩, ⟨areaIndex (1,2,8),false,(498781/1000000)⟩, ⟨areaIndex (0,4,8),true,(157167/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(299203/500000)⟩, ⟨areaIndex (4,5,7),false,(463009/1000000)⟩, ⟨areaIndex (3,5,7),false,(79217/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[40, 22, 137],⟨areaIndex (1,4,9),true,(112119/250000)⟩⟩, .regular ⟨.polynomial 1,[6, 156, 148],⟨areaIndex (2,3,4),true,(16611/50000)⟩⟩,
   .regular ⟨.polynomial 39,[157, 6, 139],⟨areaIndex (2,4,9),true,(178253/500000)⟩⟩, .regular ⟨.polynomial 40,[148, 21, 49],⟨areaIndex (3,5,7),true,(13961/31250)⟩⟩,
   .regular ⟨.polynomial 41,[143, 141, 27],⟨areaIndex (4,7,9),true,(323959/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 158, 31, 161, 32],⟨areaIndex (1,2,7),true,(119959/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 159, 164, 162, 33],⟨areaIndex (2,3,7),true,(153193/1000000)⟩⟩, .regular ⟨.polynomial 7,[185, 149, 180, 164, 13],⟨areaIndex (0,3,9),true,(183421/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 150, 121, 165, 14],⟨areaIndex (1,3,9),true,(160019/1000000)⟩⟩, .regular ⟨.polynomial 9,[128, 146, 11, 164, 37],⟨areaIndex (0,4,8),true,(40101/250000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 156, 7, 158, 35],⟨areaIndex (4,5,9),true,(19729/125000)⟩⟩, .regular ⟨.polynomial 46,[42, 148, 166, 0, 39],⟨areaIndex (4,5,8),true,(24219/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24219/200000)⟩, ⟨areaIndex (4,5,9),true,(19729/125000)⟩, ⟨areaIndex (0,4,8),true,(40101/250000)⟩,
   ⟨areaIndex (1,3,9),true,(160019/1000000)⟩, ⟨areaIndex (0,3,9),true,(183421/1000000)⟩, ⟨areaIndex (2,3,7),true,(153193/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119959/1000000)⟩, ⟨areaIndex (4,7,9),true,(323959/1000000)⟩, ⟨areaIndex (3,5,7),true,(13961/31250)⟩,
   ⟨areaIndex (2,4,9),true,(178253/500000)⟩, ⟨areaIndex (2,3,4),true,(16611/50000)⟩, ⟨areaIndex (1,4,9),true,(112119/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 55,[194, 170, 48, 38, 138],⟨areaIndex (0,2,5),true,(23029/100000)⟩⟩, .regular ⟨.polynomial 47,[39, 9, 178, 166, 99],⟨areaIndex (1,5,7),true,(266587/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[170, 52, 167, 9, 24],⟨areaIndex (2,7,9),true,(32123/250000)⟩⟩, .regular ⟨.polynomial 57,[18, 160, 188, 45, 21],⟨areaIndex (0,5,8),true,(125259/500000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 176, 169, 15, 172, 177, 143],⟨areaIndex (4,5,7),true,(162993/500000)⟩⟩, .regular ⟨.polynomial 14,[170, 39, 167, 178, 47, 177, 144],⟨areaIndex (5,7,8),true,(258961/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[95, 15, 178, 137, 197, 174, 146],⟨areaIndex (0,7,9),true,(35773/250000)⟩⟩, .regular ⟨.polynomial 17,[192, 16, 161, 138, 11, 174, 44],⟨areaIndex (0,8,9),true,(36479/200000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 46, 180, 178, 11, 173, 141],⟨areaIndex (1,3,7),true,(38527/250000)⟩⟩, .regular ⟨.polynomial 19,[16, 47, 181, 52, 20, 174, 142],⟨areaIndex (1,4,7),true,(13267/50000)⟩⟩,
   .regular ⟨.polynomial 49,[187, 161, 8, 169, 1, 10, 33],⟨areaIndex (1,4,8),true,(176701/1000000)⟩⟩, .regular ⟨.polynomial 50,[201, 160, 196, 20, 26, 169, 153],⟨areaIndex (2,3,8),true,(18989/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(18989/125000)⟩, ⟨areaIndex (1,4,8),true,(176701/1000000)⟩, ⟨areaIndex (1,4,7),true,(13267/50000)⟩,
   ⟨areaIndex (1,3,7),true,(38527/250000)⟩, ⟨areaIndex (0,8,9),true,(36479/200000)⟩, ⟨areaIndex (0,7,9),true,(35773/250000)⟩,
   ⟨areaIndex (5,7,8),true,(258961/1000000)⟩, ⟨areaIndex (4,5,7),true,(162993/500000)⟩, ⟨areaIndex (0,5,8),true,(125259/500000)⟩,
   ⟨areaIndex (2,7,9),true,(32123/250000)⟩, ⟨areaIndex (1,5,7),true,(266587/1000000)⟩, ⟨areaIndex (0,2,5),true,(23029/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[182, 184, 189, 9, 50, 48, 153],⟨areaIndex (5,7,9),true,(68033/200000)⟩⟩, .regular ⟨.polynomial 58,[45, 41, 37],⟨areaIndex (0,3,4),false,(8431/12500)⟩⟩,
   .regular ⟨.polynomial 53,[199, 10, 171],⟨areaIndex (0,3,5),true,(218259/500000)⟩⟩, .regular ⟨.polynomial 22,[17, 7, 164],⟨areaIndex (0,4,9),true,(435799/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 7, 21],⟨areaIndex (1,2,3),true,(21363/50000)⟩⟩, .regular ⟨.polynomial 24,[23, 7, 185],⟨areaIndex (1,2,4),true,(478299/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 190, 15],⟨areaIndex (1,2,9),true,(341451/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 53, 168],⟨areaIndex (1,4,9),true,(460643/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 187, 179],⟨areaIndex (2,3,4),true,(42239/125000)⟩⟩, .regular ⟨.polynomial 26,[189, 186, 16],⟨areaIndex (2,4,5),true,(255993/500000)⟩⟩,
   .regular ⟨.polynomial 27,[187, 184, 16],⟨areaIndex (2,5,8),true,(444961/1000000)⟩⟩, .regular ⟨.polynomial 54,[188, 20, 10],⟨areaIndex (2,5,9),true,(561657/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(561657/1000000)⟩, ⟨areaIndex (2,5,8),true,(444961/1000000)⟩, ⟨areaIndex (2,4,5),true,(255993/500000)⟩,
   ⟨areaIndex (2,3,4),true,(42239/125000)⟩, ⟨areaIndex (1,4,9),true,(460643/1000000)⟩, ⟨areaIndex (1,2,9),true,(341451/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(478299/1000000)⟩, ⟨areaIndex (1,2,3),true,(21363/50000)⟩, ⟨areaIndex (0,4,9),true,(435799/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(218259/500000)⟩, ⟨areaIndex (0,3,4),false,(8431/12500)⟩, ⟨areaIndex (5,7,9),true,(68033/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(244007/500000)⟩⟩, .regular ⟨.polynomial 29,[34],⟨areaIndex (2,4,5),false,(321747/500000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,9), areaIndex (1,2,8), areaIndex (2,8,9), (1023/1000)⟩ [7, 45] ⟨areaIndex (2,8,9),true,(17497/100000)⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(21363/50000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(244007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[50, 191, 60, 218, 33, 198, 183],⟨areaIndex (3,7,9),true,(26763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 189, 32, 215, 23, 0, 37],⟨areaIndex (7,8,9),true,(141929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[175, 188, 27, 216, 222, 34, 204],⟨areaIndex (1,8,9),true,(210497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[171, 29, 204, 38, 228, 222, 36],⟨areaIndex (0,3,7),true,(255367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[172, 30, 205, 39, 228, 164, 17],⟨areaIndex (0,4,7),true,(280609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[173, 31, 206, 40, 63, 49, 26],⟨areaIndex (0,7,8),true,(2037/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[174, 32, 207, 41, 160, 23, 189],⟨areaIndex (3,7,8),true,(107871/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(107871/1000000)⟩, ⟨areaIndex (0,7,8),true,(2037/10000)⟩, ⟨areaIndex (0,4,7),true,(280609/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(255367/1000000)⟩, ⟨areaIndex (1,8,9),true,(210497/1000000)⟩, ⟨areaIndex (7,8,9),true,(141929/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26763/250000)⟩, ⟨areaIndex (2,3,4),false,(244007/500000)⟩, ⟨areaIndex (1,2,5),true,(21363/50000)⟩,
   ⟨areaIndex (2,8,9),true,(17497/100000)⟩, ⟨areaIndex (2,4,5),false,(321747/500000)⟩, ⟨areaIndex (2,4,9),false,(244007/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[134, 193, 13, 24, 233, 232, 230],⟨areaIndex (0,1,8),true,(3701/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 32, 202, 205, 168, 36],⟨areaIndex (0,2,7),true,(97807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[12, 33, 203, 206, 186, 222],⟨areaIndex (0,4,7),false,(523543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[13, 34, 204, 207, 21, 11],⟨areaIndex (1,2,7),true,(65437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 35, 205, 208, 19, 210],⟨areaIndex (2,3,7),true,(155329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[15, 36, 206, 209, 50, 17],⟨areaIndex (2,7,9),true,(16587/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 37, 207, 210, 13, 174],⟨areaIndex (3,4,7),false,(192493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 38, 208, 211, 141, 203],⟨areaIndex (3,5,7),false,(315697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[18, 39, 209, 212, 18],⟨areaIndex (4,5,7),false,(228747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[20, 194, 18, 212, 193, 191],⟨areaIndex (0,2,8),false,(296803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[21, 195, 19, 213, 186, 185],⟨areaIndex (1,2,8),false,(123457/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[22, 196, 20, 214, 29, 27],⟨areaIndex (1,4,8),true,(44733/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(44733/250000)⟩, ⟨areaIndex (1,2,8),false,(123457/250000)⟩, ⟨areaIndex (0,2,8),false,(296803/500000)⟩,
   ⟨areaIndex (4,5,7),false,(228747/500000)⟩, ⟨areaIndex (3,5,7),false,(315697/500000)⟩, ⟨areaIndex (3,4,7),false,(192493/500000)⟩,
   ⟨areaIndex (2,7,9),true,(16587/125000)⟩, ⟨areaIndex (2,3,7),true,(155329/1000000)⟩, ⟨areaIndex (1,2,7),true,(65437/500000)⟩,
   ⟨areaIndex (0,4,7),false,(523543/1000000)⟩, ⟨areaIndex (0,2,7),true,(97807/1000000)⟩, ⟨areaIndex (0,1,8),true,(3701/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[23, 197, 21, 215, 19, 217],⟨areaIndex (2,3,8),false,(71073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[24, 198, 22, 216, 24],⟨areaIndex (2,8,9),false,(151007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 44, 14, 207, 219, 26, 8],⟨areaIndex (2,8,9),true,(35783/200000)⟩⟩, .regular ⟨.polynomial 62,[13, 18, 10],⟨areaIndex (0,2,3),true,(508503/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 18, 220],⟨areaIndex (0,2,4),true,(58927/125000)⟩⟩, .regular ⟨.polynomial 34,[15, 18, 215],⟨areaIndex (0,2,8),true,(394507/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 45, 13],⟨areaIndex (1,2,3),true,(440311/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 45, 223],⟨areaIndex (1,2,4),true,(244607/500000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 24, 205],⟨areaIndex (1,4,9),true,(482429/1000000)⟩⟩, .regular ⟨.polynomial 39,[224, 6, 206],⟨areaIndex (2,4,9),true,(72983/200000)⟩⟩,
   .regular ⟨.polynomial 41,[209, 207, 27],⟨areaIndex (4,7,9),true,(327929/1000000)⟩⟩, .regular ⟨.polynomial 63,[6, 224, 58, 227, 33],⟨areaIndex (0,2,7),true,(101413/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(101413/1000000)⟩, ⟨areaIndex (4,7,9),true,(327929/1000000)⟩, ⟨areaIndex (2,4,9),true,(72983/200000)⟩,
   ⟨areaIndex (1,4,9),true,(482429/1000000)⟩, ⟨areaIndex (1,2,4),true,(244607/500000)⟩, ⟨areaIndex (1,2,3),true,(440311/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(394507/1000000)⟩, ⟨areaIndex (0,2,4),true,(58927/125000)⟩, ⟨areaIndex (0,2,3),true,(508503/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(35783/200000)⟩, ⟨areaIndex (2,8,9),false,(151007/500000)⟩, ⟨areaIndex (2,3,8),false,(71073/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[4, 225, 32, 228, 34],⟨areaIndex (1,2,7),true,(33113/250000)⟩⟩, .regular ⟨.polynomial 7,[9, 215, 246, 230, 12],⟨areaIndex (0,3,9),true,(6149/31250)⟩⟩,
   .regular ⟨.polynomial 44,[7, 216, 187, 231, 13],⟨areaIndex (1,3,9),true,(177389/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 212, 6, 230, 38],⟨areaIndex (1,4,8),true,(46291/250000)⟩⟩,
   .regular ⟨.polynomial 55,[258, 234, 49, 36, 202],⟨areaIndex (0,2,5),true,(257627/1000000)⟩⟩, .regular ⟨.polynomial 56,[233, 52, 230, 6, 20],⟨areaIndex (2,7,9),true,(135811/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 223, 251, 43, 17],⟨areaIndex (0,5,8),true,(274613/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 221, 252, 16, 18],⟨areaIndex (0,8,9),true,(93791/500000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 217, 0, 235, 18],⟨areaIndex (0,4,8),true,(44811/250000)⟩⟩, .regular ⟨.polynomial 13,[47, 241, 234, 12, 237, 242, 208],⟨areaIndex (4,5,7),true,(67237/200000)⟩⟩,
   .regular ⟨.polynomial 14,[235, 38, 232, 243, 47, 242, 209],⟨areaIndex (5,7,8),true,(66367/250000)⟩⟩, .regular ⟨.polynomial 48,[160, 13, 243, 18, 262, 239, 211],⟨areaIndex (0,7,9),true,(147933/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(147933/1000000)⟩, ⟨areaIndex (5,7,8),true,(66367/250000)⟩, ⟨areaIndex (4,5,7),true,(67237/200000)⟩,
   ⟨areaIndex (0,4,8),true,(44811/250000)⟩, ⟨areaIndex (0,8,9),true,(93791/500000)⟩, ⟨areaIndex (0,5,8),true,(274613/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(135811/1000000)⟩, ⟨areaIndex (0,2,5),true,(257627/1000000)⟩, ⟨areaIndex (1,4,8),true,(46291/250000)⟩,
   ⟨areaIndex (1,3,9),true,(177389/1000000)⟩, ⟨areaIndex (0,3,9),true,(6149/31250)⟩, ⟨areaIndex (1,2,7),true,(33113/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[257, 14, 226, 19, 10, 239, 43],⟨areaIndex (0,8,9),true,(63/320)⟩⟩, .regular ⟨.polynomial 18,[43, 45, 245, 243, 10, 238, 206],⟨areaIndex (1,3,7),true,(32491/200000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 46, 246, 52, 17, 239, 207],⟨areaIndex (1,4,7),true,(288961/1000000)⟩⟩, .regular ⟨.polynomial 67,[53, 39, 240, 234, 243, 232, 30],⟨areaIndex (2,3,8),true,(158529/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[272, 225, 261, 19, 39, 234, 218],⟨areaIndex (1,3,8),true,(103309/1000000)⟩⟩, .regular ⟨.polynomial 51,[247, 249, 254, 11, 49, 47, 218],⟨areaIndex (5,7,9),true,(357681/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 45, 37],⟨areaIndex (0,2,3),true,(512109/1000000)⟩⟩, .regular ⟨.polynomial 70,[19, 45, 247],⟨areaIndex (0,2,4),true,(237511/500000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 45, 242],⟨areaIndex (0,2,8),true,(398113/1000000)⟩⟩, .regular ⟨.polynomial 58,[48, 42, 38],⟨areaIndex (0,3,4),false,(326581/500000)⟩⟩,
   .regular ⟨.polynomial 53,[267, 15, 239],⟨areaIndex (0,3,5),true,(460613/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 10, 232],⟨areaIndex (0,4,9),true,(469119/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(469119/1000000)⟩, ⟨areaIndex (0,3,5),true,(460613/1000000)⟩, ⟨areaIndex (0,3,4),false,(326581/500000)⟩,
   ⟨areaIndex (0,2,8),true,(398113/1000000)⟩, ⟨areaIndex (0,2,4),true,(237511/500000)⟩, ⟨areaIndex (0,2,3),true,(512109/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(357681/1000000)⟩, ⟨areaIndex (1,3,8),true,(103309/1000000)⟩, ⟨areaIndex (2,3,8),true,(158529/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(288961/1000000)⟩, ⟨areaIndex (1,3,7),true,(32491/200000)⟩, ⟨areaIndex (0,8,9),true,(63/320)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[23, 10, 43],⟨areaIndex (1,2,3),true,(112559/250000)⟩⟩, .regular ⟨.polynomial 24,[24, 10, 253],⟨areaIndex (1,2,4),true,(514413/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[25, 258, 20],⟨areaIndex (1,2,9),true,(361263/1000000)⟩⟩, .regular ⟨.polynomial 60,[23, 55, 236],⟨areaIndex (1,4,9),true,(488661/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 255, 247],⟨areaIndex (2,3,4),true,(344529/1000000)⟩⟩, .regular ⟨.polynomial 26,[257, 254, 19],⟨areaIndex (2,4,5),true,(104437/200000)⟩⟩,
   .regular ⟨.polynomial 27,[255, 252, 19],⟨areaIndex (2,5,8),true,(112867/250000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,9),false,(95563/200000)⟩⟩,
   .regular ⟨.polynomial 29,[34],⟨areaIndex (2,4,5),false,(127017/200000)⟩⟩, .support 61 ⟨areaIndex (1,2,9), areaIndex (1,2,8), areaIndex (2,8,9), (1023/1000)⟩ [6, 46] ⟨areaIndex (2,8,9),true,(23359/125000)⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (1,2,5),true,(112559/250000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(95563/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(95563/200000)⟩, ⟨areaIndex (1,2,5),true,(112559/250000)⟩, ⟨areaIndex (2,8,9),true,(23359/125000)⟩,
   ⟨areaIndex (2,4,5),false,(127017/200000)⟩, ⟨areaIndex (2,4,9),false,(95563/200000)⟩, ⟨areaIndex (2,5,8),true,(112867/250000)⟩,
   ⟨areaIndex (2,4,5),true,(104437/200000)⟩, ⟨areaIndex (2,3,4),true,(344529/1000000)⟩, ⟨areaIndex (1,4,9),true,(488661/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(361263/1000000)⟩, ⟨areaIndex (1,2,4),true,(514413/1000000)⟩, ⟨areaIndex (1,2,3),true,(112559/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[50, 258, 61, 36, 34, 265, 250],⟨areaIndex (3,7,9),true,(109257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 256, 28, 282, 25, 0, 38],⟨areaIndex (7,8,9),true,(145899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[242, 255, 31, 283, 289, 35, 271],⟨areaIndex (1,8,9),true,(110221/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[238, 33, 271, 38, 295, 20, 37],⟨areaIndex (0,3,7),true,(2121/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[239, 34, 272, 39, 295, 20, 16],⟨areaIndex (0,4,7),true,(152457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[240, 35, 273, 40, 64, 20, 28],⟨areaIndex (0,7,8),true,(214723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[241, 36, 274, 41, 25, 26, 256],⟨areaIndex (3,7,8),true,(27453/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[201, 260, 12, 27, 300, 299, 297],⟨areaIndex (0,1,8),true,(29769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 34, 269, 272, 24, 39],⟨areaIndex (0,2,7),true,(53643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[12, 35, 270, 273, 253, 289],⟨areaIndex (0,4,7),false,(260237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[13, 36, 271, 274, 20, 11],⟨areaIndex (1,2,7),true,(7063/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 37, 272, 275, 18, 277],⟨areaIndex (2,3,7),true,(31671/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(31671/200000)⟩, ⟨areaIndex (1,2,7),true,(7063/50000)⟩, ⟨areaIndex (0,4,7),false,(260237/500000)⟩,
   ⟨areaIndex (0,2,7),true,(53643/500000)⟩, ⟨areaIndex (0,1,8),true,(29769/200000)⟩, ⟨areaIndex (3,7,8),true,(27453/250000)⟩,
   ⟨areaIndex (0,7,8),true,(214723/1000000)⟩, ⟨areaIndex (0,4,7),true,(152457/500000)⟩, ⟨areaIndex (0,3,7),true,(2121/8000)⟩,
   ⟨areaIndex (1,8,9),true,(110221/500000)⟩, ⟨areaIndex (7,8,9),true,(145899/1000000)⟩, ⟨areaIndex (3,7,9),true,(109257/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 38, 273, 276, 12, 240],⟨areaIndex (3,4,7),false,(37641/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 39, 274, 277, 16],⟨areaIndex (4,5,7),false,(89817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[17, 40, 275, 278, 18, 210],⟨areaIndex (4,7,9),false,(39681/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[19, 260, 17, 278, 259, 257],⟨areaIndex (0,2,8),false,(118031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[20, 261, 18, 279, 252, 251],⟨areaIndex (1,2,8),false,(245133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[21, 262, 19, 280, 27, 25],⟨areaIndex (1,4,8),true,(97617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[22, 263, 20, 281, 18, 283],⟨areaIndex (2,3,8),false,(136857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[23, 264, 21, 282, 23],⟨areaIndex (2,8,9),false,(58363/200000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 16, 8],⟨areaIndex (0,2,3),true,(265383/500000)⟩⟩, .regular ⟨.polynomial 0,[12, 16, 285],⟨areaIndex (0,2,4),true,(1263/2500)⟩⟩,
   .regular ⟨.polynomial 34,[13, 16, 280],⟨areaIndex (0,2,8),true,(415009/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 45, 11],⟨areaIndex (1,2,3),true,(46207/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(46207/100000)⟩, ⟨areaIndex (0,2,8),true,(415009/1000000)⟩, ⟨areaIndex (0,2,4),true,(1263/2500)⟩,
   ⟨areaIndex (0,2,3),true,(265383/500000)⟩, ⟨areaIndex (2,8,9),false,(58363/200000)⟩, ⟨areaIndex (2,3,8),false,(136857/500000)⟩,
   ⟨areaIndex (1,4,8),true,(97617/500000)⟩, ⟨areaIndex (1,2,8),false,(245133/500000)⟩, ⟨areaIndex (0,2,8),false,(118031/200000)⟩,
   ⟨areaIndex (4,7,9),false,(39681/100000)⟩, ⟨areaIndex (4,5,7),false,(89817/200000)⟩, ⟨areaIndex (3,4,7),false,(37641/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[13, 45, 288],⟨areaIndex (1,2,4),true,(523221/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 22, 270],⟨areaIndex (1,4,9),true,(127169/250000)⟩⟩,
   .regular ⟨.polynomial 39,[289, 28, 271],⟨areaIndex (2,4,9),true,(46609/125000)⟩⟩, .regular ⟨.polynomial 41,[274, 272, 25],⟨areaIndex (4,7,9),true,(331899/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 289, 59, 292, 31],⟨areaIndex (0,2,7),true,(55853/500000)⟩⟩, .regular ⟨.polynomial 42,[4, 290, 30, 293, 32],⟨areaIndex (1,2,7),true,(2851/20000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 280, 311, 295, 11],⟨areaIndex (0,3,9),true,(211937/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 281, 50, 296, 12],⟨areaIndex (1,3,9),true,(192099/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 277, 6, 295, 36],⟨areaIndex (1,4,8),true,(50211/250000)⟩⟩, .regular ⟨.polynomial 55,[323, 299, 46, 34, 267],⟨areaIndex (0,2,5),true,(278717/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[298, 52, 295, 6, 20],⟨areaIndex (2,7,9),true,(142803/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 288, 316, 40, 16],⟨areaIndex (0,5,8),true,(294403/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(294403/1000000)⟩, ⟨areaIndex (2,7,9),true,(142803/1000000)⟩, ⟨areaIndex (0,2,5),true,(278717/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(50211/250000)⟩, ⟨areaIndex (1,3,9),true,(192099/1000000)⟩, ⟨areaIndex (0,3,9),true,(211937/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2851/20000)⟩, ⟨areaIndex (0,2,7),true,(55853/500000)⟩, ⟨areaIndex (4,7,9),true,(331899/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(46609/125000)⟩, ⟨areaIndex (1,4,9),true,(127169/250000)⟩, ⟨areaIndex (1,2,4),true,(523221/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[13, 286, 317, 38, 17],⟨areaIndex (0,8,9),true,(204501/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 282, 0, 300, 17],⟨areaIndex (0,4,8),true,(98717/500000)⟩⟩,
   .regular ⟨.polynomial 13,[44, 306, 299, 12, 302, 307, 273],⟨areaIndex (4,5,7),true,(85947/250000)⟩⟩, .regular ⟨.polynomial 14,[300, 36, 297, 308, 44, 307, 274],⟨areaIndex (5,7,8),true,(2689/10000)⟩⟩,
   .regular ⟨.polynomial 48,[225, 13, 308, 18, 327, 304, 276],⟨areaIndex (0,7,9),true,(153947/1000000)⟩⟩, .regular ⟨.polynomial 17,[322, 14, 291, 19, 10, 304, 41],⟨areaIndex (0,8,9),true,(106077/500000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 43, 310, 308, 10, 303, 271],⟨areaIndex (1,3,7),true,(42111/250000)⟩⟩, .regular ⟨.polynomial 19,[15, 44, 311, 49, 17, 304, 272],⟨areaIndex (1,4,7),true,(304753/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[42, 45, 41, 305, 312, 49, 273],⟨areaIndex (1,7,8),true,(159241/1000000)⟩⟩, .regular ⟨.polynomial 67,[51, 38, 306, 300, 309, 298, 31],⟨areaIndex (2,3,8),true,(33241/200000)⟩⟩,
   .regular ⟨.polynomial 68,[338, 291, 327, 20, 38, 300, 284],⟨areaIndex (1,3,8),true,(106653/1000000)⟩⟩, .regular ⟨.polynomial 51,[313, 315, 320, 12, 48, 46, 284],⟨areaIndex (5,7,9),true,(9301/25000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(9301/25000)⟩, ⟨areaIndex (1,3,8),true,(106653/1000000)⟩, ⟨areaIndex (2,3,8),true,(33241/200000)⟩,
   ⟨areaIndex (1,7,8),true,(159241/1000000)⟩, ⟨areaIndex (1,4,7),true,(304753/1000000)⟩, ⟨areaIndex (1,3,7),true,(42111/250000)⟩,
   ⟨areaIndex (0,8,9),true,(106077/500000)⟩, ⟨areaIndex (0,7,9),true,(153947/1000000)⟩, ⟨areaIndex (5,7,8),true,(2689/10000)⟩,
   ⟨areaIndex (4,5,7),true,(85947/250000)⟩, ⟨areaIndex (0,4,8),true,(98717/500000)⟩, ⟨areaIndex (0,8,9),true,(204501/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 69,[19, 44, 36],⟨areaIndex (0,2,3),true,(267593/500000)⟩⟩, .regular ⟨.polynomial 70,[20, 44, 313],⟨areaIndex (0,2,4),true,(25481/50000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 44, 308],⟨areaIndex (0,2,8),true,(419429/1000000)⟩⟩, .regular ⟨.polynomial 58,[47, 41, 38],⟨areaIndex (0,3,4),false,(631759/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[333, 16, 305],⟨areaIndex (0,3,5),true,(480403/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 11, 298],⟨areaIndex (0,4,9),true,(125647/250000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 11, 42],⟨areaIndex (1,2,3),true,(469349/1000000)⟩⟩, .regular ⟨.polynomial 24,[25, 11, 319],⟨areaIndex (1,2,4),true,(540303/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[292, 26, 320],⟨areaIndex (1,4,7),false,(425143/1000000)⟩⟩, .regular ⟨.polynomial 59,[27, 325, 22],⟨areaIndex (1,2,9),true,(378353/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[1, 326, 43],⟨areaIndex (1,4,9),false,(728953/1000000)⟩⟩, .regular ⟨.polynomial 60,[26, 56, 304],⟨areaIndex (1,4,9),true,(257143/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(257143/500000)⟩, ⟨areaIndex (1,4,9),false,(728953/1000000)⟩, ⟨areaIndex (1,2,9),true,(378353/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(425143/1000000)⟩, ⟨areaIndex (1,2,4),true,(540303/1000000)⟩, ⟨areaIndex (1,2,3),true,(469349/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(125647/250000)⟩, ⟨areaIndex (0,3,5),true,(480403/1000000)⟩, ⟨areaIndex (0,3,4),false,(631759/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(419429/1000000)⟩, ⟨areaIndex (0,2,4),true,(25481/50000)⟩, ⟨areaIndex (0,2,3),true,(267593/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[14, 323, 315],⟨areaIndex (2,3,4),true,(70441/200000)⟩⟩, .regular ⟨.polynomial 26,[325, 322, 22],⟨areaIndex (2,4,5),true,(132447/250000)⟩⟩,
   .regular ⟨.polynomial 27,[323, 320, 22],⟨areaIndex (2,5,8),true,(4549/10000)⟩⟩, .regular ⟨.polynomial 54,[324, 28, 15],⟨areaIndex (2,5,9),true,(607843/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(117553/250000)⟩⟩, .regular ⟨.polynomial 29,[38],⟨areaIndex (2,4,5),false,(78391/125000)⟩⟩,
   .regular ⟨.polynomial 73,[2],⟨areaIndex (4,5,9),false,(392157/1000000)⟩⟩, .support 61 ⟨areaIndex (1,2,9), areaIndex (1,2,8), areaIndex (2,8,9), (1023/1000)⟩ [9, 50] ⟨areaIndex (2,8,9),true,(197029/1000000)⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (1,2,5),true,(469349/1000000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(117553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[54, 328, 64, 41, 39, 335, 320],⟨areaIndex (3,7,9),true,(55871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[19, 326, 33, 352, 358, 39, 11],⟨areaIndex (1,8,9),true,(227311/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(227311/1000000)⟩, ⟨areaIndex (3,7,9),true,(55871/500000)⟩, ⟨areaIndex (2,3,4),false,(117553/250000)⟩,
   ⟨areaIndex (1,2,5),true,(469349/1000000)⟩, ⟨areaIndex (2,8,9),true,(197029/1000000)⟩, ⟨areaIndex (4,5,9),false,(392157/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(78391/125000)⟩, ⟨areaIndex (2,4,9),false,(117553/250000)⟩, ⟨areaIndex (2,5,9),true,(607843/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4549/10000)⟩, ⟨areaIndex (2,4,5),true,(132447/250000)⟩, ⟨areaIndex (2,3,4),true,(70441/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 327, 34, 353, 31, 1, 44],⟨areaIndex (7,8,9),true,(150363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[56, 331, 28, 43, 41, 338, 323],⟨areaIndex (3,7,9),true,(55899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[309, 39, 342, 44, 366, 25, 43],⟨areaIndex (0,3,7),true,(276197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[310, 40, 343, 45, 366, 25, 21],⟨areaIndex (0,4,7),true,(165209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[311, 41, 344, 46, 68, 25, 34],⟨areaIndex (0,7,8),true,(112771/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[312, 42, 345, 47, 30, 31, 327],⟨areaIndex (3,7,8),true,(56323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[272, 331, 15, 32, 371, 370, 368],⟨areaIndex (0,1,8),true,(14927/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[13, 40, 340, 343, 29, 45],⟨areaIndex (0,2,7),true,(58453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[14, 41, 341, 344, 324, 360],⟨areaIndex (0,4,7),false,(103499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[15, 42, 342, 345, 25, 12],⟨areaIndex (1,2,7),true,(74863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 43, 343, 346, 21, 348],⟨areaIndex (2,3,7),true,(80751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[17, 44, 344, 347, 56, 19],⟨areaIndex (2,7,9),true,(29087/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(29087/200000)⟩, ⟨areaIndex (2,3,7),true,(80751/500000)⟩, ⟨areaIndex (1,2,7),true,(74863/500000)⟩,
   ⟨areaIndex (0,4,7),false,(103499/200000)⟩, ⟨areaIndex (0,2,7),true,(58453/500000)⟩, ⟨areaIndex (0,1,8),true,(14927/100000)⟩,
   ⟨areaIndex (3,7,8),true,(56323/500000)⟩, ⟨areaIndex (0,7,8),true,(112771/500000)⟩, ⟨areaIndex (0,4,7),true,(165209/500000)⟩,
   ⟨areaIndex (0,3,7),true,(276197/1000000)⟩, ⟨areaIndex (3,7,9),true,(55899/500000)⟩, ⟨areaIndex (7,8,9),true,(150363/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 45, 345, 348, 14, 312],⟨areaIndex (3,4,7),false,(14791/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[19, 46, 346, 349, 19],⟨areaIndex (4,5,7),false,(55141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[20, 47, 347, 350, 21, 19],⟨areaIndex (4,7,9),false,(388907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[22, 332, 19, 350, 331, 329],⟨areaIndex (0,2,8),false,(117497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[23, 333, 20, 351, 324, 323],⟨areaIndex (1,2,8),false,(48751/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[24, 334, 21, 352, 33, 29],⟨areaIndex (1,4,8),true,(208579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[25, 335, 22, 353, 20, 355],⟨areaIndex (2,3,8),false,(265819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[26, 336, 23, 354, 26],⟨areaIndex (2,8,9),false,(71053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,7,9, true⟩,[5, 19, 337, 339, 5],⟨areaIndex (7,8,9),false,(202907/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 18, 10],⟨areaIndex (0,2,3),true,(110921/200000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 18, 358],⟨areaIndex (0,2,4),true,(135081/250000)⟩⟩, .regular ⟨.polynomial 34,[15, 18, 353],⟨areaIndex (0,2,8),true,(54431/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(54431/125000)⟩, ⟨areaIndex (0,2,4),true,(135081/250000)⟩, ⟨areaIndex (0,2,3),true,(110921/200000)⟩,
   ⟨areaIndex (7,8,9),false,(202907/1000000)⟩, ⟨areaIndex (2,8,9),false,(71053/250000)⟩, ⟨areaIndex (2,3,8),false,(265819/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(208579/1000000)⟩, ⟨areaIndex (1,2,8),false,(48751/100000)⟩, ⟨areaIndex (0,2,8),false,(117497/200000)⟩,
   ⟨areaIndex (4,7,9),false,(388907/1000000)⟩, ⟨areaIndex (4,5,7),false,(55141/125000)⟩, ⟨areaIndex (3,4,7),false,(14791/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 74,[16, 55, 12],⟨areaIndex (0,2,9),true,(13009/31250)⟩⟩, .regular ⟨.polynomial 36,[15, 54, 14],⟨areaIndex (1,2,3),true,(59959/125000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 54, 362],⟨areaIndex (1,2,4),true,(547479/1000000)⟩⟩, .regular ⟨.polynomial 37,[335, 17, 363],⟨areaIndex (1,4,7),false,(417967/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[18, 368, 16],⟨areaIndex (1,2,9),true,(388161/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 29, 346],⟨areaIndex (1,4,9),true,(52889/100000)⟩⟩,
   .regular ⟨.polynomial 39,[365, 34, 347],⟨areaIndex (2,4,9),true,(383029/1000000)⟩⟩, .regular ⟨.polynomial 76,[358, 25, 350],⟨areaIndex (3,4,7),true,(149323/500000)⟩⟩,
   .regular ⟨.polynomial 40,[357, 26, 64],⟨areaIndex (3,5,7),true,(237273/500000)⟩⟩, .regular ⟨.polynomial 41,[352, 350, 32],⟨areaIndex (4,7,9),true,(336363/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[37, 74, 5, 379, 343],⟨areaIndex (1,5,9),true,(627753/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 368, 73, 371, 41],⟨areaIndex (0,2,7),true,(121459/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(121459/1000000)⟩, ⟨areaIndex (1,5,9),true,(627753/1000000)⟩, ⟨areaIndex (4,7,9),true,(336363/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(237273/500000)⟩, ⟨areaIndex (3,4,7),true,(149323/500000)⟩, ⟨areaIndex (2,4,9),true,(383029/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(52889/100000)⟩, ⟨areaIndex (1,2,9),true,(388161/1000000)⟩, ⟨areaIndex (1,4,7),false,(417967/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(547479/1000000)⟩, ⟨areaIndex (1,2,3),true,(59959/125000)⟩, ⟨areaIndex (0,2,9),true,(13009/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[9, 369, 39, 372, 42],⟨areaIndex (1,2,7),true,(15079/100000)⟩⟩, .regular ⟨.polynomial 7,[15, 359, 390, 374, 18],⟨areaIndex (0,3,9),true,(56643/250000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 360, 63, 375, 19],⟨areaIndex (1,3,9),true,(51283/250000)⟩⟩, .regular ⟨.polynomial 64,[12, 356, 9, 374, 46],⟨areaIndex (1,4,8),true,(212887/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[50, 366, 9, 368, 42],⟨areaIndex (4,5,9),true,(180539/1000000)⟩⟩, .regular ⟨.polynomial 55,[403, 379, 60, 44, 347],⟨areaIndex (0,2,5),true,(296993/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[378, 9, 375, 10, 28],⟨areaIndex (2,3,7),true,(81503/500000)⟩⟩, .regular ⟨.polynomial 56,[379, 67, 376, 9, 29],⟨areaIndex (2,7,9),true,(149347/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[20, 366, 397, 48, 25],⟨areaIndex (0,8,9),true,(221279/1000000)⟩⟩, .regular ⟨.polynomial 66,[21, 362, 0, 380, 25],⟨areaIndex (0,4,8),true,(107447/500000)⟩⟩,
   .regular ⟨.polynomial 79,[40, 363, 368, 365, 25],⟨areaIndex (3,4,8),true,(18851/200000)⟩⟩, .regular ⟨.polynomial 13,[57, 387, 380, 17, 383, 12, 354],⟨areaIndex (4,5,7),true,(351841/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(351841/1000000)⟩, ⟨areaIndex (3,4,8),true,(18851/200000)⟩, ⟨areaIndex (0,4,8),true,(107447/500000)⟩,
   ⟨areaIndex (0,8,9),true,(221279/1000000)⟩, ⟨areaIndex (2,7,9),true,(149347/1000000)⟩, ⟨areaIndex (2,3,7),true,(81503/500000)⟩,
   ⟨areaIndex (0,2,5),true,(296993/1000000)⟩, ⟨areaIndex (4,5,9),true,(180539/1000000)⟩, ⟨areaIndex (1,4,8),true,(212887/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(51283/250000)⟩, ⟨areaIndex (0,3,9),true,(56643/250000)⟩, ⟨areaIndex (1,2,7),true,(15079/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[381, 48, 378, 13, 57, 388, 355],⟨areaIndex (5,7,8),true,(136649/500000)⟩⟩, .regular ⟨.polynomial 48,[306, 18, 389, 26, 408, 385, 357],⟨areaIndex (0,7,9),true,(80249/500000)⟩⟩,
   .regular ⟨.polynomial 17,[403, 19, 372, 27, 12, 385, 52],⟨areaIndex (0,8,9),true,(45487/200000)⟩⟩, .regular ⟨.polynomial 80,[76, 20, 373, 24, 12, 386, 53],⟨areaIndex (1,8,9),true,(235731/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 55, 392, 390, 13, 385, 353],⟨areaIndex (1,3,7),true,(87013/500000)⟩⟩, .regular ⟨.polynomial 19,[19, 56, 393, 63, 23, 386, 354],⟨areaIndex (1,4,7),true,(318451/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 57, 394, 64, 24, 387, 26],⟨areaIndex (2,5,9),true,(306637/500000)⟩⟩, .regular ⟨.polynomial 71,[54, 58, 3, 388, 395, 64, 356],⟨areaIndex (1,7,8),true,(167471/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[421, 9, 29, 409, 419, 82, 372],⟨areaIndex (1,3,8),true,(27147/250000)⟩⟩, .regular ⟨.polynomial 82,[15, 379, 2, 410, 32, 382, 38],⟨areaIndex (0,5,9),true,(464111/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[31, 380, 27, 1, 29, 11, 71],⟨areaIndex (2,3,8),true,(35419/200000)⟩⟩, .regular ⟨.polynomial 68,[423, 376, 412, 29, 52, 385, 369],⟨areaIndex (1,3,8),true,(21841/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(21841/200000)⟩, ⟨areaIndex (2,3,8),true,(35419/200000)⟩, ⟨areaIndex (0,5,9),true,(464111/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(27147/250000)⟩, ⟨areaIndex (1,7,8),true,(167471/1000000)⟩, ⟨areaIndex (2,5,9),true,(306637/500000)⟩,
   ⟨areaIndex (1,4,7),true,(318451/1000000)⟩, ⟨areaIndex (1,3,7),true,(87013/500000)⟩, ⟨areaIndex (1,8,9),true,(235731/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(45487/200000)⟩, ⟨areaIndex (0,7,9),true,(80249/500000)⟩, ⟨areaIndex (5,7,8),true,(136649/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 51,[398, 400, 405, 16, 63, 58, 369],⟨areaIndex (5,7,9),true,(385561/1000000)⟩⟩, .regular ⟨.polynomial 69,[25, 58, 18],⟨areaIndex (0,2,3),true,(280331/500000)⟩⟩,
   .regular ⟨.polynomial 70,[26, 58, 398],⟨areaIndex (0,2,4),true,(544877/1000000)⟩⟩, .regular ⟨.polynomial 21,[27, 58, 393],⟨areaIndex (0,2,8),true,(440001/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[48, 13, 44],⟨areaIndex (0,2,9),false,(322131/500000)⟩⟩, .regular ⟨.polynomial 58,[62, 56, 52],⟨areaIndex (0,3,4),false,(611073/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 15, 383],⟨areaIndex (0,4,9),true,(535329/1000000)⟩⟩, .regular ⟨.polynomial 23,[30, 14, 24],⟨areaIndex (1,2,3),true,(243911/500000)⟩⟩,
   .regular ⟨.polynomial 85,[376, 71, 78],⟨areaIndex (1,4,5),true,(84611/250000)⟩⟩, .regular ⟨.polynomial 24,[32, 15, 405],⟨areaIndex (1,2,4),true,(562241/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[378, 33, 406],⟨areaIndex (1,4,7),false,(416903/1000000)⟩⟩, .regular ⟨.polynomial 59,[34, 411, 27],⟨areaIndex (1,2,9),true,(393137/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(393137/1000000)⟩, ⟨areaIndex (1,4,7),false,(416903/1000000)⟩, ⟨areaIndex (1,2,4),true,(562241/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(84611/250000)⟩, ⟨areaIndex (1,2,3),true,(243911/500000)⟩, ⟨areaIndex (0,4,9),true,(535329/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(611073/1000000)⟩, ⟨areaIndex (0,2,9),false,(322131/500000)⟩, ⟨areaIndex (0,2,8),true,(440001/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(544877/1000000)⟩, ⟨areaIndex (0,2,3),true,(280331/500000)⟩, ⟨areaIndex (5,7,9),true,(385561/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 72,[1, 412, 57],⟨areaIndex (1,4,9),false,(71281/100000)⟩⟩, .regular ⟨.polynomial 60,[33, 21, 390],⟨areaIndex (1,4,9),true,(270809/500000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 409, 27],⟨areaIndex (2,3,4),true,(7287/20000)⟩⟩, .regular ⟨.polynomial 26,[411, 408, 27],⟨areaIndex (2,4,5),true,(537841/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[409, 406, 27],⟨areaIndex (2,5,8),true,(229649/500000)⟩⟩, .regular ⟨.polynomial 54,[410, 33, 16],⟨areaIndex (2,5,9),true,(156977/250000)⟩⟩,
   .regular ⟨.polynomial 86,[31, 72, 397],⟨areaIndex (3,4,7),true,(299901/1000000)⟩⟩, .regular ⟨.polynomial 28,[404, 73, 30],⟨areaIndex (3,5,7),true,(14967/31250)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,9),false,(462159/1000000)⟩⟩, .regular ⟨.polynomial 29,[50],⟨areaIndex (2,4,5),false,(616971/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[4],⟨areaIndex (4,5,9),false,(93023/250000)⟩⟩, .support 61 ⟨areaIndex (1,2,9), areaIndex (1,2,8), areaIndex (2,8,9), (1023/1000)⟩ [11, 66] ⟨areaIndex (2,8,9),true,(205787/1000000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(205787/1000000)⟩, ⟨areaIndex (4,5,9),false,(93023/250000)⟩, ⟨areaIndex (2,4,5),false,(616971/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(462159/1000000)⟩, ⟨areaIndex (3,5,7),true,(14967/31250)⟩, ⟨areaIndex (3,4,7),true,(299901/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(156977/250000)⟩, ⟨areaIndex (2,5,8),true,(229649/500000)⟩, ⟨areaIndex (2,4,5),true,(537841/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7287/20000)⟩, ⟨areaIndex (1,4,9),true,(270809/500000)⟩, ⟨areaIndex (1,4,9),false,(71281/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[16],⟨areaIndex (1,2,5),true,(243911/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(462159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 416, 81, 50, 48, 423, 408],⟨areaIndex (3,7,9),true,(3567/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[21, 40, 41, 440, 446, 48, 13],⟨areaIndex (1,8,9),true,(119329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[22, 41, 42, 441, 38, 1, 54],⟨areaIndex (7,8,9),true,(155113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[72, 419, 33, 52, 50, 426, 411],⟨areaIndex (3,7,9),true,(11439/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[397, 46, 430, 53, 454, 28, 52],⟨areaIndex (0,3,7),true,(286587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[398, 47, 431, 54, 454, 28, 24],⟨areaIndex (0,4,7),true,(71131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,5, true⟩,[399, 48, 432, 55, 454, 50, 34],⟨areaIndex (0,5,7),true,(32637/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[400, 49, 433, 56, 86, 29, 42],⟨areaIndex (0,7,8),true,(118183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[401, 50, 434, 57, 34, 35, 416],⟨areaIndex (3,7,8),true,(57987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[361, 420, 18, 36, 460, 459, 457],⟨areaIndex (0,1,8),true,(74907/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(74907/500000)⟩, ⟨areaIndex (3,7,8),true,(57987/500000)⟩, ⟨areaIndex (0,7,8),true,(118183/500000)⟩,
   ⟨areaIndex (0,5,7),true,(32637/125000)⟩, ⟨areaIndex (0,4,7),true,(71131/200000)⟩, ⟨areaIndex (0,3,7),true,(286587/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(11439/100000)⟩, ⟨areaIndex (7,8,9),true,(155113/1000000)⟩, ⟨areaIndex (1,8,9),true,(119329/500000)⟩,
   ⟨areaIndex (3,7,9),true,(3567/31250)⟩, ⟨areaIndex (2,3,4),false,(462159/1000000)⟩, ⟨areaIndex (1,2,5),true,(243911/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 48, 429, 432, 33, 54],⟨areaIndex (0,2,7),true,(1269/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[15, 49, 430, 433, 413, 449],⟨areaIndex (0,4,7),false,(25679/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[16, 50, 431, 434, 28, 13],⟨areaIndex (1,2,7),true,(79141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 51, 432, 435, 24, 437],⟨areaIndex (2,3,7),true,(20749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[18, 52, 433, 436, 69, 22],⟨areaIndex (2,7,9),true,(30477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 53, 434, 437, 15, 401],⟨areaIndex (3,4,7),false,(5664/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 54, 435, 438, 20],⟨areaIndex (4,5,7),false,(430971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[21, 55, 436, 439, 22, 20],⟨areaIndex (4,7,9),false,(378919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[22, 56, 437, 440, 405, 63],⟨areaIndex (5,7,9),false,(267523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[24, 422, 21, 440, 421, 40],⟨areaIndex (0,2,8),false,(72621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[25, 423, 22, 441, 414, 413],⟨areaIndex (1,2,8),false,(121123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[26, 424, 23, 442, 37, 33],⟨areaIndex (1,4,8),true,(13883/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(13883/62500)⟩, ⟨areaIndex (1,2,8),false,(121123/250000)⟩, ⟨areaIndex (0,2,8),false,(72621/125000)⟩,
   ⟨areaIndex (5,7,9),false,(267523/500000)⟩, ⟨areaIndex (4,7,9),false,(378919/1000000)⟩, ⟨areaIndex (4,5,7),false,(430971/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(5664/15625)⟩, ⟨areaIndex (2,7,9),true,(30477/200000)⟩, ⟨areaIndex (2,3,7),true,(20749/125000)⟩,
   ⟨areaIndex (1,2,7),true,(79141/500000)⟩, ⟨areaIndex (0,4,7),false,(25679/50000)⟩, ⟨areaIndex (0,2,7),true,(1269/10000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[27, 425, 24, 443, 22, 445],⟨areaIndex (2,3,8),false,(51489/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[28, 426, 25, 444, 28],⟨areaIndex (2,8,9),false,(276159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[6, 21, 427, 429, 18, 43],⟨areaIndex (0,4,8),true,(109339/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[7, 22, 428, 430, 38, 451],⟨areaIndex (1,8,9),false,(42511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,3,4, false⟩,[8, 23, 429, 431, 33, 438],⟨areaIndex (3,4,8),true,(96431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,7,9, true⟩,[9, 24, 430, 432, 9],⟨areaIndex (7,8,9),false,(192919/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 23, 14],⟨areaIndex (0,2,3),true,(579479/1000000)⟩⟩, .regular ⟨.polynomial 0,[18, 23, 451],⟨areaIndex (0,2,4),true,(115111/200000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 22, 446],⟨areaIndex (0,2,8),true,(228133/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 66, 434],⟨areaIndex (0,4,9),true,(539113/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 65, 18],⟨areaIndex (1,2,3),true,(4983/10000)⟩⟩, .regular ⟨.polynomial 37,[20, 65, 455],⟨areaIndex (1,2,4),true,(569733/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(569733/1000000)⟩, ⟨areaIndex (1,2,3),true,(4983/10000)⟩, ⟨areaIndex (0,4,9),true,(539113/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(228133/500000)⟩, ⟨areaIndex (0,2,4),true,(115111/200000)⟩, ⟨areaIndex (0,2,3),true,(579479/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(192919/1000000)⟩, ⟨areaIndex (3,4,8),true,(96431/1000000)⟩, ⟨areaIndex (1,8,9),false,(42511/125000)⟩,
   ⟨areaIndex (0,4,8),true,(109339/500000)⟩, ⟨areaIndex (2,8,9),false,(276159/1000000)⟩, ⟨areaIndex (2,3,8),false,(51489/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[428, 21, 456],⟨areaIndex (1,4,7),false,(409411/1000000)⟩⟩, .regular ⟨.polynomial 87,[22, 65, 451],⟨areaIndex (1,2,8),true,(418753/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[23, 462, 21],⟨areaIndex (1,2,9),true,(403667/1000000)⟩⟩, .regular ⟨.polynomial 75,[430, 463, 22],⟨areaIndex (1,2,7),false,(200379/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 36, 441],⟨areaIndex (1,4,9),true,(276893/500000)⟩⟩, .regular ⟨.polynomial 88,[25, 458, 45],⟨areaIndex (2,3,5),true,(46121/62500)⟩⟩,
   .regular ⟨.polynomial 39,[461, 42, 443],⟨areaIndex (2,4,9),true,(391787/1000000)⟩⟩, .regular ⟨.polynomial 76,[14, 32, 446],⟨areaIndex (3,4,7),true,(61081/200000)⟩⟩,
   .regular ⟨.polynomial 40,[453, 33, 79],⟨areaIndex (3,5,7),true,(15071/31250)⟩⟩, .regular ⟨.polynomial 41,[448, 446, 40],⟨areaIndex (4,7,9),true,(341113/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[45, 91, 7, 475, 439],⟨areaIndex (1,5,9),true,(82919/125000)⟩⟩, .regular ⟨.polynomial 42,[11, 464, 46, 467, 49],⟨areaIndex (1,2,7),true,(39853/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(39853/250000)⟩, ⟨areaIndex (1,5,9),true,(82919/125000)⟩, ⟨areaIndex (4,7,9),true,(341113/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(15071/31250)⟩, ⟨areaIndex (3,4,7),true,(61081/200000)⟩, ⟨areaIndex (2,4,9),true,(391787/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(46121/62500)⟩, ⟨areaIndex (1,4,9),true,(276893/500000)⟩, ⟨areaIndex (1,2,7),false,(200379/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(403667/1000000)⟩, ⟨areaIndex (1,2,8),true,(418753/1000000)⟩, ⟨areaIndex (1,4,7),false,(409411/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 7,[17, 454, 485, 469, 23],⟨areaIndex (0,3,9),true,(242927/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 455, 73, 470, 24],⟨areaIndex (1,3,9),true,(3429/15625)⟩⟩,
   .regular ⟨.polynomial 89,[391, 4, 42, 474, 13],⟨areaIndex (0,7,9),true,(83929/500000)⟩⟩, .regular ⟨.polynomial 90,[43, 468, 42, 471, 32],⟨areaIndex (0,2,7),true,(133089/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[15, 31, 476, 88, 6],⟨areaIndex (1,5,7),false,(546249/1000000)⟩⟩, .regular ⟨.polynomial 78,[473, 8, 470, 9, 34],⟨areaIndex (2,3,7),true,(84987/500000)⟩⟩,
   .regular ⟨.polynomial 56,[474, 77, 471, 8, 35],⟨areaIndex (2,7,9),true,(15681/100000)⟩⟩, .regular ⟨.polynomial 92,[43, 80, 492, 17, 33],⟨areaIndex (1,3,8),true,(1127/10000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 462, 493, 56, 31],⟨areaIndex (0,8,9),true,(239161/1000000)⟩⟩, .regular ⟨.polynomial 66,[24, 458, 0, 476, 31],⟨areaIndex (0,4,8),true,(234193/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[20, 464, 2, 58, 33],⟨areaIndex (1,8,9),true,(241357/1000000)⟩⟩, .regular ⟨.polynomial 93,[21, 465, 3, 59, 31],⟨areaIndex (2,3,8),true,(91353/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(91353/500000)⟩, ⟨areaIndex (1,8,9),true,(241357/1000000)⟩, ⟨areaIndex (0,4,8),true,(234193/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(239161/1000000)⟩, ⟨areaIndex (1,3,8),true,(1127/10000)⟩, ⟨areaIndex (2,7,9),true,(15681/100000)⟩,
   ⟨areaIndex (2,3,7),true,(84987/500000)⟩, ⟨areaIndex (1,5,7),false,(546249/1000000)⟩, ⟨areaIndex (0,2,7),true,(133089/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(83929/500000)⟩, ⟨areaIndex (1,3,9),true,(3429/15625)⟩, ⟨areaIndex (0,3,9),true,(242927/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 79,[49, 461, 466, 463, 30],⟨areaIndex (3,4,8),true,(100739/1000000)⟩⟩, .regular ⟨.polynomial 94,[29, 485, 18, 402, 27, 13, 24],⟨areaIndex (0,2,9),true,(220329/500000)⟩⟩,
   .regular ⟨.polynomial 13,[70, 486, 479, 21, 482, 15, 453],⟨areaIndex (4,5,7),true,(183071/500000)⟩⟩, .regular ⟨.polynomial 14,[480, 4, 477, 16, 70, 487, 454],⟨areaIndex (5,7,8),true,(284573/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[501, 21, 470, 32, 15, 483, 62],⟨areaIndex (0,8,9),true,(243541/1000000)⟩⟩, .regular ⟨.polynomial 80,[37, 63, 471, 29, 15, 484, 22],⟨areaIndex (1,3,8),false,(106921/500000)⟩⟩,
   .regular ⟨.polynomial 80,[10, 23, 472, 30, 16, 485, 64],⟨areaIndex (1,8,9),true,(254347/1000000)⟩⟩, .regular ⟨.polynomial 18,[61, 66, 491, 25, 17, 484, 452],⟨areaIndex (1,3,7),true,(89971/500000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 67, 492, 76, 27, 485, 453],⟨areaIndex (1,4,7),true,(332857/1000000)⟩⟩, .regular ⟨.polynomial 19,[23, 68, 493, 77, 28, 486, 32],⟨areaIndex (2,5,9),true,(163603/250000)⟩⟩,
   .regular ⟨.polynomial 71,[65, 69, 3, 487, 494, 77, 455],⟨areaIndex (1,7,8),true,(8823/50000)⟩⟩, .regular ⟨.polynomial 81,[520, 10, 35, 508, 518, 11, 471],⟨areaIndex (1,3,8),true,(115063/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(115063/1000000)⟩, ⟨areaIndex (1,7,8),true,(8823/50000)⟩, ⟨areaIndex (2,5,9),true,(163603/250000)⟩,
   ⟨areaIndex (1,4,7),true,(332857/1000000)⟩, ⟨areaIndex (1,3,7),true,(89971/500000)⟩, ⟨areaIndex (1,8,9),true,(254347/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(106921/500000)⟩, ⟨areaIndex (0,8,9),true,(243541/1000000)⟩, ⟨areaIndex (5,7,8),true,(284573/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(183071/500000)⟩, ⟨areaIndex (0,2,9),true,(220329/500000)⟩, ⟨areaIndex (3,4,8),true,(100739/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 95,[521, 481, 71, 509, 518, 12, 6],⟨areaIndex (0,2,5),true,(166029/500000)⟩⟩, .regular ⟨.polynomial 82,[0, 479, 3, 510, 11, 482, 48],⟨areaIndex (0,5,9),true,(257769/500000)⟩⟩,
   .regular ⟨.polynomial 83,[38, 480, 31, 2, 35, 13, 85],⟨areaIndex (2,3,8),true,(3041/15625)⟩⟩, .regular ⟨.polynomial 96,[83, 499, 90, 20, 74, 29, 467],⟨areaIndex (5,7,9),true,(203947/500000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 66, 490],⟨areaIndex (0,2,8),true,(92491/200000)⟩⟩, .regular ⟨.polynomial 84,[55, 12, 51],⟨areaIndex (0,2,9),false,(306793/500000)⟩⟩,
   .regular ⟨.polynomial 58,[71, 64, 60],⟨areaIndex (0,3,4),false,(589489/1000000)⟩⟩, .regular ⟨.polynomial 97,[65, 28, 59],⟨areaIndex (0,4,9),false,(724641/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 12, 26],⟨areaIndex (1,2,3),true,(31833/62500)⟩⟩, .regular ⟨.polynomial 85,[473, 80, 89],⟨areaIndex (1,4,5),true,(36497/100000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 13, 502],⟨areaIndex (1,2,4),true,(585269/1000000)⟩⟩, .regular ⟨.polynomial 24,[475, 35, 503],⟨areaIndex (1,4,7),false,(408281/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(408281/1000000)⟩, ⟨areaIndex (1,2,4),true,(585269/1000000)⟩, ⟨areaIndex (1,4,5),true,(36497/100000)⟩,
   ⟨areaIndex (1,2,3),true,(31833/62500)⟩, ⟨areaIndex (0,4,9),false,(724641/1000000)⟩, ⟨areaIndex (0,3,4),false,(589489/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(306793/500000)⟩, ⟨areaIndex (0,2,8),true,(92491/200000)⟩, ⟨areaIndex (5,7,9),true,(203947/500000)⟩,
   ⟨areaIndex (2,3,8),true,(3041/15625)⟩, ⟨areaIndex (0,5,9),true,(257769/500000)⟩, ⟨areaIndex (0,2,5),true,(166029/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 98,[44, 31, 501],⟨areaIndex (1,2,5),false,(163407/250000)⟩⟩, .regular ⟨.polynomial 99,[37, 14, 499],⟨areaIndex (1,2,8),true,(53609/125000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 510, 31],⟨areaIndex (1,2,9),true,(204611/500000)⟩⟩, .regular ⟨.polynomial 72,[3, 511, 67],⟨areaIndex (1,4,9),false,(3471/5000)⟩⟩,
   .regular ⟨.polynomial 100,[13, 95, 497],⟨areaIndex (2,3,5),true,(373461/500000)⟩⟩, .regular ⟨.polynomial 26,[509, 506, 26],⟨areaIndex (2,4,5),true,(276071/500000)⟩⟩,
   .regular ⟨.polynomial 27,[507, 504, 26],⟨areaIndex (2,5,8),true,(470573/1000000)⟩⟩, .regular ⟨.polynomial 54,[508, 36, 15],⟨areaIndex (2,5,9),true,(82213/125000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(223929/500000)⟩⟩, .regular ⟨.polynomial 29,[50],⟨areaIndex (2,4,5),false,(608213/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[2],⟨areaIndex (4,5,9),false,(42787/125000)⟩⟩, .support 61 ⟨areaIndex (1,2,9), areaIndex (1,2,8), areaIndex (2,8,9), (1023/1000)⟩ [8, 72] ⟨areaIndex (2,8,9),true,(107707/500000)⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(107707/500000)⟩, ⟨areaIndex (4,5,9),false,(42787/125000)⟩, ⟨areaIndex (2,4,5),false,(608213/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(223929/500000)⟩, ⟨areaIndex (2,5,9),true,(82213/125000)⟩, ⟨areaIndex (2,5,8),true,(470573/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(276071/500000)⟩, ⟨areaIndex (2,3,5),true,(373461/500000)⟩, ⟨areaIndex (1,4,9),false,(3471/5000)⟩,
   ⟨areaIndex (1,2,9),true,(204611/500000)⟩, ⟨areaIndex (1,2,8),true,(53609/125000)⟩, ⟨areaIndex (1,2,5),false,(163407/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 31,[15],⟨areaIndex (1,2,5),true,(31833/62500)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (3,4,5),false,(126539/500000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(223929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[77, 513, 89, 47, 50, 520, 505],⟨areaIndex (3,7,9),true,(116999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[21, 39, 42, 537, 49, 0, 54],⟨areaIndex (7,8,9),true,(161047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[78, 515, 30, 53, 51, 522, 507],⟨areaIndex (3,7,9),true,(117273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[493, 47, 526, 54, 90, 25, 37],⟨areaIndex (0,7,8),true,(124279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,8, true⟩,[494, 48, 527, 55, 17, 36],⟨areaIndex (1,7,8),true,(90217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[495, 49, 528, 56, 32, 29, 510],⟨areaIndex (3,7,8),true,(121963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[455, 514, 14, 30, 554, 553, 551],⟨areaIndex (0,1,8),true,(151209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 43, 523, 526, 23, 9],⟨areaIndex (1,2,7),true,(167371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 44, 524, 527, 64, 15],⟨areaIndex (2,7,9),true,(80237/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(80237/500000)⟩, ⟨areaIndex (1,2,7),true,(167371/1000000)⟩, ⟨areaIndex (0,1,8),true,(151209/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(121963/1000000)⟩, ⟨areaIndex (1,7,8),true,(90217/500000)⟩, ⟨areaIndex (0,7,8),true,(124279/500000)⟩,
   ⟨areaIndex (3,7,9),true,(117273/1000000)⟩, ⟨areaIndex (7,8,9),true,(161047/1000000)⟩, ⟨areaIndex (3,7,9),true,(116999/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(223929/500000)⟩, ⟨areaIndex (3,4,5),false,(126539/500000)⟩, ⟨areaIndex (1,2,5),true,(31833/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 45, 525, 528, 9, 10],⟨areaIndex (3,4,7),false,(69919/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 46, 526, 529, 15],⟨areaIndex (4,5,7),false,(422213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[16, 47, 527, 530, 17, 15],⟨areaIndex (4,7,9),false,(363237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[18, 512, 15, 530, 511, 33],⟨areaIndex (0,2,8),false,(569031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[19, 513, 16, 531, 504, 503],⟨areaIndex (1,2,8),false,(239433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 514, 17, 532, 14, 534],⟨areaIndex (2,3,8),false,(242547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 517, 9, 53, 535, 71, 6],⟨areaIndex (2,8,9),true,(5417/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,9, true⟩,[4, 14, 516, 518, 35, 64],⟨areaIndex (0,8,9),false,(310603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[5, 15, 517, 519, 28, 540],⟨areaIndex (1,8,9),false,(78729/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,3,7, false⟩,[6, 16, 518, 520, 8, 15],⟨areaIndex (3,7,8),false,(35139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,7,9, true⟩,[7, 17, 519, 521, 7],⟨areaIndex (7,8,9),false,(177237/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 50, 539],⟨areaIndex (1,2,4),true,(148307/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(148307/250000)⟩, ⟨areaIndex (7,8,9),false,(177237/1000000)⟩, ⟨areaIndex (3,7,8),false,(35139/250000)⟩,
   ⟨areaIndex (1,8,9),false,(78729/250000)⟩, ⟨areaIndex (0,8,9),false,(310603/1000000)⟩, ⟨areaIndex (2,8,9),true,(5417/25000)⟩,
   ⟨areaIndex (2,3,8),false,(242547/1000000)⟩, ⟨areaIndex (1,2,8),false,(239433/500000)⟩, ⟨areaIndex (0,2,8),false,(569031/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(363237/1000000)⟩, ⟨areaIndex (4,5,7),false,(422213/1000000)⟩, ⟨areaIndex (3,4,7),false,(69919/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 87,[13, 16, 534],⟨areaIndex (1,2,8),true,(88161/200000)⟩⟩, .regular ⟨.polynomial 87,[8, 14, 535],⟨areaIndex (1,7,8),false,(43699/200000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 546, 14],⟨areaIndex (1,2,9),true,(84169/200000)⟩⟩, .regular ⟨.polynomial 39,[542, 8, 524],⟨areaIndex (2,4,9),true,(10067/25000)⟩⟩,
   .regular ⟨.polynomial 41,[527, 525, 23],⟨areaIndex (4,7,9),true,(347047/1000000)⟩⟩, .regular ⟨.polynomial 101,[574, 43, 571, 5, 40],⟨areaIndex (0,1,4),true,(27267/200000)⟩⟩,
   .regular ⟨.polynomial 102,[467, 25, 23, 550, 4],⟨areaIndex (0,7,9),true,(91411/500000)⟩⟩, .regular ⟨.polynomial 92,[21, 52, 564, 6, 15],⟨areaIndex (1,3,8),true,(1547/12500)⟩⟩,
   .regular ⟨.polynomial 103,[565, 27, 25, 534, 10],⟨areaIndex (0,8,9),true,(135509/500000)⟩⟩, .regular ⟨.polynomial 103,[566, 28, 26, 535, 13],⟨areaIndex (3,7,8),true,(61321/500000)⟩⟩,
   .regular ⟨.polynomial 93,[9, 536, 2, 15, 16],⟨areaIndex (1,8,9),true,(279579/1000000)⟩⟩, .regular ⟨.polynomial 93,[10, 537, 3, 16, 14],⟨areaIndex (2,3,8),true,(215331/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(215331/1000000)⟩, ⟨areaIndex (1,8,9),true,(279579/1000000)⟩, ⟨areaIndex (3,7,8),true,(61321/500000)⟩,
   ⟨areaIndex (0,8,9),true,(135509/500000)⟩, ⟨areaIndex (1,3,8),true,(1547/12500)⟩, ⟨areaIndex (0,7,9),true,(91411/500000)⟩,
   ⟨areaIndex (0,1,4),true,(27267/200000)⟩, ⟨areaIndex (4,7,9),true,(347047/1000000)⟩, ⟨areaIndex (2,4,9),true,(10067/25000)⟩,
   ⟨areaIndex (1,2,9),true,(84169/200000)⟩, ⟨areaIndex (1,7,8),false,(43699/200000)⟩, ⟨areaIndex (1,2,8),true,(88161/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 79,[2, 533, 538, 535, 13],⟨areaIndex (3,4,8),true,(113151/1000000)⟩⟩, .regular ⟨.polynomial 104,[6, 534, 4, 8, 14],⟨areaIndex (0,4,9),true,(626609/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[558, 535, 3, 9, 15],⟨areaIndex (1,4,9),true,(596241/1000000)⟩⟩, .regular ⟨.polynomial 106,[45, 8, 552, 1, 555, 61, 25],⟨areaIndex (0,2,9),true,(24533/50000)⟩⟩,
   .regular ⟨.polynomial 107,[12, 582, 2, 39, 0, 54, 536],⟨areaIndex (1,5,9),true,(709221/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 561, 554, 2, 557, 0, 528],⟨areaIndex (4,5,7),true,(387553/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[587, 5, 18, 575, 12, 6, 538],⟨areaIndex (1,3,8),true,(31461/250000)⟩⟩, .regular ⟨.polynomial 83,[19, 545, 15, 0, 16, 6, 51],⟨areaIndex (2,3,8),true,(110533/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 559, 7],⟨areaIndex (2,3,4),true,(427217/1000000)⟩⟩, .regular ⟨.polynomial 26,[561, 558, 3],⟨areaIndex (2,4,5),true,(573553/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (2,4,5),false,(572783/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(572783/1000000)⟩, ⟨areaIndex (2,4,5),true,(573553/1000000)⟩, ⟨areaIndex (2,3,4),true,(427217/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(110533/500000)⟩, ⟨areaIndex (1,3,8),true,(31461/250000)⟩, ⟨areaIndex (4,5,7),true,(387553/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(709221/1000000)⟩, ⟨areaIndex (0,2,9),true,(24533/50000)⟩, ⟨areaIndex (1,4,9),true,(596241/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(626609/1000000)⟩, ⟨areaIndex (3,4,8),true,(113151/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,5)) (low := (573553/1000000))
    (high := (572783/1000000)) hb44
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppppStage1
