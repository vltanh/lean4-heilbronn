module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61429/500000),(139439/500000)), ((64719/500000),(109963/200000)), ((456573/1000000),(4407/5000)), ((42731/100000),(907/1000)), ((187223/1000000),(568249/1000000)), ((165549/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((14939/62500),(698189/1000000)), ((288077/1000000),(166329/250000)), ((395841/1000000),(175201/200000)), ((130999/250000),(870989/1000000)), ((316359/500000),(1)), ((61429/500000),(91983/125000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(1854079921/2500000000)⟩, ⟨areaIndex (2,3,4),false,(15754549/20000000)⟩, ⟨areaIndex (1,4,9),false,(86346265047/100000000000)⟩,
   ⟨areaIndex (1,3,5),false,(493981133/500000000)⟩, ⟨areaIndex (1,3,4),false,(16917397833/20000000000)⟩, ⟨areaIndex (1,2,3),false,(341014767/500000000)⟩,
   ⟨areaIndex (0,4,9),false,(438571/500000)⟩, ⟨areaIndex (0,3,5),false,(438571/500000)⟩, ⟨areaIndex (0,3,4),false,(205035395801/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(1704163651/2500000000)⟩, ⟨areaIndex (0,2,8),false,(76702688569/100000000000)⟩, ⟨areaIndex (0,2,4),false,(421463447221/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(53013575759/100000000000)⟩, ⟨areaIndex (0,1,8),false,(113970006371/200000000000)⟩, ⟨areaIndex (0,1,5),false,(48226582873/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(138738959263/250000000000)⟩, ⟨areaIndex (0,1,2),false,(52426414659/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(7090769793/40000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(217264062147/1000000000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(102760526341/1000000000000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(250597852791/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(65465640749/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(13653734953/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(20283207247/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (1854079921/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (15754549/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (86346265047/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (493981133/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (16917397833/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (341014767/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (438571/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (438571/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (205035395801/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1704163651/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (76702688569/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (421463447221/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (53013575759/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (113970006371/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (48226582873/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (138738959263/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (52426414659/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (7090769793/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (217264062147/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (102760526341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (250597852791/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (65465640749/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (13653734953/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (20283207247/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 4 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 5 1 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 1 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 7 1 3 5 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 7 1 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 8 2 4 5 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 2 0 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 3 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 7 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 8 0 2 5 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 9 0 1 3 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 3 4 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 1 3 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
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

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,4,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 1 2 3 4

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,1,2,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,4,5)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,4,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,8,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (1,4,8) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,3,4) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,5,8) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 3 1 4 5 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 3 1 4 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 7 2 3 5 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 8 2 3 5 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,1,3,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,1,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,8,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,3,4,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,3,5,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,4,5,8)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (1,2,3,7)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (1,3,5,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,4,5,8)

def clause85 : Clause := [(relation85.index facts false).getD []]

def terms86 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms87 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation88 : Relation := .six 0 7 1 3 8 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 3 8 2 4 5 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,1,4,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,4,8,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def terms92 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation93 : Relation := .fan (3,5,7) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 0 7 1 2 3 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 1 7 0 4 5 8

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,1,3,8)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,1,5,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (0,2,5,7)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (2,3,5,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   clause86_holds S hs,
   clause87_holds S hs,
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   clause92_holds S hs,
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 43],⟨areaIndex (4,7,8),false,(55073/250000)⟩⟩, .regular ⟨.polynomial 1,[9, 49, 25],⟨areaIndex (0,4,8),false,(224071/500000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 46, 24],⟨areaIndex (0,3,8),false,(283439/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 51, 25],⟨areaIndex (0,5,8),false,(252571/500000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 39, 28],⟨areaIndex (1,3,8),false,(47387/100000)⟩⟩, .regular ⟨.polynomial 4,[7, 40, 22],⟨areaIndex (1,8,9),false,(491463/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 49, 55, 52, 3],⟨areaIndex (0,4,7),true,(16139/125000)⟩⟩, .regular ⟨.polynomial 6,[49, 45, 48, 47, 9],⟨areaIndex (1,2,3),true,(104797/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 32, 56, 48, 16],⟨areaIndex (1,3,8),true,(31811/125000)⟩⟩, .regular ⟨.polynomial 8,[62, 32, 60, 40, 10],⟨areaIndex (0,3,9),true,(2257/20000)⟩⟩,
   .regular ⟨.polynomial 9,[63, 32, 58, 42, 17],⟨areaIndex (2,3,8),true,(24851/100000)⟩⟩, .regular ⟨.polynomial 10,[62, 33, 59, 36, 18],⟨areaIndex (3,4,8),true,(103163/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(103163/1000000)⟩, ⟨areaIndex (2,3,8),true,(24851/100000)⟩, ⟨areaIndex (0,3,9),true,(2257/20000)⟩,
   ⟨areaIndex (1,3,8),true,(31811/125000)⟩, ⟨areaIndex (1,2,3),true,(104797/1000000)⟩, ⟨areaIndex (0,4,7),true,(16139/125000)⟩,
   ⟨areaIndex (1,8,9),false,(491463/1000000)⟩, ⟨areaIndex (1,3,8),false,(47387/100000)⟩, ⟨areaIndex (0,5,8),false,(252571/500000)⟩,
   ⟨areaIndex (0,3,8),false,(283439/500000)⟩, ⟨areaIndex (0,4,8),false,(224071/500000)⟩, ⟨areaIndex (4,7,8),false,(55073/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[68, 0, 63, 47, 16],⟨areaIndex (0,4,8),true,(245559/1000000)⟩⟩, .regular ⟨.polynomial 12,[53, 30, 48, 36, 15],⟨areaIndex (3,4,8),true,(104797/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 17, 69, 36, 64],⟨areaIndex (1,5,8),false,(353323/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 48, 58, 51, 14],⟨areaIndex (0,1,7),true,(11721/125000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 39, 50, 47, 16],⟨areaIndex (1,3,9),true,(98689/1000000)⟩⟩, .regular ⟨.polynomial 16,[54, 65, 36, 74, 52, 67, 25],⟨areaIndex (1,5,8),true,(39349/125000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 73, 53, 68, 9, 65, 22],⟨areaIndex (0,5,8),true,(135673/500000)⟩⟩, .regular ⟨.polynomial 18,[59, 62, 5, 3, 54, 68, 14],⟨areaIndex (0,4,7),true,(105847/500000)⟩⟩,
   .regular ⟨.polynomial 19,[43, 4, 54, 69, 3, 0, 24],⟨areaIndex (0,7,9),true,(11131/100000)⟩⟩, .regular ⟨.polynomial 20,[60, 64, 43, 5, 3, 70, 16],⟨areaIndex (0,5,7),true,(3381/15625)⟩⟩,
   .regular ⟨.polynomial 21,[57, 1, 39, 6, 56, 65, 16],⟨areaIndex (0,4,7),true,(212259/1000000)⟩⟩, .regular ⟨.polynomial 22,[53, 66, 50, 10, 52, 4, 33],⟨areaIndex (4,5,7),true,(96501/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(96501/1000000)⟩, ⟨areaIndex (0,4,7),true,(212259/1000000)⟩, ⟨areaIndex (0,5,7),true,(3381/15625)⟩,
   ⟨areaIndex (0,7,9),true,(11131/100000)⟩, ⟨areaIndex (0,4,7),true,(105847/500000)⟩, ⟨areaIndex (0,5,8),true,(135673/500000)⟩,
   ⟨areaIndex (1,5,8),true,(39349/125000)⟩, ⟨areaIndex (1,3,9),true,(98689/1000000)⟩, ⟨areaIndex (0,1,7),true,(11721/125000)⟩,
   ⟨areaIndex (1,5,8),false,(353323/500000)⟩, ⟨areaIndex (3,4,8),true,(104797/1000000)⟩, ⟨areaIndex (0,4,8),true,(245559/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[10, 82, 11, 16, 72, 66, 32],⟨areaIndex (1,2,8),true,(34543/250000)⟩⟩, .regular ⟨.polynomial 24,[75, 60, 47, 81, 73, 62, 29],⟨areaIndex (0,5,8),true,(302389/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 59, 12, 10, 74, 62, 24],⟨areaIndex (1,3,7),true,(223847/1000000)⟩⟩, .regular ⟨.polynomial 26,[79, 60, 54, 81, 5, 2, 12],⟨areaIndex (0,2,7),true,(112009/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 45, 76, 62, 82, 51, 34],⟨areaIndex (1,3,8),true,(66883/250000)⟩⟩, .regular ⟨.polynomial 28,[54, 72, 76, 50, 79, 47, 37],⟨areaIndex (5,7,8),true,(50447/500000)⟩⟩,
   .regular ⟨.polynomial 29,[53, 63, 64, 51, 13, 48, 34],⟨areaIndex (7,8,9),true,(97377/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 74, 64],⟨areaIndex (0,1,8),true,(34971/125000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 80, 18],⟨areaIndex (0,4,8),false,(87269/200000)⟩⟩, .regular ⟨.polynomial 32,[20, 39, 50],⟨areaIndex (0,8,9),false,(538583/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[77, 13, 3],⟨areaIndex (0,8,9),true,(301687/1000000)⟩⟩, .regular ⟨.polynomial 34,[39, 6, 21],⟨areaIndex (1,4,8),false,(473541/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(473541/1000000)⟩, ⟨areaIndex (0,8,9),true,(301687/1000000)⟩, ⟨areaIndex (0,8,9),false,(538583/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(87269/200000)⟩, ⟨areaIndex (0,1,8),true,(34971/125000)⟩, ⟨areaIndex (7,8,9),true,(97377/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(50447/500000)⟩, ⟨areaIndex (1,3,8),true,(66883/250000)⟩, ⟨areaIndex (0,2,7),true,(112009/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(223847/1000000)⟩, ⟨areaIndex (0,5,8),true,(302389/1000000)⟩, ⟨areaIndex (1,2,8),true,(34543/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[25, 64, 22],⟨areaIndex (2,3,4),true,(446307/1000000)⟩⟩, .regular ⟨.polynomial 36,[66, 64, 13],⟨areaIndex (2,4,5),true,(282501/1000000)⟩⟩,
   .support 37 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 4] ⟨areaIndex (0,1,9),true,(132477/1000000)⟩, .support 38 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 3] ⟨areaIndex (0,1,4),true,(18783/125000)⟩,
   .regular ⟨.polynomial 39,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 39,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (2,3,4),false,(717499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[56, 76, 86, 27, 94, 83, 29],⟨areaIndex (3,4,7),true,(297113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[54, 70, 87, 16, 91, 6, 63],⟨areaIndex (4,5,7),true,(117159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[53, 1, 22, 94, 103, 37, 87],⟨areaIndex (1,2,7),true,(14643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[54, 32, 33, 94, 104, 38, 88],⟨areaIndex (1,2,8),true,(79903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[55, 33, 34, 95, 8, 30, 81],⟨areaIndex (1,8,9),true,(152761/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(152761/500000)⟩, ⟨areaIndex (1,2,8),true,(79903/500000)⟩, ⟨areaIndex (1,2,7),true,(14643/125000)⟩,
   ⟨areaIndex (4,5,7),true,(117159/1000000)⟩, ⟨areaIndex (3,4,7),true,(297113/1000000)⟩, ⟨areaIndex (2,3,4),false,(717499/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,4),true,(18783/125000)⟩,
   ⟨areaIndex (0,1,9),true,(132477/1000000)⟩, ⟨areaIndex (2,4,5),true,(282501/1000000)⟩, ⟨areaIndex (2,3,4),true,(446307/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[55, 70, 22, 96, 8, 52, 85],⟨areaIndex (1,4,8),false,(12963/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[56, 71, 23, 97, 104, 52],⟨areaIndex (1,5,8),false,(559103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[57, 72, 24, 98, 102, 9],⟨areaIndex (2,5,8),false,(61971/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[55, 7, 87, 24, 90, 88],⟨areaIndex (1,5,7),true,(61607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[56, 38, 87, 23, 12, 103],⟨areaIndex (0,4,8),true,(61881/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[55, 70, 5, 88, 68, 65],⟨areaIndex (0,1,8),false,(97433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[56, 71, 6, 89, 112, 65, 63],⟨areaIndex (0,2,8),false,(21563/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[57, 72, 7, 90, 112, 63, 45],⟨areaIndex (0,3,8),false,(82573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[58, 73, 8, 91, 17, 62],⟨areaIndex (0,8,9),false,(484981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[59, 74, 9, 92, 61, 40],⟨areaIndex (1,3,8),false,(224781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 28, 84, 85, 116, 113, 26],⟨areaIndex (0,1,7),true,(25607/200000)⟩⟩, .regular ⟨.polynomial 41,[102, 29],⟨areaIndex (0,3,5),true,(87593/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(87593/125000)⟩, ⟨areaIndex (0,1,7),true,(25607/200000)⟩, ⟨areaIndex (1,3,8),false,(224781/500000)⟩,
   ⟨areaIndex (0,8,9),false,(484981/1000000)⟩, ⟨areaIndex (0,3,8),false,(82573/200000)⟩, ⟨areaIndex (0,2,8),false,(21563/31250)⟩,
   ⟨areaIndex (0,1,8),false,(97433/200000)⟩, ⟨areaIndex (0,4,8),true,(61881/250000)⟩, ⟨areaIndex (1,5,7),true,(61607/500000)⟩,
   ⟨areaIndex (2,5,8),false,(61971/125000)⟩, ⟨areaIndex (1,5,8),false,(559103/1000000)⟩, ⟨areaIndex (1,4,8),false,(12963/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[93, 29],⟨areaIndex (1,4,9),true,(697227/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 104, 94],⟨areaIndex (0,1,8),true,(62807/200000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 111, 105],⟨areaIndex (3,7,8),false,(45373/200000)⟩⟩, .regular ⟨.polynomial 45,[17, 99, 92],⟨areaIndex (1,2,4),true,(37893/125000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 97, 34],⟨areaIndex (1,5,8),true,(79277/250000)⟩⟩, .regular ⟨.polynomial 47,[94, 92, 20],⟨areaIndex (2,4,5),true,(303159/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 49, 107, 106, 68],⟨areaIndex (1,2,3),true,(21879/200000)⟩⟩, .regular ⟨.polynomial 8,[120, 90, 118, 98, 24],⟨areaIndex (0,3,9),true,(24779/200000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 91, 108, 99, 25],⟨areaIndex (1,3,9),true,(104133/1000000)⟩⟩, .regular ⟨.polynomial 49,[118, 102, 112, 42, 6],⟨areaIndex (0,1,7),true,(64943/500000)⟩⟩,
   .regular ⟨.polynomial 50,[118, 103, 113, 41, 16],⟨areaIndex (3,7,8),true,(104333/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 104, 114, 106, 17],⟨areaIndex (4,7,8),true,(100513/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100513/1000000)⟩, ⟨areaIndex (3,7,8),true,(104333/1000000)⟩, ⟨areaIndex (0,1,7),true,(64943/500000)⟩,
   ⟨areaIndex (1,3,9),true,(104133/1000000)⟩, ⟨areaIndex (0,3,9),true,(24779/200000)⟩, ⟨areaIndex (1,2,3),true,(21879/200000)⟩,
   ⟨areaIndex (2,4,5),true,(303159/1000000)⟩, ⟨areaIndex (1,5,8),true,(79277/250000)⟩, ⟨areaIndex (1,2,4),true,(37893/125000)⟩,
   ⟨areaIndex (3,7,8),false,(45373/200000)⟩, ⟨areaIndex (0,1,8),true,(62807/200000)⟩, ⟨areaIndex (1,4,9),true,(697227/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[46, 105, 115, 7, 18],⟨areaIndex (5,7,8),true,(59131/500000)⟩⟩, .regular ⟨.polynomial 53,[116, 25, 38, 106, 19],⟨areaIndex (7,8,9),true,(28979/250000)⟩⟩,
   .regular ⟨.polynomial 18,[114, 117, 60, 4, 109, 123, 16],⟨areaIndex (0,4,7),true,(5789/25000)⟩⟩, .regular ⟨.polynomial 19,[98, 5, 14, 124, 6, 0, 79],⟨areaIndex (0,7,9),true,(29861/250000)⟩⟩,
   .regular ⟨.polynomial 20,[115, 119, 98, 6, 11, 125, 18],⟨areaIndex (0,5,7),true,(47207/200000)⟩⟩, .regular ⟨.polynomial 24,[17, 112, 99, 37, 125, 114, 81],⟨areaIndex (0,5,8),true,(306123/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[129, 111, 64, 8, 126, 114, 45],⟨areaIndex (1,3,7),true,(119287/500000)⟩⟩, .regular ⟨.polynomial 26,[131, 112, 106, 17, 2, 32, 29],⟨areaIndex (0,2,7),true,(20173/125000)⟩⟩,
   .regular ⟨.polynomial 27,[137, 97, 128, 19, 18, 103, 86],⟨areaIndex (1,3,8),true,(272273/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 9, 44, 114, 17, 10, 85],⟨areaIndex (2,7,8),true,(99459/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[98, 20, 27],⟨areaIndex (1,2,8),false,(585687/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 126, 116],⟨areaIndex (0,1,8),true,(157943/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(157943/500000)⟩, ⟨areaIndex (1,2,8),false,(585687/1000000)⟩, ⟨areaIndex (2,7,8),true,(99459/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(272273/1000000)⟩, ⟨areaIndex (0,2,7),true,(20173/125000)⟩, ⟨areaIndex (1,3,7),true,(119287/500000)⟩,
   ⟨areaIndex (0,5,8),true,(306123/1000000)⟩, ⟨areaIndex (0,5,7),true,(47207/200000)⟩, ⟨areaIndex (0,7,9),true,(29861/250000)⟩,
   ⟨areaIndex (0,4,7),true,(5789/25000)⟩, ⟨areaIndex (7,8,9),true,(28979/250000)⟩, ⟨areaIndex (5,7,8),true,(59131/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[4, 9, 113],⟨areaIndex (0,2,4),true,(60743/125000)⟩⟩, .regular ⟨.polynomial 57,[136, 92, 43],⟨areaIndex (0,4,5),false,(244571/500000)⟩⟩,
   .regular ⟨.polynomial 58,[135, 129, 15],⟨areaIndex (0,3,8),true,(290333/1000000)⟩⟩, .regular ⟨.polynomial 33,[130, 11, 13],⟨areaIndex (0,8,9),true,(8209/25000)⟩⟩,
   .regular ⟨.polynomial 59,[124, 121, 16],⟨areaIndex (1,4,8),true,(286513/1000000)⟩⟩, .regular ⟨.polynomial 60,[37, 122, 16],⟨areaIndex (1,5,8),true,(83619/250000)⟩⟩,
   .support 61 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [6, 34] ⟨areaIndex (0,1,3),true,(188399/1000000)⟩, .support 37 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 34] ⟨areaIndex (0,1,9),true,(166131/1000000)⟩,
   .support 38 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [8, 43] ⟨areaIndex (0,1,4),true,(187797/1000000)⟩, .regular ⟨.polynomial 40,[27],⟨areaIndex (2,3,4),false,(696841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[40, 127, 137, 24, 108, 90],⟨areaIndex (0,5,7),false,(50543/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,2, true⟩,[41, 128, 138, 25, 111, 12],⟨areaIndex (1,2,7),false,(80421/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(80421/200000)⟩, ⟨areaIndex (0,5,7),false,(50543/125000)⟩, ⟨areaIndex (2,3,4),false,(696841/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(187797/1000000)⟩, ⟨areaIndex (0,1,9),true,(166131/1000000)⟩, ⟨areaIndex (0,1,3),true,(188399/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(83619/250000)⟩, ⟨areaIndex (1,4,8),true,(286513/1000000)⟩, ⟨areaIndex (0,8,9),true,(8209/25000)⟩,
   ⟨areaIndex (0,3,8),true,(290333/1000000)⟩, ⟨areaIndex (0,4,5),false,(244571/500000)⟩, ⟨areaIndex (0,2,4),true,(60743/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[42, 129, 139, 26, 147, 136, 82],⟨areaIndex (3,4,7),true,(65951/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 130, 140, 27, 37, 136, 119],⟨areaIndex (3,5,7),true,(323749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[44, 131, 141, 28, 11, 17],⟨areaIndex (3,7,8),true,(107401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[45, 132, 142, 29, 46, 10],⟨areaIndex (4,7,8),true,(101947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[46, 133, 143, 30, 145, 39, 117],⟨areaIndex (4,7,9),true,(161539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[47, 134, 144, 31, 23, 11],⟨areaIndex (5,7,8),true,(12229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[48, 135, 145, 32, 14, 54],⟨areaIndex (7,8,9),true,(7563/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[111, 89, 50, 16, 161, 36, 39],⟨areaIndex (1,2,8),true,(172339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[112, 90, 51, 17, 12, 35, 43],⟨areaIndex (1,8,9),true,(80503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[113, 91, 52, 18, 19, 63],⟨areaIndex (4,5,8),false,(260711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[113, 128, 28, 19, 13, 110, 143],⟨areaIndex (1,4,8),false,(397617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[114, 129, 29, 20, 162, 110],⟨areaIndex (1,5,8),false,(273169/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(273169/500000)⟩, ⟨areaIndex (1,4,8),false,(397617/1000000)⟩, ⟨areaIndex (4,5,8),false,(260711/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(80503/250000)⟩, ⟨areaIndex (1,2,8),true,(172339/1000000)⟩, ⟨areaIndex (7,8,9),true,(7563/62500)⟩,
   ⟨areaIndex (5,7,8),true,(12229/100000)⟩, ⟨areaIndex (4,7,9),true,(161539/500000)⟩, ⟨areaIndex (4,7,8),true,(101947/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(107401/1000000)⟩, ⟨areaIndex (3,5,7),true,(323749/1000000)⟩, ⟨areaIndex (3,4,7),true,(65951/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[115, 130, 30, 21, 161, 140],⟨areaIndex (2,3,8),true,(257477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[116, 131, 31, 22, 24, 15, 43],⟨areaIndex (2,4,8),false,(60109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[117, 132, 32, 23, 162, 69],⟨areaIndex (2,5,8),false,(484049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[117, 10, 35, 36, 169, 47, 152],⟨areaIndex (1,2,7),true,(7601/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[116, 15, 148, 33, 151, 149],⟨areaIndex (1,5,7),true,(1263/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[115, 130, 8, 24, 128, 125],⟨areaIndex (0,1,8),false,(486949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[116, 131, 9, 25, 23, 122, 46],⟨areaIndex (0,3,8),false,(398267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[117, 132, 10, 26, 23, 121],⟨areaIndex (0,8,9),false,(118431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[118, 133, 11, 27, 120, 47],⟨areaIndex (1,3,8),false,(439537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[119, 134, 12, 28, 122, 23, 148],⟨areaIndex (2,3,8),false,(216581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[120, 135, 13, 29, 158, 141],⟨areaIndex (3,4,8),true,(105607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 17, 152, 6, 52, 151, 10],⟨areaIndex (2,3,7),true,(243141/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(243141/1000000)⟩, ⟨areaIndex (3,4,8),true,(105607/1000000)⟩, ⟨areaIndex (2,3,8),false,(216581/500000)⟩,
   ⟨areaIndex (1,3,8),false,(439537/1000000)⟩, ⟨areaIndex (0,8,9),false,(118431/250000)⟩, ⟨areaIndex (0,3,8),false,(398267/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(486949/1000000)⟩, ⟨areaIndex (1,5,7),true,(1263/10000)⟩, ⟨areaIndex (1,2,7),true,(7601/62500)⟩,
   ⟨areaIndex (2,5,8),false,(484049/1000000)⟩, ⟨areaIndex (2,4,8),false,(60109/250000)⟩, ⟨areaIndex (2,3,8),true,(257477/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[79, 22, 147, 0, 79],⟨areaIndex (2,3,7),false,(490251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 19, 39, 148, 179, 176, 37],⟨areaIndex (0,1,7),true,(67911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[11, 20, 40, 149, 12, 16],⟨areaIndex (4,7,8),false,(205499/1000000)⟩⟩, .regular ⟨.polynomial 0,[166, 23],⟨areaIndex (0,3,4),true,(701797/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[167, 22],⟨areaIndex (0,3,5),true,(36107/50000)⟩⟩, .regular ⟨.polynomial 62,[168, 25],⟨areaIndex (0,4,9),true,(701797/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[159, 27],⟨areaIndex (1,3,4),true,(707251/1000000)⟩⟩, .regular ⟨.polynomial 42,[160, 24],⟨areaIndex (1,4,9),true,(360429/500000)⟩⟩,
   .regular ⟨.polynomial 64,[46, 29],⟨areaIndex (2,3,5),true,(71371/100000)⟩⟩, .regular ⟨.polynomial 43,[7, 172, 162],⟨areaIndex (0,1,8),true,(160911/500000)⟩⟩,
   .regular ⟨.polynomial 1,[138, 43, 11],⟨areaIndex (0,4,8),false,(212101/500000)⟩⟩, .regular ⟨.polynomial 44,[180, 174, 32],⟨areaIndex (0,3,8),true,(293401/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(293401/1000000)⟩, ⟨areaIndex (0,4,8),false,(212101/500000)⟩, ⟨areaIndex (0,1,8),true,(160911/500000)⟩,
   ⟨areaIndex (2,3,5),true,(71371/100000)⟩, ⟨areaIndex (1,4,9),true,(360429/500000)⟩, ⟨areaIndex (1,3,4),true,(707251/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(701797/1000000)⟩, ⟨areaIndex (0,3,5),true,(36107/50000)⟩, ⟨areaIndex (0,3,4),true,(701797/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(205499/1000000)⟩, ⟨areaIndex (0,1,7),true,(67911/500000)⟩, ⟨areaIndex (2,3,7),false,(490251/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 65,[175, 56, 29],⟨areaIndex (0,8,9),true,(83363/250000)⟩⟩, .regular ⟨.polynomial 45,[21, 169, 162],⟨areaIndex (1,2,4),true,(9613/31250)⟩⟩,
   .regular ⟨.polynomial 66,[170, 167, 34],⟨areaIndex (1,4,8),true,(287947/1000000)⟩⟩, .regular ⟨.polynomial 46,[22, 168, 33],⟨areaIndex (1,5,8),true,(34159/100000)⟩⟩,
   .regular ⟨.polynomial 67,[27, 164, 17],⟨areaIndex (2,3,4),true,(114021/250000)⟩⟩, .regular ⟨.polynomial 68,[164, 55, 35],⟨areaIndex (2,5,8),true,(314749/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 69, 179, 11, 140],⟨areaIndex (1,2,3),true,(113273/1000000)⟩⟩, .regular ⟨.polynomial 8,[192, 162, 15, 170, 45],⟨areaIndex (0,3,9),true,(128609/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 163, 13, 171, 46],⟨areaIndex (1,3,9),true,(54753/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 158, 6, 164, 143],⟨areaIndex (3,4,8),true,(26797/250000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 175, 185, 178, 19],⟨areaIndex (0,1,7),true,(146881/1000000)⟩⟩, .regular ⟨.polynomial 69,[172, 45, 170, 46, 22],⟨areaIndex (4,5,7),true,(1937/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(1937/15625)⟩, ⟨areaIndex (0,1,7),true,(146881/1000000)⟩, ⟨areaIndex (3,4,8),true,(26797/250000)⟩,
   ⟨areaIndex (1,3,9),true,(54753/500000)⟩, ⟨areaIndex (0,3,9),true,(128609/1000000)⟩, ⟨areaIndex (1,2,3),true,(113273/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(314749/1000000)⟩, ⟨areaIndex (2,3,4),true,(114021/250000)⟩, ⟨areaIndex (1,5,8),true,(34159/100000)⟩,
   ⟨areaIndex (1,4,8),true,(287947/1000000)⟩, ⟨areaIndex (1,2,4),true,(9613/31250)⟩, ⟨areaIndex (0,8,9),true,(83363/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 70,[14, 2, 12, 9, 27],⟨areaIndex (0,4,8),true,(67673/250000)⟩⟩, .regular ⟨.polynomial 70,[15, 3, 13, 10, 14],⟨areaIndex (1,3,8),true,(140239/500000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 179, 189, 0, 32],⟨areaIndex (3,7,8),true,(54801/500000)⟩⟩, .regular ⟨.polynomial 51,[2, 180, 190, 12, 33],⟨areaIndex (4,7,8),true,(106691/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[70, 181, 191, 12, 34],⟨areaIndex (5,7,8),true,(123703/1000000)⟩⟩, .regular ⟨.polynomial 53,[192, 44, 16, 182, 35],⟨areaIndex (7,8,9),true,(125183/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 167, 5, 170, 34],⟨areaIndex (3,4,8),true,(5537/50000)⟩⟩, .regular ⟨.polynomial 72,[188, 200, 7, 60, 187, 26, 159],⟨areaIndex (1,5,7),true,(26093/200000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 12, 169, 61, 24, 20, 160],⟨areaIndex (1,8,9),true,(811/2500)⟩⟩, .regular ⟨.polynomial 18,[26, 196, 2, 10, 18, 202, 36],⟨areaIndex (0,4,7),true,(30947/125000)⟩⟩,
   .regular ⟨.polynomial 19,[177, 11, 26, 203, 13, 0, 158],⟨areaIndex (0,7,9),true,(25491/200000)⟩⟩, .regular ⟨.polynomial 74,[26, 198, 177, 75, 17, 204, 60],⟨areaIndex (2,3,8),true,(136833/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(136833/500000)⟩, ⟨areaIndex (0,7,9),true,(25491/200000)⟩, ⟨areaIndex (0,4,7),true,(30947/125000)⟩,
   ⟨areaIndex (1,8,9),true,(811/2500)⟩, ⟨areaIndex (1,5,7),true,(26093/200000)⟩, ⟨areaIndex (3,4,8),true,(5537/50000)⟩,
   ⟨areaIndex (7,8,9),true,(125183/1000000)⟩, ⟨areaIndex (5,7,8),true,(123703/1000000)⟩, ⟨areaIndex (4,7,8),true,(106691/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(54801/500000)⟩, ⟨areaIndex (1,3,8),true,(140239/500000)⟩, ⟨areaIndex (0,4,8),true,(67673/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 74,[27, 199, 178, 76, 18, 205, 38],⟨areaIndex (0,5,7),true,(255459/1000000)⟩⟩, .regular ⟨.polynomial 24,[32, 22, 179, 64, 25, 194, 161],⟨areaIndex (0,5,8),true,(327963/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[34, 191, 7, 15, 26, 194, 27],⟨areaIndex (1,3,7),true,(128263/500000)⟩⟩, .regular ⟨.polynomial 26,[211, 192, 186, 29, 2, 55, 51],⟨areaIndex (0,2,7),true,(89011/500000)⟩⟩,
   .regular ⟨.polynomial 75,[39, 52, 31, 193, 187, 14, 62],⟨areaIndex (1,2,8),false,(541727/1000000)⟩⟩, .regular ⟨.polynomial 75,[32, 194, 63, 57, 188, 15, 53],⟨areaIndex (2,3,7),true,(271359/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[71, 179, 30, 34, 32, 185, 168],⟨areaIndex (1,3,8),true,(295221/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 15, 26, 196, 29, 16, 167],⟨areaIndex (2,7,8),true,(10429/100000)⟩⟩,
   .regular ⟨.polynomial 76,[34, 49, 1],⟨areaIndex (0,1,3),true,(27347/125000)⟩⟩, .regular ⟨.polynomial 77,[35, 7, 57],⟨areaIndex (0,1,5),true,(103447/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 209, 199],⟨areaIndex (0,1,8),true,(332881/1000000)⟩⟩, .regular ⟨.polynomial 78,[0, 51, 14],⟨areaIndex (0,1,9),true,(183557/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(183557/1000000)⟩, ⟨areaIndex (0,1,8),true,(332881/1000000)⟩, ⟨areaIndex (0,1,5),true,(103447/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(27347/125000)⟩, ⟨areaIndex (2,7,8),true,(10429/100000)⟩, ⟨areaIndex (1,3,8),true,(295221/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(271359/1000000)⟩, ⟨areaIndex (1,2,8),false,(541727/1000000)⟩, ⟨areaIndex (0,2,7),true,(89011/500000)⟩,
   ⟨areaIndex (1,3,7),true,(128263/500000)⟩, ⟨areaIndex (0,5,8),true,(327963/1000000)⟩, ⟨areaIndex (0,5,7),true,(255459/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 56,[8, 14, 197],⟨areaIndex (0,2,4),true,(259299/500000)⟩⟩, .regular ⟨.polynomial 79,[9, 212, 5],⟨areaIndex (0,2,8),true,(23457/62500)⟩⟩,
   .regular ⟨.polynomial 80,[178, 219, 16],⟨areaIndex (3,4,7),false,(239783/500000)⟩⟩, .regular ⟨.polynomial 81,[178, 39, 193],⟨areaIndex (0,5,8),false,(490741/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[221, 215, 25],⟨areaIndex (0,3,8),true,(147801/500000)⟩⟩, .regular ⟨.polynomial 82,[28, 1, 67],⟨areaIndex (0,4,5),false,(12019/25000)⟩⟩,
   .regular ⟨.polynomial 33,[217, 19, 24],⟨areaIndex (0,8,9),true,(172819/500000)⟩⟩, .regular ⟨.polynomial 83,[79, 16, 54],⟨areaIndex (1,2,3),false,(63583/100000)⟩⟩,
   .regular ⟨.polynomial 84,[13, 40, 198],⟨areaIndex (1,3,5),true,(729811/1000000)⟩⟩, .regular ⟨.polynomial 85,[42, 69, 71],⟨areaIndex (1,4,5),false,(259551/500000)⟩⟩,
   .regular ⟨.polynomial 59,[214, 211, 30],⟨areaIndex (1,4,8),true,(292691/1000000)⟩⟩, .regular ⟨.polynomial 60,[27, 212, 30],⟨areaIndex (1,5,8),true,(10849/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(10849/31250)⟩, ⟨areaIndex (1,4,8),true,(292691/1000000)⟩, ⟨areaIndex (1,4,5),false,(259551/500000)⟩,
   ⟨areaIndex (1,3,5),true,(729811/1000000)⟩, ⟨areaIndex (1,2,3),false,(63583/100000)⟩, ⟨areaIndex (0,8,9),true,(172819/500000)⟩,
   ⟨areaIndex (0,4,5),false,(12019/25000)⟩, ⟨areaIndex (0,3,8),true,(147801/500000)⟩, ⟨areaIndex (0,5,8),false,(490741/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(239783/500000)⟩, ⟨areaIndex (0,2,8),true,(23457/62500)⟩, ⟨areaIndex (0,2,4),true,(259299/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[24, 208, 29],⟨areaIndex (2,3,4),true,(238703/500000)⟩⟩, .regular ⟨.polynomial 36,[210, 208, 37],⟨areaIndex (2,4,5),true,(19373/62500)⟩⟩,
   .support 86 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [25, 196] ⟨areaIndex (1,5,7),true,(135029/1000000)⟩, .support 38 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [16, 76] ⟨areaIndex (0,1,4),true,(203497/1000000)⟩,
   .regular ⟨.polynomial 87,[10],⟨areaIndex (0,1,5),false,(12019/25000)⟩⟩, .regular ⟨.polynomial 39,[56],⟨areaIndex (3,4,5),false,(28629/100000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,4,5),false,(261297/500000)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,4),false,(43127/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[74, 221, 231, 45, 3, 16],⟨areaIndex (0,5,7),false,(395111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,2, true⟩,[75, 222, 232, 46, 205, 28],⟨areaIndex (1,2,7),false,(74971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[76, 223, 233, 47, 20, 86],⟨areaIndex (2,7,8),true,(104593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[77, 224, 234, 48, 67, 64, 40],⟨areaIndex (3,4,7),true,(337547/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(337547/1000000)⟩, ⟨areaIndex (2,7,8),true,(104593/1000000)⟩, ⟨areaIndex (1,2,7),false,(74971/200000)⟩,
   ⟨areaIndex (0,5,7),false,(395111/1000000)⟩, ⟨areaIndex (2,3,4),false,(43127/62500)⟩, ⟨areaIndex (2,4,5),false,(261297/500000)⟩,
   ⟨areaIndex (3,4,5),false,(28629/100000)⟩, ⟨areaIndex (0,1,5),false,(12019/25000)⟩, ⟨areaIndex (0,1,4),true,(203497/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(135029/1000000)⟩, ⟨areaIndex (2,4,5),true,(19373/62500)⟩, ⟨areaIndex (2,3,4),true,(238703/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[78, 225, 235, 49, 67, 15, 214],⟨areaIndex (3,5,7),true,(334777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[79, 226, 236, 50, 20, 30],⟨areaIndex (3,7,8),true,(56419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[80, 227, 237, 51, 49, 15],⟨areaIndex (4,7,8),true,(107597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[81, 228, 238, 52, 69, 67, 212],⟨areaIndex (4,7,9),true,(164591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[82, 229, 239, 53, 38, 16],⟨areaIndex (5,7,8),true,(128939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[83, 230, 240, 54, 22, 44],⟨areaIndex (7,8,9),true,(127967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[206, 47, 53, 25, 206],⟨areaIndex (0,4,8),false,(2069/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[207, 48, 54, 26, 31, 58, 71],⟨areaIndex (1,8,9),true,(339853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[208, 49, 55, 27, 26, 14],⟨areaIndex (4,5,8),false,(48659/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[208, 223, 43, 28, 17, 205, 238],⟨areaIndex (1,4,8),false,(194903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[209, 224, 44, 29, 36, 205],⟨areaIndex (1,5,8),false,(16853/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[210, 225, 45, 30, 34, 15, 21],⟨areaIndex (2,4,8),false,(2811/12500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(2811/12500)⟩, ⟨areaIndex (1,5,8),false,(16853/31250)⟩, ⟨areaIndex (1,4,8),false,(194903/500000)⟩,
   ⟨areaIndex (4,5,8),false,(48659/200000)⟩, ⟨areaIndex (1,8,9),true,(339853/1000000)⟩, ⟨areaIndex (0,4,8),false,(2069/5000)⟩,
   ⟨areaIndex (7,8,9),true,(127967/1000000)⟩, ⟨areaIndex (5,7,8),true,(128939/1000000)⟩, ⟨areaIndex (4,7,9),true,(164591/500000)⟩,
   ⟨areaIndex (4,7,8),true,(107597/1000000)⟩, ⟨areaIndex (3,7,8),true,(56419/500000)⟩, ⟨areaIndex (3,5,7),true,(334777/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[211, 226, 46, 31, 256, 163],⟨areaIndex (2,5,8),false,(478601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[211, 9, 50, 51, 263, 71, 246],⟨areaIndex (1,2,7),true,(24837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[212, 223, 31, 61, 264, 72, 247],⟨areaIndex (1,2,8),true,(177569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[5, 12, 240, 243, 5],⟨areaIndex (1,4,7),false,(189209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[6, 13, 241, 244, 30, 7],⟨areaIndex (4,5,7),false,(329453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[211, 226, 9, 30, 224, 221],⟨areaIndex (0,1,8),false,(486771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[212, 227, 10, 31, 42, 216],⟨areaIndex (0,8,9),false,(465571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[213, 228, 11, 32, 215, 70],⟨areaIndex (1,3,8),false,(215459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[214, 229, 12, 33, 36, 24, 243],⟨areaIndex (2,3,8),false,(418767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[172, 20, 240, 51, 172],⟨areaIndex (2,3,7),false,(479223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[9, 17, 23, 241, 10, 13],⟨areaIndex (4,7,8),false,(95529/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[44, 20, 21, 64, 29, 6],⟨areaIndex (4,5,8),false,(60563/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(60563/250000)⟩, ⟨areaIndex (4,7,8),false,(95529/500000)⟩, ⟨areaIndex (2,3,7),false,(479223/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(418767/1000000)⟩, ⟨areaIndex (1,3,8),false,(215459/500000)⟩, ⟨areaIndex (0,8,9),false,(465571/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(486771/1000000)⟩, ⟨areaIndex (4,5,7),false,(329453/1000000)⟩, ⟨areaIndex (1,4,7),false,(189209/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(177569/1000000)⟩, ⟨areaIndex (1,2,7),true,(24837/200000)⟩, ⟨areaIndex (2,5,8),false,(478601/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[259, 21],⟨areaIndex (0,3,4),true,(707447/1000000)⟩⟩, .regular ⟨.polynomial 41,[260, 20],⟨areaIndex (0,3,5),true,(728789/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[251, 24],⟨areaIndex (1,3,4),true,(44543/62500)⟩⟩, .regular ⟨.polynomial 42,[252, 21],⟨areaIndex (1,4,9),true,(727817/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[29, 26],⟨areaIndex (2,3,5),true,(724281/1000000)⟩⟩, .regular ⟨.polynomial 44,[270, 264, 27],⟨areaIndex (0,3,8),true,(149419/500000)⟩⟩,
   .regular ⟨.polynomial 65,[265, 67, 24],⟨areaIndex (0,8,9),true,(174211/500000)⟩⟩, .regular ⟨.polynomial 45,[17, 259, 252],⟨areaIndex (1,2,4),true,(62037/200000)⟩⟩,
   .regular ⟨.polynomial 66,[260, 257, 29],⟨areaIndex (1,4,8),true,(293597/1000000)⟩⟩, .regular ⟨.polynomial 46,[42, 258, 28],⟨areaIndex (1,5,8),true,(44621/125000)⟩⟩,
   .regular ⟨.polynomial 68,[253, 35, 29],⟨areaIndex (2,5,8),true,(81633/250000)⟩⟩, .regular ⟨.polynomial 6,[3, 86, 268, 8, 229],⟨areaIndex (1,2,3),true,(58049/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(58049/500000)⟩, ⟨areaIndex (2,5,8),true,(81633/250000)⟩, ⟨areaIndex (1,5,8),true,(44621/125000)⟩,
   ⟨areaIndex (1,4,8),true,(293597/1000000)⟩, ⟨areaIndex (1,2,4),true,(62037/200000)⟩, ⟨areaIndex (0,8,9),true,(174211/500000)⟩,
   ⟨areaIndex (0,3,8),true,(149419/500000)⟩, ⟨areaIndex (2,3,5),true,(724281/1000000)⟩, ⟨areaIndex (1,4,9),true,(727817/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(44543/62500)⟩, ⟨areaIndex (0,3,5),true,(728789/1000000)⟩, ⟨areaIndex (0,3,4),true,(707447/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 48,[0, 251, 9, 259, 40],⟨areaIndex (1,3,9),true,(1117/10000)⟩⟩, .regular ⟨.polynomial 14,[75, 262, 272, 265, 14],⟨areaIndex (0,1,7),true,(165779/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[259, 37, 257, 38, 16],⟨areaIndex (4,5,7),true,(130473/1000000)⟩⟩, .regular ⟨.polynomial 70,[64, 80, 9, 6, 19],⟨areaIndex (0,4,8),true,(4518/15625)⟩⟩,
   .regular ⟨.polynomial 70,[65, 81, 10, 7, 33],⟨areaIndex (1,3,8),true,(150557/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 266, 276, 0, 23],⟨areaIndex (3,7,8),true,(114623/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 267, 277, 9, 24],⟨areaIndex (4,7,8),true,(111337/1000000)⟩⟩, .regular ⟨.polynomial 52,[77, 268, 278, 9, 25],⟨areaIndex (5,7,8),true,(130859/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[279, 36, 13, 269, 26],⟨areaIndex (7,8,9),true,(65749/500000)⟩⟩, .regular ⟨.polynomial 71,[15, 254, 5, 257, 26],⟨areaIndex (3,4,8),true,(117453/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[275, 287, 7, 73, 274, 20, 246],⟨areaIndex (1,5,7),true,(68773/500000)⟩⟩, .regular ⟨.polynomial 18,[20, 282, 1, 9, 14, 288, 27],⟨areaIndex (0,4,7),true,(6559/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(6559/25000)⟩, ⟨areaIndex (1,5,7),true,(68773/500000)⟩, ⟨areaIndex (3,4,8),true,(117453/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(65749/500000)⟩, ⟨areaIndex (5,7,8),true,(130859/1000000)⟩, ⟨areaIndex (4,7,8),true,(111337/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(114623/1000000)⟩, ⟨areaIndex (1,3,8),true,(150557/500000)⟩, ⟨areaIndex (0,4,8),true,(4518/15625)⟩,
   ⟨areaIndex (4,5,7),true,(130473/1000000)⟩, ⟨areaIndex (0,1,7),true,(165779/1000000)⟩, ⟨areaIndex (1,3,9),true,(1117/10000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 88,[260, 10, 40, 289, 11, 283, 28],⟨areaIndex (0,7,9),true,(133231/1000000)⟩⟩, .regular ⟨.polynomial 74,[20, 284, 263, 81, 14, 290, 52],⟨areaIndex (2,3,8),true,(289239/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[21, 285, 264, 82, 15, 291, 29],⟨areaIndex (0,5,7),true,(2729/10000)⟩⟩, .regular ⟨.polynomial 24,[25, 18, 265, 59, 21, 280, 247],⟨areaIndex (0,5,8),true,(8449/25000)⟩⟩,
   .regular ⟨.polynomial 25,[27, 277, 6, 14, 22, 280, 45],⟨areaIndex (1,3,7),true,(273213/1000000)⟩⟩, .regular ⟨.polynomial 26,[297, 278, 272, 78, 2, 38, 42],⟨areaIndex (0,2,7),true,(95237/500000)⟩⟩,
   .regular ⟨.polynomial 89,[64, 12, 273, 8, 275, 268, 33],⟨areaIndex (4,5,7),true,(6579/50000)⟩⟩, .regular ⟨.polynomial 27,[82, 264, 25, 27, 80, 270, 253],⟨areaIndex (1,3,8),true,(306453/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 13, 67, 281, 24, 14, 252],⟨areaIndex (2,7,8),true,(109803/1000000)⟩⟩, .regular ⟨.polynomial 90,[19, 9, 41],⟨areaIndex (0,1,4),true,(23893/100000)⟩⟩,
   .regular ⟨.polynomial 77,[83, 6, 47],⟨areaIndex (0,1,5),true,(26309/200000)⟩⟩, .regular ⟨.polynomial 30,[21, 294, 284],⟨areaIndex (0,1,8),true,(351779/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(351779/1000000)⟩, ⟨areaIndex (0,1,5),true,(26309/200000)⟩, ⟨areaIndex (0,1,4),true,(23893/100000)⟩,
   ⟨areaIndex (2,7,8),true,(109803/1000000)⟩, ⟨areaIndex (1,3,8),true,(306453/1000000)⟩, ⟨areaIndex (4,5,7),true,(6579/50000)⟩,
   ⟨areaIndex (0,2,7),true,(95237/500000)⟩, ⟨areaIndex (1,3,7),true,(273213/1000000)⟩, ⟨areaIndex (0,5,8),true,(8449/25000)⟩,
   ⟨areaIndex (0,5,7),true,(2729/10000)⟩, ⟨areaIndex (2,3,8),true,(289239/1000000)⟩, ⟨areaIndex (0,7,9),true,(133231/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 78,[0, 41, 52],⟨areaIndex (0,1,9),true,(226061/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 13, 282],⟨areaIndex (0,2,4),true,(272917/500000)⟩⟩,
   .regular ⟨.polynomial 81,[32, 10, 276],⟨areaIndex (0,3,5),true,(364899/500000)⟩⟩, .regular ⟨.polynomial 81,[262, 33, 277],⟨areaIndex (0,5,8),false,(60663/125000)⟩⟩,
   .regular ⟨.polynomial 58,[305, 299, 22],⟨areaIndex (0,3,8),true,(300623/1000000)⟩⟩, .regular ⟨.polynomial 82,[25, 1, 41],⟨areaIndex (0,4,5),false,(109601/250000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 35, 275],⟨areaIndex (0,4,9),true,(365287/500000)⟩⟩, .regular ⟨.polynomial 33,[302, 18, 22],⟨areaIndex (0,8,9),true,(357729/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[70, 15, 46],⟨areaIndex (1,2,3),false,(116173/200000)⟩⟩, .regular ⟨.polynomial 59,[297, 294, 26],⟨areaIndex (1,4,8),true,(297337/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[0, 62, 279],⟨areaIndex (1,4,9),true,(73019/100000)⟩⟩, .regular ⟨.polynomial 60,[24, 296, 27],⟨areaIndex (1,5,8),true,(72281/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(72281/200000)⟩, ⟨areaIndex (1,4,9),true,(73019/100000)⟩, ⟨areaIndex (1,4,8),true,(297337/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(116173/200000)⟩, ⟨areaIndex (0,8,9),true,(357729/1000000)⟩, ⟨areaIndex (0,4,9),true,(365287/500000)⟩,
   ⟨areaIndex (0,4,5),false,(109601/250000)⟩, ⟨areaIndex (0,3,8),true,(300623/1000000)⟩, ⟨areaIndex (0,5,8),false,(60663/125000)⟩,
   ⟨areaIndex (0,3,5),true,(364899/500000)⟩, ⟨areaIndex (0,2,4),true,(272917/500000)⟩, ⟨areaIndex (0,1,9),true,(226061/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[22, 292, 26],⟨areaIndex (2,3,4),true,(124923/250000)⟩⟩, .regular ⟨.polynomial 36,[294, 292, 18],⟨areaIndex (2,4,5),true,(15879/50000)⟩⟩,
   .support 92 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [42, 79] ⟨areaIndex (1,2,5),true,(9483/62500)⟩, .support 86 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [24, 82] ⟨areaIndex (1,5,7),true,(2893/20000)⟩,
   .regular ⟨.polynomial 87,[17],⟨areaIndex (0,4,5),true,(26309/200000)⟩⟩, .regular ⟨.polynomial 39,[48],⟨areaIndex (3,4,5),false,(275719/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (2,3,4),false,(34121/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[61, 304, 314, 41, 323, 4, 66],⟨areaIndex (2,5,7),false,(218857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[62, 305, 315, 42, 15, 24],⟨areaIndex (3,7,8),true,(7249/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[63, 306, 316, 43, 41, 11],⟨areaIndex (4,7,8),true,(112051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[64, 307, 317, 44, 15, 11, 291],⟨areaIndex (4,7,9),true,(336549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[65, 308, 318, 45, 31, 11],⟨areaIndex (5,7,8),true,(133617/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(133617/1000000)⟩, ⟨areaIndex (4,7,9),true,(336549/1000000)⟩, ⟨areaIndex (4,7,8),true,(112051/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7249/62500)⟩, ⟨areaIndex (2,5,7),false,(218857/1000000)⟩, ⟨areaIndex (2,3,4),false,(34121/50000)⟩,
   ⟨areaIndex (3,4,5),false,(275719/1000000)⟩, ⟨areaIndex (0,4,5),true,(26309/200000)⟩, ⟨areaIndex (1,5,7),true,(2893/20000)⟩,
   ⟨areaIndex (1,2,5),true,(9483/62500)⟩, ⟨areaIndex (2,4,5),true,(15879/50000)⟩, ⟨areaIndex (2,3,4),true,(124923/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[284, 38, 44, 19, 284],⟨areaIndex (0,4,8),false,(201033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[285, 39, 45, 20, 24, 48, 14],⟨areaIndex (1,8,9),true,(70957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[286, 40, 46, 21, 20, 8],⟨areaIndex (4,5,8),false,(220351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[286, 301, 35, 22, 28, 282],⟨areaIndex (1,5,8),false,(530661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[287, 302, 36, 23, 26, 9, 14],⟨areaIndex (2,4,8),false,(209463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[288, 303, 37, 24, 333, 240],⟨areaIndex (2,5,8),false,(473409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[288, 7, 41, 42, 340, 58, 323],⟨areaIndex (1,2,7),true,(31497/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[289, 300, 23, 51, 341, 59, 324],⟨areaIndex (1,2,8),true,(7263/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[288, 46, 22, 36, 33, 29, 15],⟨areaIndex (0,5,8),true,(4273/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[287, 302, 7, 23, 300, 297],⟨areaIndex (0,1,8),false,(486637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[288, 303, 8, 24, 33, 292],⟨areaIndex (0,8,9),false,(228137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[289, 304, 9, 25, 291, 58],⟨areaIndex (1,3,8),false,(212511/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(212511/500000)⟩, ⟨areaIndex (0,8,9),false,(228137/500000)⟩, ⟨areaIndex (0,1,8),false,(486637/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4273/12500)⟩, ⟨areaIndex (1,2,8),true,(7263/40000)⟩, ⟨areaIndex (1,2,7),true,(31497/250000)⟩,
   ⟨areaIndex (2,5,8),false,(473409/1000000)⟩, ⟨areaIndex (2,4,8),false,(209463/1000000)⟩, ⟨areaIndex (1,5,8),false,(530661/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(220351/1000000)⟩, ⟨areaIndex (1,8,9),true,(70957/200000)⟩, ⟨areaIndex (0,4,8),false,(201033/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[290, 305, 10, 26, 27, 17, 319],⟨areaIndex (2,3,8),false,(404463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[9, 13, 322, 21, 9],⟨areaIndex (1,5,7),false,(76011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[8, 14, 41, 317, 9, 11],⟨areaIndex (4,7,8),false,(173991/1000000)⟩⟩, .regular ⟨.polynomial 64,[42, 18],⟨areaIndex (2,3,5),true,(732637/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 7, 314],⟨areaIndex (0,3,5),true,(735463/1000000)⟩⟩, .regular ⟨.polynomial 44,[342, 336, 20],⟨areaIndex (0,3,8),true,(9437/31250)⟩⟩,
   .regular ⟨.polynomial 45,[11, 330, 323],⟨areaIndex (1,2,4),true,(77997/250000)⟩⟩, .regular ⟨.polynomial 3,[47, 33, 57],⟨areaIndex (1,3,4),true,(721243/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[332, 329, 22],⟨areaIndex (1,4,8),true,(298051/1000000)⟩⟩, .regular ⟨.polynomial 46,[29, 330, 21],⟨areaIndex (1,5,8),true,(371267/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[325, 49, 22],⟨areaIndex (2,5,8),true,(16821/50000)⟩⟩, .regular ⟨.polynomial 93,[321, 26, 23],⟨areaIndex (3,5,7),true,(342601/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(342601/1000000)⟩, ⟨areaIndex (2,5,8),true,(16821/50000)⟩, ⟨areaIndex (1,5,8),true,(371267/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(298051/1000000)⟩, ⟨areaIndex (1,3,4),true,(721243/1000000)⟩, ⟨areaIndex (1,2,4),true,(77997/250000)⟩,
   ⟨areaIndex (0,3,8),true,(9437/31250)⟩, ⟨areaIndex (0,3,5),true,(735463/1000000)⟩, ⟨areaIndex (2,3,5),true,(732637/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(173991/1000000)⟩, ⟨areaIndex (1,5,7),false,(76011/250000)⟩, ⟨areaIndex (2,3,8),false,(404463/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 6,[5, 71, 341, 4, 302],⟨areaIndex (1,2,3),true,(118041/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 324, 5, 332, 30],⟨areaIndex (1,3,9),true,(114377/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 335, 345, 338, 11],⟨areaIndex (0,1,7),true,(189943/1000000)⟩⟩, .regular ⟨.polynomial 70,[51, 65, 9, 6, 15],⟨areaIndex (0,4,8),true,(308981/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[52, 66, 10, 7, 27],⟨areaIndex (1,3,8),true,(326623/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 338, 348, 0, 19],⟨areaIndex (3,7,8),true,(120131/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 339, 349, 9, 20],⟨areaIndex (4,7,8),true,(14501/125000)⟩⟩, .regular ⟨.polynomial 52,[22, 340, 350, 9, 21],⟨areaIndex (5,7,8),true,(3407/25000)⟩⟩,
   .regular ⟨.polynomial 71,[14, 325, 4, 328, 21],⟨areaIndex (3,4,8),true,(124529/1000000)⟩⟩, .regular ⟨.polynomial 94,[8, 352, 67, 6, 25, 358, 21],⟨areaIndex (0,2,7),true,(194821/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 353, 1, 7, 13, 359, 22],⟨areaIndex (0,4,7),true,(139343/500000)⟩⟩, .regular ⟨.polynomial 74,[19, 354, 333, 1, 12, 360, 22],⟨areaIndex (0,5,7),true,(290609/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(290609/1000000)⟩, ⟨areaIndex (0,4,7),true,(139343/500000)⟩, ⟨areaIndex (0,2,7),true,(194821/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(124529/1000000)⟩, ⟨areaIndex (5,7,8),true,(3407/25000)⟩, ⟨areaIndex (4,7,8),true,(14501/125000)⟩,
   ⟨areaIndex (3,7,8),true,(120131/1000000)⟩, ⟨areaIndex (1,3,8),true,(326623/1000000)⟩, ⟨areaIndex (0,4,8),true,(308981/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(189943/1000000)⟩, ⟨areaIndex (1,3,9),true,(114377/1000000)⟩, ⟨areaIndex (1,2,3),true,(118041/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[19, 15, 334, 62, 18, 349, 316],⟨areaIndex (0,5,8),true,(10897/31250)⟩⟩, .regular ⟨.polynomial 95,[44, 346, 332, 10, 0, 349, 36],⟨areaIndex (1,5,7),true,(77509/500000)⟩⟩,
   .regular ⟨.polynomial 26,[366, 347, 341, 62, 2, 30, 34],⟨areaIndex (0,2,7),true,(41001/200000)⟩⟩, .regular ⟨.polynomial 75,[23, 348, 15, 31, 342, 10, 35],⟨areaIndex (2,3,7),true,(60573/200000)⟩⟩,
   .regular ⟨.polynomial 89,[50, 10, 343, 7, 345, 338, 27],⟨areaIndex (4,5,7),true,(72171/500000)⟩⟩, .regular ⟨.polynomial 54,[16, 10, 52, 350, 22, 11, 321],⟨areaIndex (2,7,8),true,(28859/250000)⟩⟩,
   .regular ⟨.polynomial 96,[32, 24, 30],⟨areaIndex (0,1,3),false,(24387/40000)⟩⟩, .regular ⟨.polynomial 97,[16, 7, 29],⟨areaIndex (0,1,5),true,(44127/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 363, 353],⟨areaIndex (0,1,8),true,(375943/1000000)⟩⟩, .regular ⟨.polynomial 78,[0, 34, 43],⟨areaIndex (0,1,9),true,(137227/500000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 11, 351],⟨areaIndex (0,2,4),true,(576691/1000000)⟩⟩, .regular ⟨.polynomial 98,[8, 11, 51],⟨areaIndex (0,2,5),true,(276757/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(276757/1000000)⟩, ⟨areaIndex (0,2,4),true,(576691/1000000)⟩, ⟨areaIndex (0,1,9),true,(137227/500000)⟩,
   ⟨areaIndex (0,1,8),true,(375943/1000000)⟩, ⟨areaIndex (0,1,5),true,(44127/250000)⟩, ⟨areaIndex (0,1,3),false,(24387/40000)⟩,
   ⟨areaIndex (2,7,8),true,(28859/250000)⟩, ⟨areaIndex (4,5,7),true,(72171/500000)⟩, ⟨areaIndex (2,3,7),true,(60573/200000)⟩,
   ⟨areaIndex (0,2,7),true,(41001/200000)⟩, ⟨areaIndex (1,5,7),true,(77509/500000)⟩, ⟨areaIndex (0,5,8),true,(10897/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 81,[331, 30, 346],⟨areaIndex (0,5,8),false,(241079/500000)⟩⟩, .regular ⟨.polynomial 58,[374, 368, 19],⟨areaIndex (0,3,8),true,(306131/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[22, 1, 47],⟨areaIndex (0,4,5),false,(49191/125000)⟩⟩, .regular ⟨.polynomial 59,[363, 360, 20],⟨areaIndex (1,4,8),true,(37751/125000)⟩⟩,
   .regular ⟨.polynomial 91,[0, 50, 345],⟨areaIndex (1,4,9),true,(749793/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 362, 21],⟨areaIndex (1,5,8),true,(192149/500000)⟩⟩,
   .regular ⟨.polynomial 99,[14, 357, 30],⟨areaIndex (2,3,5),true,(369233/500000)⟩⟩, .regular ⟨.polynomial 36,[360, 358, 14],⟨areaIndex (2,4,5),true,(165171/500000)⟩⟩,
   .regular ⟨.polynomial 87,[12],⟨areaIndex (0,4,5),true,(44127/250000)⟩⟩, .regular ⟨.polynomial 87,[6],⟨areaIndex (0,1,5),false,(49191/125000)⟩⟩,
   .regular ⟨.polynomial 39,[3],⟨areaIndex (3,4,5),false,(130767/500000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (2,3,4),false,(334829/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(334829/500000)⟩, ⟨areaIndex (3,4,5),false,(130767/500000)⟩, ⟨areaIndex (0,1,5),false,(49191/125000)⟩,
   ⟨areaIndex (0,4,5),true,(44127/250000)⟩, ⟨areaIndex (2,4,5),true,(165171/500000)⟩, ⟨areaIndex (2,3,5),true,(369233/500000)⟩,
   ⟨areaIndex (1,5,8),true,(192149/500000)⟩, ⟨areaIndex (1,4,9),true,(749793/1000000)⟩, ⟨areaIndex (1,4,8),true,(37751/125000)⟩,
   ⟨areaIndex (0,4,5),false,(49191/125000)⟩, ⟨areaIndex (0,3,8),true,(306131/1000000)⟩, ⟨areaIndex (0,5,8),false,(241079/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[50, 369, 379, 33, 10, 31],⟨areaIndex (3,7,8),true,(30231/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[51, 370, 380, 34, 33, 9],⟨areaIndex (4,7,8),true,(29191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[52, 371, 381, 35, 25, 8],⟨areaIndex (5,7,8),true,(70041/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[347, 30, 35, 13, 17, 37, 10],⟨areaIndex (1,8,9),true,(187931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[348, 31, 36, 14, 13, 5],⟨areaIndex (4,5,8),false,(19691/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[348, 363, 28, 15, 22, 7],⟨areaIndex (0,1,8),false,(469597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[349, 364, 29, 16, 350, 9],⟨areaIndex (0,4,8),false,(77069/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[350, 365, 30, 17, 20, 7, 11],⟨areaIndex (2,4,8),false,(188503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[351, 366, 31, 18, 20, 303],⟨areaIndex (2,5,8),false,(23247/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[347, 362, 5, 17, 23, 351],⟨areaIndex (0,8,9),false,(111579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[348, 363, 6, 18, 350, 44],⟨areaIndex (1,3,8),false,(209453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[2, 8, 29, 374, 3, 6],⟨areaIndex (4,7,8),false,(15499/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(15499/100000)⟩, ⟨areaIndex (1,3,8),false,(209453/500000)⟩, ⟨areaIndex (0,8,9),false,(111579/250000)⟩,
   ⟨areaIndex (2,5,8),false,(23247/50000)⟩, ⟨areaIndex (2,4,8),false,(188503/1000000)⟩, ⟨areaIndex (0,4,8),false,(77069/200000)⟩,
   ⟨areaIndex (0,1,8),false,(469597/1000000)⟩, ⟨areaIndex (4,5,8),false,(19691/100000)⟩, ⟨areaIndex (1,8,9),true,(187931/500000)⟩,
   ⟨areaIndex (5,7,8),true,(70041/500000)⟩, ⟨areaIndex (4,7,8),true,(29191/250000)⟩, ⟨areaIndex (3,7,8),true,(30231/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 44,[397, 391, 11],⟨areaIndex (0,3,8),true,(76731/250000)⟩⟩, .regular ⟨.polynomial 66,[385, 382, 11],⟨areaIndex (1,4,8),true,(75691/250000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 383, 393, 386, 2],⟨areaIndex (0,1,7),true,(8921/40000)⟩⟩, .regular ⟨.polynomial 70,[30, 42, 2, 1, 4],⟨areaIndex (0,4,8),true,(166793/500000)⟩⟩,
   .regular ⟨.polynomial 70,[31, 43, 3, 2, 9],⟨areaIndex (1,3,8),true,(362639/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 386, 396, 0, 11],⟨areaIndex (3,7,8),true,(132601/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 387, 397, 4, 12],⟨areaIndex (4,7,8),true,(15753/125000)⟩⟩, .regular ⟨.polynomial 71,[6, 372, 3, 375, 9],⟨areaIndex (3,4,8),true,(16683/125000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 399, 389],⟨areaIndex (0,1,8),true,(16361/40000)⟩⟩, .regular ⟨.polynomial 58,[406, 400, 3],⟨areaIndex (0,3,8),true,(318601/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[362, 8, 2],⟨areaIndex (1,3,8),false,(204821/500000)⟩⟩, .regular ⟨.polynomial 59,[395, 392, 4],⟨areaIndex (1,4,8),true,(39003/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(39003/125000)⟩, ⟨areaIndex (1,3,8),false,(204821/500000)⟩, ⟨areaIndex (0,3,8),true,(318601/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(16361/40000)⟩, ⟨areaIndex (3,4,8),true,(16683/125000)⟩, ⟨areaIndex (4,7,8),true,(15753/125000)⟩,
   ⟨areaIndex (3,7,8),true,(132601/1000000)⟩, ⟨areaIndex (1,3,8),true,(362639/1000000)⟩, ⟨areaIndex (0,4,8),true,(166793/500000)⟩,
   ⟨areaIndex (0,1,7),true,(8921/40000)⟩, ⟨areaIndex (1,4,8),true,(75691/250000)⟩, ⟨areaIndex (0,3,8),true,(76731/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,3,4), 8,1,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,3,4),false,(205035395801/250000000000)⟩, ⟨areaIndex (3,4,8),true,(16683/125000)⟩, ⟨areaIndex (0,4,8),true,(166793/500000)⟩,
   ⟨areaIndex (0,3,8),true,(318601/1000000)⟩, ⟨areaIndex (0,1,8),true,(16361/40000)⟩, ⟨areaIndex (1,3,8),false,(204821/500000)⟩,
   ⟨areaIndex (1,4,8),true,(39003/125000)⟩]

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
  have hsub : zeroInputs.all (state29.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-402705415893379/102517697900500000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppmpStage0
