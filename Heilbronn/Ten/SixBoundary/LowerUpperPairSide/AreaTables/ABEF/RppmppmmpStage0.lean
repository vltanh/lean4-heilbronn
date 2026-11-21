module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppmmpStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(409149613/500000000)⟩, ⟨areaIndex (3,4,9),false,(335744904167/500000000000)⟩, ⟨areaIndex (2,3,5),false,(957538711/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(15754549/20000000)⟩, ⟨areaIndex (1,5,9),false,(60363172777/62500000000)⟩, ⟨areaIndex (1,4,9),false,(86346265047/100000000000)⟩,
   ⟨areaIndex (1,3,5),false,(493981133/500000000)⟩, ⟨areaIndex (1,3,4),false,(16917397833/20000000000)⟩, ⟨areaIndex (0,5,9),false,(438571/500000)⟩,
   ⟨areaIndex (0,4,9),false,(438571/500000)⟩, ⟨areaIndex (0,3,5),false,(438571/500000)⟩, ⟨areaIndex (0,3,4),false,(205035395801/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(76702688569/100000000000)⟩, ⟨areaIndex (0,2,4),false,(421463447221/500000000000)⟩, ⟨areaIndex (0,2,3),false,(2081261827/2500000000)⟩,
   ⟨areaIndex (0,1,8),false,(113970006371/200000000000)⟩, ⟨areaIndex (0,1,5),false,(48226582873/100000000000)⟩, ⟨areaIndex (0,1,3),false,(62422889743/100000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(7090769793/40000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(217264062147/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(102760526341/1000000000000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(250597852791/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(65465640749/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(13653734953/100000000000)⟩, ⟨areaIndex (0,1,3),true,(20283207247/125000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (409149613/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (335744904167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957538711/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (60363172777/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (438571/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2081261827/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (62422889743/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (217264062147/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 4 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 5 1 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 1 3 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 2 4 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 2 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 0 3 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 7 0 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 8 0 2 5 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 9 0 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 9 1 3 5 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 7 2 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 8 2 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 8 9 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,1,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,2,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,1,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,4,8) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,8) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,5) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (3,4,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,4,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,5,9) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,4,5,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 7 1 3 4 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 0 7 2 3 5 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 7 3 5 8 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 7 2 4 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 5 0 1 7 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 4 8 1 2 3 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 7 0 1 2 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 7 8 0 1 2 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,4,5)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,3,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,7,8,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,3,5,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def terms78 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms79 : SignedPoly := [((-1),[(1,2,4),(1,4,8)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,8)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms81 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation82 : Relation := .fan (0,3,8) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,3,4) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 1 8 2 3 5 7

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 4 8 0 2 3 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 4 9 0 3 7 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 8 9 2 3 4 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (0,1,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,2,3,4)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (1,5,7,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,3,5,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (3,4,8,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (3,5,7,8)

def clause93 : Clause := [(relation93.index facts true).getD []]

def terms94 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation95 : Relation := .fan (0,2,8) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (1,3,5) 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 0 7 1 2 3 4

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 2 4 0 3 5 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 4 7 1 2 3 9

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (0,1,4,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (0,2,5,7)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (0,2,5,8)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (3,4,7,8)

def clause105 : Clause := [(relation105.index facts true).getD []]

def terms106 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause106 : Clause := [(terms106.index facts).getD []]

theorem clause106_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause106).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms106 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms106,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation107 : Relation := .fan (1,3,5) 7

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 0 7 1 2 3 5

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 0 7 1 3 8 9

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (0,3,5,8)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (0,4,5,7)

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .affine (0,5,7,9)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (1,2,3,7)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 0 7 1 2 3 8

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 1 8 0 4 5 9

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 3 5 2 4 8 9

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 3 8 2 4 5 7

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .six 4 9 0 3 5 8

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .affine (0,1,5,7)

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .affine (1,4,7,8)

def clause130 : Clause := [(relation130.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130]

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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   clause78_holds S hs,
   clause79_holds S hs,
   clause80_holds S hs,
   clause81_holds S hs,
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   clause94_holds S hs,
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   clause106_holds S hs,
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 50],⟨areaIndex (4,7,8),false,(55073/250000)⟩⟩, .regular ⟨.polynomial 1,[12, 55, 29],⟨areaIndex (0,4,8),false,(224071/500000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 53, 27],⟨areaIndex (0,3,8),false,(283439/500000)⟩⟩, .regular ⟨.polynomial 2,[13, 57, 28],⟨areaIndex (0,5,8),false,(252571/500000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 43, 32],⟨areaIndex (1,3,8),false,(47387/100000)⟩⟩, .regular ⟨.polynomial 4,[62, 55, 60, 57, 2],⟨areaIndex (0,4,7),true,(16139/125000)⟩⟩,
   .regular ⟨.polynomial 5,[53, 48, 51, 50, 11],⟨areaIndex (1,2,3),true,(104797/1000000)⟩⟩, .regular ⟨.polynomial 6,[72, 35, 61, 51, 18],⟨areaIndex (1,3,8),true,(31811/125000)⟩⟩,
   .regular ⟨.polynomial 7,[68, 35, 65, 44, 11],⟨areaIndex (0,3,9),true,(174681/1000000)⟩⟩, .regular ⟨.polynomial 8,[69, 34, 63, 46, 19],⟨areaIndex (2,3,8),true,(24851/100000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 35, 64, 40, 20],⟨areaIndex (3,4,8),true,(103163/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 38, 55, 47, 14],⟨areaIndex (1,3,9),true,(119051/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(119051/1000000)⟩, ⟨areaIndex (3,4,8),true,(103163/1000000)⟩, ⟨areaIndex (2,3,8),true,(24851/100000)⟩,
   ⟨areaIndex (0,3,9),true,(174681/1000000)⟩, ⟨areaIndex (1,3,8),true,(31811/125000)⟩, ⟨areaIndex (1,2,3),true,(104797/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(16139/125000)⟩, ⟨areaIndex (1,3,8),false,(47387/100000)⟩, ⟨areaIndex (0,5,8),false,(252571/500000)⟩,
   ⟨areaIndex (0,3,8),false,(283439/500000)⟩, ⟨areaIndex (0,4,8),false,(224071/500000)⟩, ⟨areaIndex (4,7,8),false,(55073/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[76, 1, 69, 51, 19],⟨areaIndex (0,4,8),true,(245559/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 19, 76, 38, 69],⟨areaIndex (1,5,8),false,(353323/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 52, 64, 54, 13],⟨areaIndex (0,1,7),true,(11721/125000)⟩⟩, .regular ⟨.polynomial 14,[69, 34, 63, 4, 13],⟨areaIndex (3,8,9),true,(977/8000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 71, 38, 81, 56, 72, 27],⟨areaIndex (1,5,7),true,(117197/1000000)⟩⟩, .regular ⟨.polynomial 16,[58, 71, 38, 82, 56, 73, 28],⟨areaIndex (1,5,8),true,(39349/125000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 81, 57, 74, 10, 71, 25],⟨areaIndex (0,5,8),true,(135583/500000)⟩⟩, .regular ⟨.polynomial 18,[63, 69, 8, 4, 58, 74, 14],⟨areaIndex (0,4,7),true,(211371/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[63, 70, 45, 5, 2, 75, 15],⟨areaIndex (0,5,7),true,(3381/15625)⟩⟩, .regular ⟨.polynomial 20,[56, 71, 54, 8, 55, 2, 33],⟨areaIndex (4,5,7),true,(96479/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 88, 9, 15, 76, 69, 33],⟨areaIndex (1,2,8),true,(137987/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 62, 48, 87, 77, 64, 30],⟨areaIndex (0,5,8),true,(302389/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(302389/1000000)⟩, ⟨areaIndex (1,2,8),true,(137987/1000000)⟩, ⟨areaIndex (4,5,7),true,(96479/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(3381/15625)⟩, ⟨areaIndex (0,4,7),true,(211371/1000000)⟩, ⟨areaIndex (0,5,8),true,(135583/500000)⟩,
   ⟨areaIndex (1,5,8),true,(39349/125000)⟩, ⟨areaIndex (1,5,7),true,(117197/1000000)⟩, ⟨areaIndex (3,8,9),true,(977/8000)⟩,
   ⟨areaIndex (0,1,7),true,(11721/125000)⟩, ⟨areaIndex (1,5,8),false,(353323/500000)⟩, ⟨areaIndex (0,4,8),true,(245559/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[81, 62, 13, 9, 78, 64, 22],⟨areaIndex (1,3,7),true,(44701/200000)⟩⟩, .regular ⟨.polynomial 24,[49, 71, 57, 0, 61, 8, 27],⟨areaIndex (1,7,9),true,(103603/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[85, 64, 59, 88, 5, 3, 12],⟨areaIndex (0,2,7),true,(6997/62500)⟩⟩, .regular ⟨.polynomial 26,[52, 85, 3, 63, 81, 59, 37],⟨areaIndex (2,8,9),true,(26133/200000)⟩⟩,
   .regular ⟨.polynomial 27,[54, 73, 11, 64, 3, 60, 34],⟨areaIndex (2,7,9),true,(25103/250000)⟩⟩, .regular ⟨.polynomial 28,[53, 63, 61, 58, 65, 7, 31],⟨areaIndex (4,7,9),true,(368/3125)⟩⟩,
   .regular ⟨.polynomial 29,[67, 49, 62, 19, 66, 51, 30],⟨areaIndex (2,4,8),true,(15577/125000)⟩⟩, .regular ⟨.polynomial 30,[61, 81, 84, 54, 87, 51, 42],⟨areaIndex (5,7,8),true,(50447/500000)⟩⟩,
   .regular ⟨.polynomial 31,[62, 4, 67, 16, 69, 51, 35],⟨areaIndex (5,8,9),true,(28123/200000)⟩⟩, .regular ⟨.polynomial 32,[18, 83, 71],⟨areaIndex (0,1,8),true,(34971/125000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 14, 68],⟨areaIndex (0,2,4),true,(416323/1000000)⟩⟩, .regular ⟨.polynomial 34,[46, 89, 24],⟨areaIndex (0,4,8),false,(437979/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(437979/1000000)⟩, ⟨areaIndex (0,2,4),true,(416323/1000000)⟩, ⟨areaIndex (0,1,8),true,(34971/125000)⟩,
   ⟨areaIndex (5,8,9),true,(28123/200000)⟩, ⟨areaIndex (5,7,8),true,(50447/500000)⟩, ⟨areaIndex (2,4,8),true,(15577/125000)⟩,
   ⟨areaIndex (4,7,9),true,(368/3125)⟩, ⟨areaIndex (2,7,9),true,(25103/250000)⟩, ⟨areaIndex (2,8,9),true,(26133/200000)⟩,
   ⟨areaIndex (0,2,7),true,(6997/62500)⟩, ⟨areaIndex (1,7,9),true,(103603/1000000)⟩, ⟨areaIndex (1,3,7),true,(44701/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[43, 28, 25],⟨areaIndex (1,4,8),false,(488219/1000000)⟩⟩, .regular ⟨.polynomial 35,[44, 76, 26],⟨areaIndex (1,3,8),false,(463707/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[78, 12, 8],⟨areaIndex (1,4,9),true,(314363/1000000)⟩⟩, .regular ⟨.polynomial 37,[29, 8, 28],⟨areaIndex (2,3,4),true,(476289/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[74, 73, 18],⟨areaIndex (2,4,5),true,(282479/1000000)⟩⟩, .regular ⟨.polynomial 39,[74, 12, 59],⟨areaIndex (2,5,9),true,(71603/250000)⟩⟩,
   .regular ⟨.polynomial 40,[67, 26, 9],⟨areaIndex (3,5,9),true,(17787/50000)⟩⟩, .support 41 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,4),true,(117/800)⟩,
   .regular ⟨.polynomial 42,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 42,[82],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 43,[5],⟨areaIndex (2,3,4),false,(717521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[62, 85, 97, 32, 104, 91, 36],⟨areaIndex (3,4,7),true,(296013/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(296013/1000000)⟩, ⟨areaIndex (2,3,4),false,(717521/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,4),true,(117/800)⟩, ⟨areaIndex (3,5,9),true,(17787/50000)⟩,
   ⟨areaIndex (2,5,9),true,(71603/250000)⟩, ⟨areaIndex (2,4,5),true,(282479/1000000)⟩, ⟨areaIndex (2,3,4),true,(476289/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(314363/1000000)⟩, ⟨areaIndex (1,3,8),false,(463707/1000000)⟩, ⟨areaIndex (1,4,8),false,(488219/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[63, 86, 98, 33, 104, 91, 73],⟨areaIndex (3,5,7),true,(289167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[62, 83, 29, 22, 97, 21, 68],⟨areaIndex (7,8,9),true,(61483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[62, 81, 100, 23, 103, 9, 71],⟨areaIndex (4,5,7),true,(117157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[62, 3, 31, 106, 117, 44, 98],⟨areaIndex (1,2,7),true,(117131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[63, 4, 32, 107, 113, 40, 13],⟨areaIndex (1,7,9),true,(24963/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[64, 42, 40, 107, 119, 46, 100],⟨areaIndex (1,2,8),true,(79903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[65, 43, 41, 108, 119, 98],⟨areaIndex (1,3,8),true,(256499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[65, 80, 31, 109, 72, 71],⟨areaIndex (0,1,8),false,(512889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[66, 81, 32, 110, 12, 63, 97],⟨areaIndex (1,4,8),false,(415241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[67, 82, 33, 111, 120, 63],⟨areaIndex (1,5,8),false,(559103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[68, 83, 34, 112, 23, 11, 17],⟨areaIndex (2,4,8),false,(139613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[69, 84, 35, 113, 118, 14],⟨areaIndex (2,5,8),false,(61971/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(61971/125000)⟩, ⟨areaIndex (2,4,8),false,(139613/500000)⟩, ⟨areaIndex (1,5,8),false,(559103/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(415241/1000000)⟩, ⟨areaIndex (0,1,8),false,(512889/1000000)⟩, ⟨areaIndex (1,3,8),true,(256499/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(79903/500000)⟩, ⟨areaIndex (1,7,9),true,(24963/200000)⟩, ⟨areaIndex (1,2,7),true,(117131/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(117157/1000000)⟩, ⟨areaIndex (7,8,9),true,(61483/500000)⟩, ⟨areaIndex (3,5,7),true,(289167/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[70, 85, 36, 114, 118, 96, 18],⟨areaIndex (2,8,9),true,(3863/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[71, 86, 37, 115, 52, 18],⟨areaIndex (3,8,9),true,(131673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[70, 80, 111, 41, 49, 83, 81],⟨areaIndex (4,7,8),true,(4367/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[70, 15, 103, 38, 106, 104],⟨areaIndex (1,5,7),true,(61571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[71, 53, 103, 9, 129, 75],⟨areaIndex (0,3,8),false,(429813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[8, 2, 103, 105, 27, 54],⟨areaIndex (3,7,8),false,(232893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 34, 104, 2, 82, 62],⟨areaIndex (0,5,7),false,(41699/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 35, 105, 3, 60, 104, 57],⟨areaIndex (2,3,7),true,(29307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[10, 36, 106, 4, 113, 26, 7],⟨areaIndex (2,7,9),true,(138721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[73, 87, 16, 5, 108, 90, 88],⟨areaIndex (4,7,8),true,(11091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[23, 59, 39, 60, 84, 83],⟨areaIndex (0,2,8),false,(179981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[26, 22, 104, 3, 61, 11],⟨areaIndex (2,7,8),false,(130697/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(130697/500000)⟩, ⟨areaIndex (0,2,8),false,(179981/250000)⟩, ⟨areaIndex (4,7,8),true,(11091/100000)⟩,
   ⟨areaIndex (2,7,9),true,(138721/1000000)⟩, ⟨areaIndex (2,3,7),true,(29307/125000)⟩, ⟨areaIndex (0,5,7),false,(41699/100000)⟩,
   ⟨areaIndex (3,7,8),false,(232893/1000000)⟩, ⟨areaIndex (0,3,8),false,(429813/1000000)⟩, ⟨areaIndex (1,5,7),true,(61571/500000)⟩,
   ⟨areaIndex (4,7,8),true,(4367/40000)⟩, ⟨areaIndex (3,8,9),true,(131673/1000000)⟩, ⟨areaIndex (2,8,9),true,(3863/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 40, 103, 105, 138, 135, 38],⟨areaIndex (0,1,7),true,(25607/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[74, 92, 11, 62, 110, 32, 31],⟨areaIndex (2,5,8),true,(170039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[75, 93, 12, 63, 6, 108, 5],⟨areaIndex (2,7,8),true,(23923/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[76, 94, 13, 64, 26, 24, 93],⟨areaIndex (5,7,8),true,(24981/200000)⟩⟩,
   .regular ⟨.polynomial 0,[126, 6],⟨areaIndex (0,3,4),true,(17769/25000)⟩⟩, .regular ⟨.polynomial 44,[127, 1],⟨areaIndex (0,3,5),true,(144951/200000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 101],⟨areaIndex (2,3,5),true,(143893/200000)⟩⟩, .regular ⟨.polynomial 46,[6, 129, 117],⟨areaIndex (0,1,8),true,(62807/200000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 120, 114],⟨areaIndex (1,2,4),true,(303131/1000000)⟩⟩, .regular ⟨.polynomial 48,[121, 119, 11],⟨areaIndex (1,4,8),true,(29691/100000)⟩⟩,
   .regular ⟨.polynomial 49,[122, 29, 52],⟨areaIndex (1,4,9),true,(13423/40000)⟩⟩, .regular ⟨.polynomial 50,[25, 121, 7],⟨areaIndex (1,5,7),false,(170599/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(170599/500000)⟩, ⟨areaIndex (1,4,9),true,(13423/40000)⟩, ⟨areaIndex (1,4,8),true,(29691/100000)⟩,
   ⟨areaIndex (1,2,4),true,(303131/1000000)⟩, ⟨areaIndex (0,1,8),true,(62807/200000)⟩, ⟨areaIndex (2,3,5),true,(143893/200000)⟩,
   ⟨areaIndex (0,3,5),true,(144951/200000)⟩, ⟨areaIndex (0,3,4),true,(17769/25000)⟩, ⟨areaIndex (5,7,8),true,(24981/200000)⟩,
   ⟨areaIndex (2,7,8),true,(23923/200000)⟩, ⟨areaIndex (2,5,8),true,(170039/500000)⟩, ⟨areaIndex (0,1,7),true,(25607/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[39, 10, 109],⟨areaIndex (2,3,8),false,(236961/500000)⟩⟩, .regular ⟨.polynomial 52,[119, 118, 34],⟨areaIndex (2,4,5),true,(303157/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[119, 17, 104],⟨areaIndex (2,5,9),true,(324721/1000000)⟩⟩, .regular ⟨.polynomial 54,[76, 110, 17],⟨areaIndex (3,4,7),true,(307073/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[77, 26, 107],⟨areaIndex (3,4,9),true,(81959/250000)⟩⟩, .regular ⟨.polynomial 56,[114, 112, 13],⟨areaIndex (3,5,7),true,(62181/200000)⟩⟩,
   .regular ⟨.polynomial 57,[115, 28, 57],⟨areaIndex (3,5,9),true,(45661/125000)⟩⟩, .regular ⟨.polynomial 58,[154, 9, 11, 132, 33],⟨areaIndex (0,1,4),true,(29791/200000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 80, 137, 136, 97],⟨areaIndex (1,2,3),true,(58271/500000)⟩⟩, .regular ⟨.polynomial 59,[159, 7, 152, 12, 106],⟨areaIndex (1,2,5),true,(61783/500000)⟩⟩,
   .regular ⟨.polynomial 60,[54, 7, 130, 8, 49],⟨areaIndex (2,4,9),true,(201603/1000000)⟩⟩, .regular ⟨.polynomial 7,[155, 6, 18, 131, 48],⟨areaIndex (0,3,9),true,(26471/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(26471/125000)⟩, ⟨areaIndex (2,4,9),true,(201603/1000000)⟩, ⟨areaIndex (1,2,5),true,(61783/500000)⟩,
   ⟨areaIndex (1,2,3),true,(58271/500000)⟩, ⟨areaIndex (0,1,4),true,(29791/200000)⟩, ⟨areaIndex (3,5,9),true,(45661/125000)⟩,
   ⟨areaIndex (3,5,7),true,(62181/200000)⟩, ⟨areaIndex (3,4,9),true,(81959/250000)⟩, ⟨areaIndex (3,4,7),true,(307073/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(324721/1000000)⟩, ⟨areaIndex (2,4,5),true,(303157/1000000)⟩, ⟨areaIndex (2,3,8),false,(236961/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[19, 121, 150, 126, 106],⟨areaIndex (3,4,8),true,(5247/50000)⟩⟩, .regular ⟨.polynomial 10,[4, 8, 141, 133, 50],⟨areaIndex (1,3,9),true,(143199/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 1, 21, 16, 105],⟨areaIndex (0,4,8),true,(66991/250000)⟩⟩, .regular ⟨.polynomial 13,[79, 137, 149, 139, 98],⟨areaIndex (0,1,7),true,(25699/200000)⟩⟩,
   .regular ⟨.polynomial 61,[155, 25, 150, 32, 34],⟨areaIndex (0,2,7),true,(141389/1000000)⟩⟩, .regular ⟨.polynomial 62,[21, 4, 155, 19, 65],⟨areaIndex (1,3,8),true,(264379/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[156, 140, 152, 0, 46],⟨areaIndex (3,7,8),true,(3079/31250)⟩⟩, .regular ⟨.polynomial 64,[29, 122, 42, 124, 44],⟨areaIndex (5,8,9),true,(41183/250000)⟩⟩,
   .regular ⟨.polynomial 16,[145, 158, 125, 169, 22, 26, 115],⟨areaIndex (1,5,8),true,(170541/500000)⟩⟩, .regular ⟨.polynomial 18,[149, 155, 8, 5, 23, 160, 67],⟨areaIndex (0,4,7),true,(227813/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 6, 23, 161, 8, 0, 113],⟨areaIndex (0,7,9),true,(125263/1000000)⟩⟩, .regular ⟨.polynomial 66,[28, 157, 132, 6, 33, 162, 40],⟨areaIndex (2,3,8),true,(837/3125)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(837/3125)⟩, ⟨areaIndex (0,7,9),true,(125263/1000000)⟩, ⟨areaIndex (0,4,7),true,(227813/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(170541/500000)⟩, ⟨areaIndex (5,8,9),true,(41183/250000)⟩, ⟨areaIndex (3,7,8),true,(3079/31250)⟩,
   ⟨areaIndex (1,3,8),true,(264379/1000000)⟩, ⟨areaIndex (0,2,7),true,(141389/1000000)⟩, ⟨areaIndex (0,1,7),true,(25699/200000)⟩,
   ⟨areaIndex (0,4,8),true,(66991/250000)⟩, ⟨areaIndex (1,3,9),true,(143199/1000000)⟩, ⟨areaIndex (3,4,8),true,(5247/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 66,[29, 158, 133, 7, 34, 163, 23],⟨areaIndex (0,5,7),true,(14729/62500)⟩⟩, .regular ⟨.polynomial 67,[134, 2, 5, 164, 18, 159, 42],⟨areaIndex (3,8,9),true,(29229/200000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 28, 135, 18, 164, 151, 117],⟨areaIndex (0,5,8),true,(82311/250000)⟩⟩, .regular ⟨.polynomial 23,[34, 149, 14, 11, 165, 151, 75],⟨areaIndex (1,3,7),true,(30119/125000)⟩⟩,
   .regular ⟨.polynomial 68,[131, 60, 51, 152, 17, 150, 53],⟨areaIndex (1,7,9),true,(157623/1000000)⟩⟩, .regular ⟨.polynomial 25,[172, 151, 146, 33, 4, 59, 55],⟨areaIndex (0,2,7),true,(80639/500000)⟩⟩,
   .regular ⟨.polynomial 69,[152, 173, 164, 20, 34, 147, 54],⟨areaIndex (0,1,7),true,(129097/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 149, 28, 27, 151, 64, 70],⟨areaIndex (4,7,9),true,(31881/200000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 135, 152, 34, 161, 19, 57],⟨areaIndex (1,3,9),true,(172657/1000000)⟩⟩, .regular ⟨.polynomial 29,[38, 136, 30, 20, 153, 138, 117],⟨areaIndex (2,4,8),true,(133979/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[184, 136, 163, 9, 179, 151, 34],⟨areaIndex (0,2,9),true,(28733/250000)⟩⟩, .regular ⟨.polynomial 72,[185, 69, 164, 169, 0, 157, 47],⟨areaIndex (0,1,9),true,(3679/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(3679/31250)⟩, ⟨areaIndex (0,2,9),true,(28733/250000)⟩, ⟨areaIndex (2,4,8),true,(133979/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(172657/1000000)⟩, ⟨areaIndex (4,7,9),true,(31881/200000)⟩, ⟨areaIndex (0,1,7),true,(129097/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(80639/500000)⟩, ⟨areaIndex (1,7,9),true,(157623/1000000)⟩, ⟨areaIndex (1,3,7),true,(30119/125000)⟩,
   ⟨areaIndex (0,5,8),true,(82311/250000)⟩, ⟨areaIndex (3,8,9),true,(29229/200000)⟩, ⟨areaIndex (0,5,7),true,(14729/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[150, 59, 34, 10, 41, 139, 73],⟨areaIndex (5,8,9),true,(87513/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 171, 159],⟨areaIndex (0,1,8),true,(315097/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 16, 156],⟨areaIndex (0,2,4),true,(482091/1000000)⟩⟩, .regular ⟨.polynomial 73,[46, 133, 77],⟨areaIndex (0,4,5),false,(236191/500000)⟩⟩,
   .regular ⟨.polynomial 74,[179, 174, 21],⟨areaIndex (0,3,8),true,(17783/62500)⟩⟩, .regular ⟨.polynomial 75,[175, 18, 75],⟨areaIndex (0,8,9),true,(341229/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[24, 21, 151],⟨areaIndex (1,3,5),true,(698461/1000000)⟩⟩, .regular ⟨.polynomial 36,[167, 14, 11],⟨areaIndex (1,4,9),true,(102507/250000)⟩⟩,
   .regular ⟨.polynomial 77,[83, 161, 38],⟨areaIndex (2,3,7),false,(100619/200000)⟩⟩, .regular ⟨.polynomial 40,[154, 19, 8],⟨areaIndex (3,5,9),true,(414171/1000000)⟩⟩,
   .support 78 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [8, 65] ⟨areaIndex (0,1,3),true,(182709/1000000)⟩, .support 41 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 74] ⟨areaIndex (0,1,4),true,(187197/1000000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(187197/1000000)⟩, ⟨areaIndex (0,1,3),true,(182709/1000000)⟩, ⟨areaIndex (3,5,9),true,(414171/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(100619/200000)⟩, ⟨areaIndex (1,4,9),true,(102507/250000)⟩, ⟨areaIndex (1,3,5),true,(698461/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(341229/1000000)⟩, ⟨areaIndex (0,3,8),true,(17783/62500)⟩, ⟨areaIndex (0,4,5),false,(236191/500000)⟩,
   ⟨areaIndex (0,2,4),true,(482091/1000000)⟩, ⟨areaIndex (0,1,8),true,(315097/1000000)⟩, ⟨areaIndex (5,8,9),true,(87513/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 79 ⟨areaIndex (1,2,4), areaIndex (1,4,8), areaIndex (1,2,8), (1023/1000)⟩ [51, 75] ⟨areaIndex (1,2,8),true,(22511/125000)⟩, .regular ⟨.polynomial 80,[9],⟨areaIndex (0,1,5),false,(236191/500000)⟩⟩,
   .regular ⟨.polynomial 42,[55],⟨areaIndex (3,4,5),false,(56107/200000)⟩⟩, .regular ⟨.polynomial 43,[49],⟨areaIndex (2,3,4),false,(696843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[80, 174, 186, 21, 2, 132],⟨areaIndex (0,5,7),false,(407607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[81, 175, 187, 22, 60, 181, 40],⟨areaIndex (3,4,7),true,(160801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[82, 176, 188, 23, 60, 11, 163],⟨areaIndex (3,5,7),true,(317339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[83, 177, 189, 24, 14, 37],⟨areaIndex (3,7,8),true,(9953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[153, 174, 34, 26, 14, 79, 159],⟨areaIndex (7,8,9),true,(137013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[70, 66, 191, 27, 194, 55, 162],⟨areaIndex (4,5,7),true,(121769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[153, 4, 36, 197, 208, 49, 61],⟨areaIndex (1,2,7),true,(123367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[154, 5, 37, 198, 23, 26, 15],⟨areaIndex (1,7,9),true,(166131/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(166131/1000000)⟩, ⟨areaIndex (1,2,7),true,(123367/1000000)⟩, ⟨areaIndex (4,5,7),true,(121769/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(137013/1000000)⟩, ⟨areaIndex (3,7,8),true,(9953/100000)⟩, ⟨areaIndex (3,5,7),true,(317339/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(160801/500000)⟩, ⟨areaIndex (0,5,7),false,(407607/1000000)⟩, ⟨areaIndex (2,3,4),false,(696843/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(56107/200000)⟩, ⟨areaIndex (0,1,5),false,(236191/500000)⟩, ⟨areaIndex (1,2,8),true,(22511/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[155, 47, 45, 19, 20, 9],⟨areaIndex (4,5,8),false,(245819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[155, 170, 34, 20, 162, 11],⟨areaIndex (0,1,8),false,(508789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[156, 171, 35, 21, 14, 153, 187],⟨areaIndex (1,4,8),false,(101113/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[157, 172, 36, 22, 210, 153],⟨areaIndex (1,5,8),false,(552877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[158, 173, 37, 23, 25, 12, 62],⟨areaIndex (2,4,8),false,(49493/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[159, 174, 38, 24, 208, 104],⟨areaIndex (2,5,8),false,(490051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,7, false⟩,[160, 175, 39, 25, 36, 21, 183],⟨areaIndex (2,7,8),false,(239293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[161, 176, 40, 26, 32, 187, 64],⟨areaIndex (2,8,9),true,(170491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[162, 177, 41, 27, 75, 182],⟨areaIndex (3,4,8),true,(52763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[163, 178, 42, 28, 57, 23],⟨areaIndex (3,8,9),true,(78401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[162, 172, 47, 45, 55, 175, 173],⟨areaIndex (4,7,8),true,(2231/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[162, 17, 195, 43, 28, 196],⟨areaIndex (1,5,7),true,(127289/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(127289/1000000)⟩, ⟨areaIndex (4,7,8),true,(2231/20000)⟩, ⟨areaIndex (3,8,9),true,(78401/500000)⟩,
   ⟨areaIndex (3,4,8),true,(52763/500000)⟩, ⟨areaIndex (2,8,9),true,(170491/1000000)⟩, ⟨areaIndex (2,7,8),false,(239293/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(490051/1000000)⟩, ⟨areaIndex (2,4,8),false,(49493/200000)⟩, ⟨areaIndex (1,5,8),false,(552877/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(101113/250000)⟩, ⟨areaIndex (0,1,8),false,(508789/1000000)⟩, ⟨areaIndex (4,5,8),false,(245819/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[163, 3, 74, 54, 25, 167],⟨areaIndex (0,3,8),false,(407153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[164, 4, 75, 55, 164],⟨areaIndex (1,3,8),false,(221717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[11, 3, 196, 198, 0, 5],⟨areaIndex (3,7,8),false,(215243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 83, 197, 3, 66, 80, 51],⟨areaIndex (2,3,7),true,(252793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 84, 198, 4, 205, 73, 8],⟨areaIndex (2,7,9),true,(74909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[165, 179, 17, 5, 79, 182, 180],⟨areaIndex (4,7,8),true,(56317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[26, 9, 44, 54, 176, 175],⟨areaIndex (0,2,8),false,(28531/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 87, 88, 196, 229, 226, 41],⟨areaIndex (0,1,7),true,(33787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[14, 88, 89, 197, 15, 19],⟨areaIndex (4,7,8),false,(200101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[166, 184, 11, 12, 86, 79, 78],⟨areaIndex (2,5,8),true,(364203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[167, 185, 12, 13, 6, 200, 5],⟨areaIndex (2,7,8),true,(6203/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[168, 186, 13, 14, 28, 25, 185],⟨areaIndex (5,7,8),true,(32697/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(32697/250000)⟩, ⟨areaIndex (2,7,8),true,(6203/50000)⟩, ⟨areaIndex (2,5,8),true,(364203/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(200101/1000000)⟩, ⟨areaIndex (0,1,7),true,(33787/250000)⟩, ⟨areaIndex (0,2,8),false,(28531/40000)⟩,
   ⟨areaIndex (4,7,8),true,(56317/500000)⟩, ⟨areaIndex (2,7,9),true,(74909/500000)⟩, ⟨areaIndex (2,3,7),true,(252793/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(215243/1000000)⟩, ⟨areaIndex (1,3,8),false,(221717/500000)⟩, ⟨areaIndex (0,3,8),false,(407153/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[218, 6],⟨areaIndex (0,3,4),true,(178121/250000)⟩⟩, .regular ⟨.polynomial 44,[219, 1],⟨areaIndex (0,3,5),true,(365319/500000)⟩⟩,
   .regular ⟨.polynomial 81,[208, 30],⟨areaIndex (1,3,4),true,(34969/50000)⟩⟩, .regular ⟨.polynomial 45,[4, 31],⟨areaIndex (2,3,5),true,(18261/25000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 222, 210],⟨areaIndex (0,1,8),true,(80287/250000)⟩⟩, .regular ⟨.polynomial 1,[184, 48, 20],⟨areaIndex (0,4,8),false,(53761/125000)⟩⟩,
   .regular ⟨.polynomial 82,[229, 224, 34],⟨areaIndex (0,3,8),true,(28553/100000)⟩⟩, .regular ⟨.polynomial 47,[32, 215, 209],⟨areaIndex (1,2,4),true,(309367/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[216, 214, 14],⟨areaIndex (1,4,8),true,(149317/500000)⟩⟩, .regular ⟨.polynomial 49,[217, 33, 61],⟨areaIndex (1,4,9),true,(52317/125000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 216, 10],⟨areaIndex (1,5,7),false,(329089/1000000)⟩⟩, .regular ⟨.polynomial 83,[71, 61, 26],⟨areaIndex (2,3,4),true,(101469/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(101469/200000)⟩, ⟨areaIndex (1,5,7),false,(329089/1000000)⟩, ⟨areaIndex (1,4,9),true,(52317/125000)⟩,
   ⟨areaIndex (1,4,8),true,(149317/500000)⟩, ⟨areaIndex (1,2,4),true,(309367/1000000)⟩, ⟨areaIndex (0,3,8),true,(28553/100000)⟩,
   ⟨areaIndex (0,4,8),false,(53761/125000)⟩, ⟨areaIndex (0,1,8),true,(80287/250000)⟩, ⟨areaIndex (2,3,5),true,(18261/25000)⟩,
   ⟨areaIndex (1,3,4),true,(34969/50000)⟩, ⟨areaIndex (0,3,5),true,(365319/500000)⟩, ⟨areaIndex (0,3,4),true,(178121/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[135, 14, 205],⟨areaIndex (2,3,8),false,(449797/1000000)⟩⟩, .regular ⟨.polynomial 52,[215, 214, 39],⟨areaIndex (2,4,5),true,(307769/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[215, 21, 200],⟨areaIndex (2,5,9),true,(167909/500000)⟩⟩, .regular ⟨.polynomial 55,[30, 29, 202],⟨areaIndex (3,4,9),true,(5552/15625)⟩⟩,
   .regular ⟨.polynomial 56,[209, 44, 16],⟨areaIndex (3,5,7),true,(161659/500000)⟩⟩, .regular ⟨.polynomial 57,[210, 31, 64],⟨areaIndex (3,5,9),true,(106207/250000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 69, 231, 15, 191],⟨areaIndex (1,2,3),true,(34297/250000)⟩⟩, .regular ⟨.polynomial 60,[7, 4, 223, 5, 142],⟨areaIndex (2,4,9),true,(109701/500000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 213, 13, 218, 198],⟨areaIndex (3,4,8),true,(21163/200000)⟩⟩, .regular ⟨.polynomial 11,[57, 0, 20, 12, 196],⟨areaIndex (0,4,8),true,(274959/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[84, 228, 240, 230, 25],⟨areaIndex (0,1,7),true,(74551/500000)⟩⟩, .regular ⟨.polynomial 61,[246, 24, 241, 31, 32],⟨areaIndex (0,2,7),true,(81413/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(81413/500000)⟩, ⟨areaIndex (0,1,7),true,(74551/500000)⟩, ⟨areaIndex (0,4,8),true,(274959/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(21163/200000)⟩, ⟨areaIndex (2,4,9),true,(109701/500000)⟩, ⟨areaIndex (1,2,3),true,(34297/250000)⟩,
   ⟨areaIndex (3,5,9),true,(106207/250000)⟩, ⟨areaIndex (3,5,7),true,(161659/500000)⟩, ⟨areaIndex (3,4,9),true,(5552/15625)⟩,
   ⟨areaIndex (2,5,9),true,(167909/500000)⟩, ⟨areaIndex (2,4,5),true,(307769/1000000)⟩, ⟨areaIndex (2,3,8),false,(449797/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 62,[19, 3, 17, 15, 18],⟨areaIndex (1,3,8),true,(277271/1000000)⟩⟩, .regular ⟨.polynomial 64,[27, 212, 41, 214, 44],⟨areaIndex (5,8,9),true,(200943/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[235, 249, 52, 63, 234, 24, 205],⟨areaIndex (1,5,7),true,(130079/1000000)⟩⟩, .regular ⟨.polynomial 18,[24, 245, 6, 4, 18, 250, 37],⟨areaIndex (0,4,7),true,(244889/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 5, 18, 251, 79, 0, 203],⟨areaIndex (0,7,9),true,(39659/250000)⟩⟩, .regular ⟨.polynomial 66,[25, 247, 222, 5, 31, 252, 60],⟨areaIndex (2,3,8),true,(57381/200000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 248, 223, 6, 32, 253, 17],⟨areaIndex (0,5,7),true,(129997/500000)⟩⟩, .regular ⟨.polynomial 67,[224, 2, 5, 254, 13, 249, 62],⟨areaIndex (3,8,9),true,(178971/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[30, 23, 225, 68, 25, 241, 207],⟨areaIndex (0,5,8),true,(338371/1000000)⟩⟩, .regular ⟨.polynomial 68,[220, 58, 49, 241, 13, 239, 52],⟨areaIndex (1,7,9),true,(24111/125000)⟩⟩,
   .regular ⟨.polynomial 25,[261, 240, 235, 29, 3, 69, 54],⟨areaIndex (0,2,7),true,(180861/1000000)⟩⟩, .regular ⟨.polynomial 84,[31, 241, 18, 70, 236, 10, 55],⟨areaIndex (2,3,7),true,(137411/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(137411/500000)⟩, ⟨areaIndex (0,2,7),true,(180861/1000000)⟩, ⟨areaIndex (1,7,9),true,(24111/125000)⟩,
   ⟨areaIndex (0,5,8),true,(338371/1000000)⟩, ⟨areaIndex (3,8,9),true,(178971/1000000)⟩, ⟨areaIndex (0,5,7),true,(129997/500000)⟩,
   ⟨areaIndex (2,3,8),true,(57381/200000)⟩, ⟨areaIndex (0,7,9),true,(39659/250000)⟩, ⟨areaIndex (0,4,7),true,(244889/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(130079/1000000)⟩, ⟨areaIndex (5,8,9),true,(200943/1000000)⟩, ⟨areaIndex (1,3,8),true,(277271/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[18, 238, 21, 66, 240, 62, 159],⟨areaIndex (4,7,9),true,(175119/1000000)⟩⟩, .regular ⟨.polynomial 85,[265, 224, 241, 15, 86, 16, 56],⟨areaIndex (0,3,9),true,(250887/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[19, 225, 242, 29, 251, 17, 57],⟨areaIndex (1,3,9),true,(6361/31250)⟩⟩, .regular ⟨.polynomial 29,[35, 226, 24, 18, 243, 228, 207],⟨areaIndex (2,4,8),true,(137009/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[263, 227, 258, 24, 33, 3, 217],⟨areaIndex (3,7,8),true,(104539/1000000)⟩⟩, .regular ⟨.polynomial 71,[275, 227, 254, 10, 89, 242, 30],⟨areaIndex (0,2,9),true,(5321/40000)⟩⟩,
   .regular ⟨.polynomial 72,[276, 69, 255, 260, 0, 248, 59],⟨areaIndex (0,1,9),true,(35273/250000)⟩⟩, .regular ⟨.polynomial 87,[73, 59, 245, 11, 7, 230, 75],⟨areaIndex (7,8,9),true,(69623/500000)⟩⟩,
   .regular ⟨.polynomial 88,[39, 11, 64],⟨areaIndex (0,1,5),true,(53321/500000)⟩⟩, .regular ⟨.polynomial 32,[22, 263, 251],⟨areaIndex (0,1,8),true,(167551/500000)⟩⟩,
   .regular ⟨.polynomial 89,[227, 45, 78],⟨areaIndex (0,2,3),false,(413643/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 19, 249],⟨areaIndex (0,2,4),true,(83/160)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(83/160)⟩, ⟨areaIndex (0,2,3),false,(413643/500000)⟩, ⟨areaIndex (0,1,8),true,(167551/500000)⟩,
   ⟨areaIndex (0,1,5),true,(53321/500000)⟩, ⟨areaIndex (7,8,9),true,(69623/500000)⟩, ⟨areaIndex (0,1,9),true,(35273/250000)⟩,
   ⟨areaIndex (0,2,9),true,(5321/40000)⟩, ⟨areaIndex (3,7,8),true,(104539/1000000)⟩, ⟨areaIndex (2,4,8),true,(137009/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(6361/31250)⟩, ⟨areaIndex (0,3,9),true,(250887/1000000)⟩, ⟨areaIndex (4,7,9),true,(175119/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 73,[47, 226, 81],⟨areaIndex (0,4,5),false,(445193/1000000)⟩⟩, .regular ⟨.polynomial 74,[272, 267, 8],⟨areaIndex (0,3,8),true,(290539/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[268, 21, 6],⟨areaIndex (0,8,9),true,(195441/500000)⟩⟩, .regular ⟨.polynomial 36,[259, 17, 14],⟨areaIndex (1,4,9),true,(461007/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[25, 258, 52],⟨areaIndex (1,5,8),true,(353867/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 13, 32],⟨areaIndex (2,3,4),true,(529729/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[177, 255, 37],⟨areaIndex (2,3,7),false,(245341/500000)⟩⟩, .regular ⟨.polynomial 91,[25, 57, 248],⟨areaIndex (2,3,5),true,(186027/250000)⟩⟩,
   .regular ⟨.polynomial 92,[35, 24, 243],⟨areaIndex (3,4,9),true,(188893/500000)⟩⟩, .regular ⟨.polynomial 93,[250, 16, 57],⟨areaIndex (3,5,7),true,(328327/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[251, 26, 32],⟨areaIndex (3,5,9),true,(236457/500000)⟩⟩, .support 78 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [13, 70] ⟨areaIndex (0,1,3),true,(201731/1000000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(201731/1000000)⟩, ⟨areaIndex (3,5,9),true,(236457/500000)⟩, ⟨areaIndex (3,5,7),true,(328327/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(188893/500000)⟩, ⟨areaIndex (2,3,5),true,(186027/250000)⟩, ⟨areaIndex (2,3,7),false,(245341/500000)⟩,
   ⟨areaIndex (2,3,4),true,(529729/1000000)⟩, ⟨areaIndex (1,5,8),true,(353867/1000000)⟩, ⟨areaIndex (1,4,9),true,(461007/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(195441/500000)⟩, ⟨areaIndex (0,3,8),true,(290539/1000000)⟩, ⟨areaIndex (0,4,5),false,(445193/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 94 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [29, 94] ⟨areaIndex (1,5,7),true,(69969/500000)⟩, .support 41 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [15, 82] ⟨areaIndex (0,1,4),true,(25327/125000)⟩,
   .support 79 ⟨areaIndex (1,2,4), areaIndex (1,4,8), areaIndex (1,2,8), (1023/1000)⟩ [54, 83] ⟨areaIndex (1,2,8),true,(11691/62500)⟩, .regular ⟨.polynomial 80,[18],⟨areaIndex (0,4,5),true,(53321/500000)⟩⟩,
   .regular ⟨.polynomial 80,[15],⟨areaIndex (0,1,5),false,(445193/1000000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (3,4,5),false,(63973/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12],⟨areaIndex (2,4,5),false,(470271/1000000)⟩⟩, .regular ⟨.polynomial 43,[53],⟨areaIndex (2,3,4),false,(692231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[90, 274, 286, 45, 302, 73],⟨areaIndex (0,2,7),false,(217761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[91, 275, 287, 46, 68, 66, 48],⟨areaIndex (3,4,7),true,(162601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[251, 272, 42, 35, 19, 86, 257],⟨areaIndex (7,8,9),true,(74189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[76, 72, 289, 36, 7, 57, 260],⟨areaIndex (4,5,7),true,(987/8000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(987/8000)⟩, ⟨areaIndex (7,8,9),true,(74189/500000)⟩, ⟨areaIndex (3,4,7),true,(162601/500000)⟩,
   ⟨areaIndex (0,2,7),false,(217761/500000)⟩, ⟨areaIndex (2,3,4),false,(692231/1000000)⟩, ⟨areaIndex (2,4,5),false,(470271/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(63973/250000)⟩, ⟨areaIndex (0,1,5),false,(445193/1000000)⟩, ⟨areaIndex (0,4,5),true,(53321/500000)⟩,
   ⟨areaIndex (1,2,8),true,(11691/62500)⟩, ⟨areaIndex (0,1,4),true,(25327/125000)⟩, ⟨areaIndex (1,5,7),true,(69969/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[251, 2, 44, 295, 29, 33, 20],⟨areaIndex (1,7,9),true,(98009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[252, 52, 51, 23, 24, 7],⟨areaIndex (4,5,8),false,(224017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[252, 267, 41, 24, 252],⟨areaIndex (0,5,8),false,(493603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[253, 268, 42, 25, 13, 250, 284],⟨areaIndex (1,4,8),false,(79161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[254, 269, 43, 26, 31, 250],⟨areaIndex (1,5,8),false,(27233/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[255, 270, 44, 27, 29, 9, 63],⟨areaIndex (2,4,8),false,(116301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[256, 271, 45, 28, 305, 201],⟨areaIndex (2,5,8),false,(120959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,7, false⟩,[257, 272, 46, 29, 44, 24, 280],⟨areaIndex (2,7,8),false,(113073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[258, 273, 47, 30, 38, 284, 65],⟨areaIndex (2,8,9),true,(177673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[259, 274, 48, 31, 80, 279],⟨areaIndex (3,4,8),true,(53173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[260, 275, 49, 32, 44, 23],⟨areaIndex (3,8,9),true,(36649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[94, 42, 301, 306, 260, 26, 270],⟨areaIndex (4,7,9),false,(184451/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(184451/500000)⟩, ⟨areaIndex (3,8,9),true,(36649/200000)⟩, ⟨areaIndex (3,4,8),true,(53173/500000)⟩,
   ⟨areaIndex (2,8,9),true,(177673/1000000)⟩, ⟨areaIndex (2,7,8),false,(113073/500000)⟩, ⟨areaIndex (2,5,8),false,(120959/250000)⟩,
   ⟨areaIndex (2,4,8),false,(116301/500000)⟩, ⟨areaIndex (1,5,8),false,(27233/50000)⟩, ⟨areaIndex (1,4,8),false,(79161/200000)⟩,
   ⟨areaIndex (0,5,8),false,(493603/1000000)⟩, ⟨areaIndex (4,5,8),false,(224017/1000000)⟩, ⟨areaIndex (1,7,9),true,(98009/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[261, 47, 55, 56, 318, 76, 297],⟨areaIndex (1,2,7),true,(132131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[260, 3, 76, 60, 25, 264],⟨areaIndex (0,3,8),false,(201059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[261, 4, 77, 61, 261],⟨areaIndex (1,3,8),false,(44089/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[10, 87, 293, 26, 22, 12],⟨areaIndex (0,5,7),false,(397697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 88, 294, 27, 69, 32, 58],⟨areaIndex (2,3,7),true,(55857/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 89, 295, 28, 302, 74, 8],⟨areaIndex (2,7,9),true,(31243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[262, 276, 17, 29, 81, 279, 277],⟨areaIndex (4,7,8),true,(141/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[23, 9, 51, 61, 44, 272],⟨areaIndex (0,2,8),false,(142067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[215, 34, 293, 3, 215],⟨areaIndex (2,3,7),false,(485673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,8, false⟩,[26, 21, 294, 295, 15, 19],⟨areaIndex (4,7,8),false,(92453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[263, 281, 11, 12, 38, 80, 79],⟨areaIndex (2,5,8),true,(372643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[264, 282, 12, 13, 6, 297, 5],⟨areaIndex (2,7,8),true,(128811/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(128811/1000000)⟩, ⟨areaIndex (2,5,8),true,(372643/1000000)⟩, ⟨areaIndex (4,7,8),false,(92453/500000)⟩,
   ⟨areaIndex (2,3,7),false,(485673/1000000)⟩, ⟨areaIndex (0,2,8),false,(142067/200000)⟩, ⟨areaIndex (4,7,8),true,(141/1250)⟩,
   ⟨areaIndex (2,7,9),true,(31243/200000)⟩, ⟨areaIndex (2,3,7),true,(55857/200000)⟩, ⟨areaIndex (0,5,7),false,(397697/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(44089/100000)⟩, ⟨areaIndex (0,3,8),false,(201059/500000)⟩, ⟨areaIndex (1,2,7),true,(132131/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[265, 283, 13, 14, 38, 24, 282],⟨areaIndex (5,7,8),true,(133881/1000000)⟩⟩, .regular ⟨.polynomial 0,[315, 6],⟨areaIndex (0,3,4),true,(14253/20000)⟩⟩,
   .regular ⟨.polynomial 44,[316, 1],⟨areaIndex (0,3,5),true,(733731/1000000)⟩⟩, .regular ⟨.polynomial 81,[305, 58],⟨areaIndex (1,3,4),true,(704389/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[65, 318, 4],⟨areaIndex (0,2,8),true,(25167/62500)⟩⟩, .regular ⟨.polynomial 1,[280, 51, 19],⟨areaIndex (0,4,8),false,(423257/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 310, 304],⟨areaIndex (1,2,4),true,(318131/1000000)⟩⟩, .regular ⟨.polynomial 96,[78, 50, 296],⟨areaIndex (1,3,5),true,(362069/500000)⟩⟩,
   .regular ⟨.polynomial 48,[312, 310, 13],⟨areaIndex (1,4,8),true,(747/2500)⟩⟩, .regular ⟨.polynomial 48,[29, 311, 14],⟨areaIndex (1,4,7),false,(38001/200000)⟩⟩,
   .regular ⟨.polynomial 49,[314, 33, 69],⟨areaIndex (1,4,9),true,(464137/1000000)⟩⟩, .regular ⟨.polynomial 50,[46, 313, 10],⟨areaIndex (1,5,8),true,(366819/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(366819/1000000)⟩, ⟨areaIndex (1,4,9),true,(464137/1000000)⟩, ⟨areaIndex (1,4,7),false,(38001/200000)⟩,
   ⟨areaIndex (1,4,8),true,(747/2500)⟩, ⟨areaIndex (1,3,5),true,(362069/500000)⟩, ⟨areaIndex (1,2,4),true,(318131/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(423257/1000000)⟩, ⟨areaIndex (0,2,8),true,(25167/62500)⟩, ⟨areaIndex (1,3,4),true,(704389/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(733731/1000000)⟩, ⟨areaIndex (0,3,4),true,(14253/20000)⟩, ⟨areaIndex (5,7,8),true,(133881/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[31, 314, 11],⟨areaIndex (1,5,7),false,(317779/1000000)⟩⟩, .regular ⟨.polynomial 83,[79, 69, 27],⟨areaIndex (2,3,4),true,(26513/50000)⟩⟩,
   .regular ⟨.polynomial 51,[80, 15, 303],⟨areaIndex (2,3,5),true,(188137/250000)⟩⟩, .regular ⟨.polynomial 51,[234, 16, 304],⟨areaIndex (2,3,8),false,(441357/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[314, 313, 40],⟨areaIndex (2,4,5),true,(99/320)⟩⟩, .regular ⟨.polynomial 53,[314, 23, 299],⟨areaIndex (2,5,9),true,(68443/200000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 31, 301],⟨areaIndex (3,4,9),true,(382591/1000000)⟩⟩, .regular ⟨.polynomial 56,[308, 74, 18],⟨areaIndex (3,5,7),true,(16571/50000)⟩⟩,
   .regular ⟨.polynomial 57,[309, 33, 90],⟨areaIndex (3,5,9),true,(119297/250000)⟩⟩, .regular ⟨.polynomial 5,[14, 78, 330, 17, 290],⟨areaIndex (1,2,3),true,(75431/500000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 4, 322, 5, 241],⟨areaIndex (2,4,9),true,(231791/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 312, 69, 317, 297],⟨areaIndex (3,4,8),true,(26591/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26591/250000)⟩, ⟨areaIndex (2,4,9),true,(231791/1000000)⟩, ⟨areaIndex (1,2,3),true,(75431/500000)⟩,
   ⟨areaIndex (3,5,9),true,(119297/250000)⟩, ⟨areaIndex (3,5,7),true,(16571/50000)⟩, ⟨areaIndex (3,4,9),true,(382591/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(68443/200000)⟩, ⟨areaIndex (2,4,5),true,(99/320)⟩, ⟨areaIndex (2,3,8),false,(441357/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(188137/250000)⟩, ⟨areaIndex (2,3,4),true,(26513/50000)⟩, ⟨areaIndex (1,5,7),false,(317779/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[92, 326, 338, 328, 26],⟨areaIndex (0,1,7),true,(21243/125000)⟩⟩, .regular ⟨.polynomial 97,[323, 5, 322, 51, 28],⟨areaIndex (4,5,7),true,(62867/500000)⟩⟩,
   .regular ⟨.polynomial 62,[76, 2, 72, 17, 35],⟨areaIndex (0,4,8),true,(138873/500000)⟩⟩, .regular ⟨.polynomial 98,[73, 312, 0, 316, 48],⟨areaIndex (3,4,8),true,(10707/100000)⟩⟩,
   .regular ⟨.polynomial 64,[29, 311, 43, 313, 46],⟨areaIndex (5,8,9),true,(220029/1000000)⟩⟩, .regular ⟨.polynomial 99,[7, 97, 15, 4, 22, 348, 300],⟨areaIndex (0,2,7),true,(46297/250000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 344, 2, 5, 21, 349, 39],⟨areaIndex (0,4,7),true,(3161/12500)⟩⟩, .regular ⟨.polynomial 65,[12, 6, 20, 350, 88, 0, 302],⟨areaIndex (0,7,9),true,(151/800)⟩⟩,
   .regular ⟨.polynomial 19,[24, 346, 321, 7, 20, 351, 40],⟨areaIndex (1,3,8),true,(294857/1000000)⟩⟩, .regular ⟨.polynomial 66,[18, 347, 322, 3, 34, 352, 41],⟨areaIndex (2,3,8),true,(306427/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 348, 323, 4, 35, 353, 18],⟨areaIndex (0,5,7),true,(138057/500000)⟩⟩, .regular ⟨.polynomial 67,[324, 3, 6, 354, 14, 349, 43],⟨areaIndex (3,8,9),true,(10359/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(10359/50000)⟩, ⟨areaIndex (0,5,7),true,(138057/500000)⟩, ⟨areaIndex (2,3,8),true,(306427/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(294857/1000000)⟩, ⟨areaIndex (0,7,9),true,(151/800)⟩, ⟨areaIndex (0,4,7),true,(3161/12500)⟩,
   ⟨areaIndex (0,2,7),true,(46297/250000)⟩, ⟨areaIndex (5,8,9),true,(220029/1000000)⟩, ⟨areaIndex (3,4,8),true,(10707/100000)⟩,
   ⟨areaIndex (0,4,8),true,(138873/500000)⟩, ⟨areaIndex (4,5,7),true,(62867/500000)⟩, ⟨areaIndex (0,1,7),true,(21243/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[34, 338, 8, 11, 82, 340, 30],⟨areaIndex (1,3,7),true,(52683/200000)⟩⟩, .regular ⟨.polynomial 68,[320, 48, 52, 341, 14, 339, 55],⟨areaIndex (1,7,9),true,(216543/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[361, 340, 335, 88, 3, 71, 57],⟨areaIndex (0,2,7),true,(38967/200000)⟩⟩, .regular ⟨.polynomial 100,[36, 95, 328, 87, 85, 22, 67],⟨areaIndex (0,5,8),true,(86191/250000)⟩⟩,
   .regular ⟨.polynomial 101,[340, 344, 97, 338, 349, 66, 52],⟨areaIndex (1,2,3),true,(156743/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 339, 23, 67, 341, 15, 260],⟨areaIndex (4,7,9),true,(184521/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 325, 342, 33, 351, 14, 60],⟨areaIndex (1,3,9),true,(112473/500000)⟩⟩, .regular ⟨.polynomial 29,[28, 326, 25, 15, 343, 328, 307],⟨areaIndex (2,4,8),true,(140873/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[363, 327, 358, 25, 90, 2, 317],⟨areaIndex (3,7,8),true,(13943/125000)⟩⟩, .regular ⟨.polynomial 71,[375, 327, 354, 10, 98, 342, 32],⟨areaIndex (0,2,9),true,(74657/500000)⟩⟩,
   .regular ⟨.polynomial 72,[376, 71, 355, 360, 0, 348, 62],⟨areaIndex (0,1,9),true,(160667/1000000)⟩⟩, .regular ⟨.polynomial 102,[22, 16, 37],⟨areaIndex (0,1,4),true,(232819/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(232819/1000000)⟩, ⟨areaIndex (0,1,9),true,(160667/1000000)⟩, ⟨areaIndex (0,2,9),true,(74657/500000)⟩,
   ⟨areaIndex (3,7,8),true,(13943/125000)⟩, ⟨areaIndex (2,4,8),true,(140873/1000000)⟩, ⟨areaIndex (1,3,9),true,(112473/500000)⟩,
   ⟨areaIndex (4,7,9),true,(184521/1000000)⟩, ⟨areaIndex (1,2,3),true,(156743/1000000)⟩, ⟨areaIndex (0,5,8),true,(86191/250000)⟩,
   ⟨areaIndex (0,2,7),true,(38967/200000)⟩, ⟨areaIndex (1,7,9),true,(216543/1000000)⟩, ⟨areaIndex (1,3,7),true,(52683/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 88,[98, 8, 67],⟨areaIndex (0,1,5),true,(67603/500000)⟩⟩, .regular ⟨.polynomial 32,[24, 363, 351],⟨areaIndex (0,1,8),true,(44493/125000)⟩⟩,
   .regular ⟨.polynomial 89,[327, 48, 78],⟨areaIndex (0,2,3),false,(205627/250000)⟩⟩, .regular ⟨.polynomial 33,[12, 20, 349],⟨areaIndex (0,2,4),true,(108143/200000)⟩⟩,
   .regular ⟨.polynomial 103,[79, 60, 349],⟨areaIndex (0,2,5),false,(740219/1000000)⟩⟩, .regular ⟨.polynomial 104,[48, 13, 70],⟨areaIndex (0,2,5),true,(659/2500)⟩⟩,
   .regular ⟨.polynomial 73,[52, 328, 84],⟨areaIndex (0,4,5),false,(13137/31250)⟩⟩, .regular ⟨.polynomial 74,[374, 369, 10],⟨areaIndex (0,3,8),true,(37193/125000)⟩⟩,
   .regular ⟨.polynomial 36,[360, 18, 14],⟨areaIndex (1,4,9),true,(30879/62500)⟩⟩, .regular ⟨.polynomial 37,[23, 13, 29],⟨areaIndex (2,3,4),true,(55437/100000)⟩⟩,
   .regular ⟨.polynomial 91,[24, 59, 347],⟨areaIndex (2,3,5),true,(77207/100000)⟩⟩, .regular ⟨.polynomial 38,[357, 356, 33],⟨areaIndex (2,4,5),true,(155867/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(155867/500000)⟩, ⟨areaIndex (2,3,5),true,(77207/100000)⟩, ⟨areaIndex (2,3,4),true,(55437/100000)⟩,
   ⟨areaIndex (1,4,9),true,(30879/62500)⟩, ⟨areaIndex (0,3,8),true,(37193/125000)⟩, ⟨areaIndex (0,4,5),false,(13137/31250)⟩,
   ⟨areaIndex (0,2,5),true,(659/2500)⟩, ⟨areaIndex (0,2,5),false,(740219/1000000)⟩, ⟨areaIndex (0,2,4),true,(108143/200000)⟩,
   ⟨areaIndex (0,2,3),false,(205627/250000)⟩, ⟨areaIndex (0,1,8),true,(44493/125000)⟩, ⟨areaIndex (0,1,5),true,(67603/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 105,[32, 15, 65],⟨areaIndex (3,4,7),true,(165707/500000)⟩⟩, .regular ⟨.polynomial 92,[33, 25, 344],⟨areaIndex (3,4,9),true,(1629/4000)⟩⟩,
   .regular ⟨.polynomial 93,[351, 17, 61],⟨areaIndex (3,5,7),true,(13537/40000)⟩⟩, .regular ⟨.polynomial 40,[352, 27, 34],⟨areaIndex (3,5,9),true,(520209/1000000)⟩⟩,
   .support 106 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [57, 93] ⟨areaIndex (1,2,5),true,(85943/500000)⟩, .support 94 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [30, 96] ⟨areaIndex (1,5,7),true,(155953/1000000)⟩,
   .regular ⟨.polynomial 80,[17],⟨areaIndex (0,4,5),true,(67603/500000)⟩⟩, .regular ⟨.polynomial 80,[12],⟨areaIndex (0,1,5),false,(13137/31250)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (3,4,5),false,(22793/100000)⟩⟩, .regular ⟨.polynomial 43,[11],⟨areaIndex (2,4,5),false,(44563/100000)⟩⟩,
   .regular ⟨.polynomial 43,[10],⟨areaIndex (2,3,4),false,(344133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[75, 71, 385, 32, 4, 11, 356],⟨areaIndex (4,5,7),true,(129291/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(129291/1000000)⟩, ⟨areaIndex (2,3,4),false,(344133/500000)⟩, ⟨areaIndex (2,4,5),false,(44563/100000)⟩,
   ⟨areaIndex (3,4,5),false,(22793/100000)⟩, ⟨areaIndex (0,1,5),false,(13137/31250)⟩, ⟨areaIndex (0,4,5),true,(67603/500000)⟩,
   ⟨areaIndex (1,5,7),true,(155953/1000000)⟩, ⟨areaIndex (1,2,5),true,(85943/500000)⟩, ⟨areaIndex (3,5,9),true,(520209/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(13537/40000)⟩, ⟨areaIndex (3,4,9),true,(1629/4000)⟩, ⟨areaIndex (3,4,7),true,(165707/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[347, 11, 41, 391, 25, 29, 15],⟨areaIndex (1,7,9),true,(54573/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[348, 45, 46, 17, 403, 32, 66],⟨areaIndex (1,2,8),true,(196263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[348, 363, 34, 18, 355, 6],⟨areaIndex (0,1,8),false,(488897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[349, 364, 35, 19, 24, 22],⟨areaIndex (0,2,8),false,(707387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[350, 365, 36, 20, 351, 9],⟨areaIndex (0,4,8),false,(409113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[351, 366, 37, 21, 351],⟨areaIndex (0,5,8),false,(243299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[352, 367, 38, 22, 30, 349, 383],⟨areaIndex (1,4,8),false,(24027/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[353, 368, 39, 23, 30, 349],⟨areaIndex (1,5,8),false,(533741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[354, 369, 40, 24, 28, 9, 20],⟨areaIndex (2,4,8),false,(109371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[355, 370, 41, 25, 35, 381, 63],⟨areaIndex (2,8,9),true,(183509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[356, 371, 42, 26, 80, 376],⟨areaIndex (3,4,8),true,(53553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[357, 372, 43, 27, 28, 14],⟨areaIndex (4,5,8),false,(202137/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(202137/1000000)⟩, ⟨areaIndex (3,4,8),true,(53553/500000)⟩, ⟨areaIndex (2,8,9),true,(183509/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(109371/500000)⟩, ⟨areaIndex (1,5,8),false,(533741/1000000)⟩, ⟨areaIndex (1,4,8),false,(24027/62500)⟩,
   ⟨areaIndex (0,5,8),false,(243299/500000)⟩, ⟨areaIndex (0,4,8),false,(409113/1000000)⟩, ⟨areaIndex (0,2,8),false,(707387/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(488897/1000000)⟩, ⟨areaIndex (1,2,8),true,(196263/1000000)⟩, ⟨areaIndex (1,7,9),true,(54573/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[94, 39, 398, 403, 357, 22, 367],⟨areaIndex (4,7,9),false,(88931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[358, 43, 53, 54, 415, 78, 394],⟨areaIndex (1,2,7),true,(28289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[357, 3, 77, 53, 37, 83, 19],⟨areaIndex (0,5,8),true,(43329/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[358, 4, 78, 54, 358],⟨areaIndex (1,3,8),false,(109991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 87, 390, 22, 20, 10],⟨areaIndex (0,5,7),false,(96301/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 88, 391, 23, 48, 30, 55],⟨areaIndex (2,3,7),true,(153847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[10, 89, 392, 24, 399, 72, 8],⟨areaIndex (2,7,9),true,(162869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[359, 373, 18, 25, 82, 376, 374],⟨areaIndex (4,7,8),true,(7051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[311, 29, 389, 2, 311],⟨areaIndex (2,3,7),false,(19023/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[23, 21, 390, 391, 23],⟨areaIndex (4,5,7),false,(25963/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,8, false⟩,[24, 22, 391, 392, 13, 10],⟨areaIndex (4,7,8),false,(169627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[360, 378, 59, 12, 36, 35, 77],⟨areaIndex (2,5,8),true,(380351/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(380351/1000000)⟩, ⟨areaIndex (4,7,8),false,(169627/1000000)⟩, ⟨areaIndex (4,5,7),false,(25963/100000)⟩,
   ⟨areaIndex (2,3,7),false,(19023/40000)⟩, ⟨areaIndex (4,7,8),true,(7051/62500)⟩, ⟨areaIndex (2,7,9),true,(162869/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(153847/500000)⟩, ⟨areaIndex (0,5,7),false,(96301/250000)⟩, ⟨areaIndex (1,3,8),false,(109991/250000)⟩,
   ⟨areaIndex (0,5,8),true,(43329/125000)⟩, ⟨areaIndex (1,2,7),true,(28289/200000)⟩, ⟨areaIndex (4,7,9),false,(88931/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[361, 379, 60, 13, 6, 394, 5],⟨areaIndex (2,7,8),true,(133879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[362, 380, 61, 14, 34, 25, 379],⟨areaIndex (5,7,8),true,(34547/250000)⟩⟩,
   .regular ⟨.polynomial 0,[412, 6],⟨areaIndex (0,3,4),true,(356333/500000)⟩⟩, .regular ⟨.polynomial 44,[413, 1],⟨areaIndex (0,3,5),true,(369019/500000)⟩⟩,
   .regular ⟨.polynomial 81,[402, 55],⟨areaIndex (1,3,4),true,(355697/500000)⟩⟩, .regular ⟨.polynomial 95,[62, 415, 4],⟨areaIndex (0,2,8),true,(210857/500000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 406, 400],⟨areaIndex (1,2,4),true,(65489/200000)⟩⟩, .regular ⟨.polynomial 107,[66, 37, 40],⟨areaIndex (1,3,5),true,(757793/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[408, 406, 12],⟨areaIndex (1,4,8),true,(4669/15625)⟩⟩, .regular ⟨.polynomial 48,[26, 407, 13],⟨areaIndex (1,4,7),false,(22327/125000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 408, 8],⟨areaIndex (1,5,8),true,(387141/1000000)⟩⟩, .regular ⟨.polynomial 50,[27, 409, 9],⟨areaIndex (1,5,7),false,(302553/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(302553/1000000)⟩, ⟨areaIndex (1,5,8),true,(387141/1000000)⟩, ⟨areaIndex (1,4,7),false,(22327/125000)⟩,
   ⟨areaIndex (1,4,8),true,(4669/15625)⟩, ⟨areaIndex (1,3,5),true,(757793/1000000)⟩, ⟨areaIndex (1,2,4),true,(65489/200000)⟩,
   ⟨areaIndex (0,2,8),true,(210857/500000)⟩, ⟨areaIndex (1,3,4),true,(355697/500000)⟩, ⟨areaIndex (0,3,5),true,(369019/500000)⟩,
   ⟨areaIndex (0,3,4),true,(356333/500000)⟩, ⟨areaIndex (5,7,8),true,(34547/250000)⟩, ⟨areaIndex (2,7,8),true,(133879/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[74, 12, 397],⟨areaIndex (2,3,5),true,(389889/500000)⟩⟩, .regular ⟨.polynomial 51,[328, 13, 398],⟨areaIndex (2,3,8),false,(433649/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[408, 407, 38],⟨areaIndex (2,4,5),true,(315291/1000000)⟩⟩, .regular ⟨.polynomial 53,[408, 20, 393],⟨areaIndex (2,5,9),true,(348869/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 67, 20],⟨areaIndex (3,4,7),true,(165733/500000)⟩⟩, .regular ⟨.polynomial 55,[30, 77, 396],⟨areaIndex (3,4,9),true,(203643/500000)⟩⟩,
   .regular ⟨.polynomial 56,[403, 69, 16],⟨areaIndex (3,5,7),true,(85683/250000)⟩⟩, .regular ⟨.polynomial 5,[12, 72, 424, 14, 384],⟨areaIndex (1,2,3),true,(80963/500000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 405, 60, 410, 390],⟨areaIndex (3,4,8),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 13,[86, 419, 431, 421, 22],⟨areaIndex (0,1,7),true,(2963/15625)⟩⟩,
   .regular ⟨.polynomial 108,[10, 25, 81, 415, 3],⟨areaIndex (1,2,7),false,(174173/500000)⟩⟩, .regular ⟨.polynomial 97,[417, 4, 416, 6, 26],⟨areaIndex (4,5,7),true,(131841/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(131841/1000000)⟩, ⟨areaIndex (1,2,7),false,(174173/500000)⟩, ⟨areaIndex (0,1,7),true,(2963/15625)⟩,
   ⟨areaIndex (3,4,8),true,(26777/250000)⟩, ⟨areaIndex (1,2,3),true,(80963/500000)⟩, ⟨areaIndex (3,5,7),true,(85683/250000)⟩,
   ⟨areaIndex (3,4,9),true,(203643/500000)⟩, ⟨areaIndex (3,4,7),true,(165733/500000)⟩, ⟨areaIndex (2,5,9),true,(348869/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(315291/1000000)⟩, ⟨areaIndex (2,3,8),false,(433649/1000000)⟩, ⟨areaIndex (2,3,5),true,(389889/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 62,[70, 3, 64, 15, 32],⟨areaIndex (0,4,8),true,(14437/50000)⟩⟩, .regular ⟨.polynomial 109,[34, 423, 435, 14, 46],⟨areaIndex (5,7,8),true,(139581/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[20, 411, 66, 26, 44],⟨areaIndex (2,3,8),true,(12527/40000)⟩⟩, .regular ⟨.polynomial 98,[67, 408, 2, 412, 45],⟨areaIndex (3,4,8),true,(28013/250000)⟩⟩,
   .regular ⟨.polynomial 111,[50, 407, 19, 42, 43],⟨areaIndex (1,8,9),true,(20883/62500)⟩⟩, .regular ⟨.polynomial 112,[2, 408, 43, 1, 44],⟨areaIndex (3,8,9),true,(14197/62500)⟩⟩,
   .regular ⟨.polynomial 64,[30, 409, 44, 411, 45],⟨areaIndex (5,8,9),true,(239729/1000000)⟩⟩, .regular ⟨.polynomial 113,[11, 92, 18, 9, 62, 446, 397],⟨areaIndex (0,2,7),true,(211107/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 442, 4, 10, 23, 447, 40],⟨areaIndex (0,4,7),true,(52367/200000)⟩⟩, .regular ⟨.polynomial 19,[25, 443, 418, 11, 22, 448, 40],⟨areaIndex (1,3,8),true,(80551/250000)⟩⟩,
   .regular ⟨.polynomial 114,[4, 12, 5, 449, 87, 444, 42],⟨areaIndex (0,7,9),true,(216083/1000000)⟩⟩, .regular ⟨.polynomial 66,[22, 445, 420, 3, 35, 450, 42],⟨areaIndex (2,3,8),true,(165529/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(165529/500000)⟩, ⟨areaIndex (0,7,9),true,(216083/1000000)⟩, ⟨areaIndex (1,3,8),true,(80551/250000)⟩,
   ⟨areaIndex (0,4,7),true,(52367/200000)⟩, ⟨areaIndex (0,2,7),true,(211107/1000000)⟩, ⟨areaIndex (5,8,9),true,(239729/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14197/62500)⟩, ⟨areaIndex (1,8,9),true,(20883/62500)⟩, ⟨areaIndex (3,4,8),true,(28013/250000)⟩,
   ⟨areaIndex (2,3,8),true,(12527/40000)⟩, ⟨areaIndex (5,7,8),true,(139581/1000000)⟩, ⟨areaIndex (0,4,8),true,(14437/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 66,[23, 446, 421, 4, 36, 451, 22],⟨areaIndex (0,5,7),true,(147037/500000)⟩⟩, .regular ⟨.polynomial 67,[422, 2, 6, 452, 69, 447, 44],⟨areaIndex (3,8,9),true,(235641/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[35, 436, 10, 16, 78, 438, 57],⟨areaIndex (1,3,7),true,(14079/50000)⟩⟩, .regular ⟨.polynomial 25,[81, 437, 432, 85, 2, 61, 55],⟨areaIndex (0,2,7),true,(43217/200000)⟩⟩,
   .regular ⟨.polynomial 100,[36, 92, 425, 84, 80, 25, 65],⟨areaIndex (0,5,8),true,(180213/500000)⟩⟩, .regular ⟨.polynomial 101,[437, 441, 94, 435, 446, 24, 52],⟨areaIndex (1,2,3),true,(169781/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[74, 436, 26, 25, 438, 18, 357],⟨areaIndex (4,7,9),true,(194353/1000000)⟩⟩, .regular ⟨.polynomial 70,[1, 422, 439, 34, 448, 15, 58],⟨areaIndex (1,3,9),true,(246867/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31, 423, 28, 16, 440, 425, 404],⟨areaIndex (2,4,8),true,(146963/1000000)⟩⟩, .regular ⟨.polynomial 86,[460, 424, 455, 27, 85, 2, 414],⟨areaIndex (3,7,8),true,(118971/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[472, 424, 451, 9, 95, 439, 34],⟨areaIndex (0,2,9),true,(84183/500000)⟩⟩, .regular ⟨.polynomial 102,[25, 14, 37],⟨areaIndex (0,1,4),true,(272851/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(272851/1000000)⟩, ⟨areaIndex (0,2,9),true,(84183/500000)⟩, ⟨areaIndex (3,7,8),true,(118971/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146963/1000000)⟩, ⟨areaIndex (1,3,9),true,(246867/1000000)⟩, ⟨areaIndex (4,7,9),true,(194353/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(169781/1000000)⟩, ⟨areaIndex (0,5,8),true,(180213/500000)⟩, ⟨areaIndex (0,2,7),true,(43217/200000)⟩,
   ⟨areaIndex (1,3,7),true,(14079/50000)⟩, ⟨areaIndex (3,8,9),true,(235641/1000000)⟩, ⟨areaIndex (0,5,7),true,(147037/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 88,[94, 7, 64],⟨areaIndex (0,1,5),true,(182629/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 459, 447],⟨areaIndex (0,1,8),true,(23477/62500)⟩⟩,
   .regular ⟨.polynomial 33,[10, 17, 444],⟨areaIndex (0,2,4),true,(14273/25000)⟩⟩, .regular ⟨.polynomial 115,[91, 10, 436],⟨areaIndex (0,3,5),true,(75097/100000)⟩⟩,
   .regular ⟨.polynomial 74,[467, 462, 6],⟨areaIndex (0,3,8),true,(304971/1000000)⟩⟩, .regular ⟨.polynomial 116,[20, 60, 55],⟨areaIndex (0,4,5),false,(382999/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[17, 19, 432],⟨areaIndex (0,5,9),true,(603157/1000000)⟩⟩, .regular ⟨.polynomial 118,[32, 16, 58],⟨areaIndex (1,2,3),false,(542341/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 47, 28],⟨areaIndex (1,3,4),true,(45817/62500)⟩⟩, .regular ⟨.polynomial 35,[424, 48, 29],⟨areaIndex (1,3,8),false,(217501/500000)⟩⟩,
   .regular ⟨.polynomial 76,[24, 47, 443],⟨areaIndex (1,3,5),true,(160469/200000)⟩⟩, .regular ⟨.polynomial 90,[89, 457, 33],⟨areaIndex (1,5,8),true,(194267/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(194267/500000)⟩, ⟨areaIndex (1,3,5),true,(160469/200000)⟩, ⟨areaIndex (1,3,8),false,(217501/500000)⟩,
   ⟨areaIndex (1,3,4),true,(45817/62500)⟩, ⟨areaIndex (1,2,3),false,(542341/1000000)⟩, ⟨areaIndex (0,5,9),true,(603157/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(382999/1000000)⟩, ⟨areaIndex (0,3,8),true,(304971/1000000)⟩, ⟨areaIndex (0,3,5),true,(75097/100000)⟩,
   ⟨areaIndex (0,2,4),true,(14273/25000)⟩, ⟨areaIndex (0,1,8),true,(23477/62500)⟩, ⟨areaIndex (0,1,5),true,(182629/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[24, 15, 32],⟨areaIndex (2,3,4),true,(590073/1000000)⟩⟩, .regular ⟨.polynomial 91,[25, 61, 446],⟨areaIndex (2,3,5),true,(804409/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[456, 455, 38],⟨areaIndex (2,4,5),true,(317841/1000000)⟩⟩, .support 94 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [26, 91] ⟨areaIndex (1,5,7),true,(173229/1000000)⟩,
   .regular ⟨.polynomial 80,[15],⟨areaIndex (0,4,5),true,(182629/1000000)⟩⟩, .regular ⟨.polynomial 80,[11],⟨areaIndex (0,1,5),false,(382999/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4],⟨areaIndex (3,4,5),false,(195591/1000000)⟩⟩, .regular ⟨.polynomial 43,[6],⟨areaIndex (2,4,5),false,(409927/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5],⟨areaIndex (2,3,4),false,(682159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[90, 467, 479, 47, 17, 10, 454],⟨areaIndex (3,5,7),true,(44137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[91, 468, 480, 48, 17, 36],⟨areaIndex (3,7,8),true,(119303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[92, 469, 481, 49, 30, 11],⟨areaIndex (5,7,8),true,(14247/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(14247/100000)⟩, ⟨areaIndex (3,7,8),true,(119303/1000000)⟩, ⟨areaIndex (3,5,7),true,(44137/125000)⟩,
   ⟨areaIndex (2,3,4),false,(682159/1000000)⟩, ⟨areaIndex (2,4,5),false,(409927/1000000)⟩, ⟨areaIndex (3,4,5),false,(195591/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(382999/1000000)⟩, ⟨areaIndex (0,4,5),true,(182629/1000000)⟩, ⟨areaIndex (1,5,7),true,(173229/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(317841/1000000)⟩, ⟨areaIndex (2,3,5),true,(804409/1000000)⟩, ⟨areaIndex (2,3,4),true,(590073/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[92, 71, 482, 32, 7, 9, 453],⟨areaIndex (4,5,7),true,(69761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[444, 45, 48, 20, 499, 31, 66],⟨areaIndex (1,2,8),true,(20721/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[444, 459, 33, 21, 451, 8],⟨areaIndex (0,1,8),false,(118543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[445, 460, 34, 22, 445],⟨areaIndex (0,5,8),false,(479171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[446, 461, 35, 23, 27, 442],⟨areaIndex (1,5,8),false,(130087/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[447, 462, 36, 24, 26, 8, 14],⟨areaIndex (2,4,8),false,(201613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[448, 463, 37, 25, 31, 474, 62],⟨areaIndex (2,8,9),true,(189953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[448, 36, 44, 46, 505, 72, 484],⟨areaIndex (1,2,7),true,(30151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[448, 458, 45, 43, 55, 461, 459],⟨areaIndex (4,7,8),true,(113753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[448, 53, 72, 47, 32, 29, 16],⟨areaIndex (0,5,8),true,(383403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, true⟩,[449, 54, 73, 48, 26, 13],⟨areaIndex (2,3,8),false,(84531/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[6, 11, 481, 19, 17, 7],⟨areaIndex (0,5,7),false,(367199/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(367199/1000000)⟩, ⟨areaIndex (2,3,8),false,(84531/200000)⟩, ⟨areaIndex (0,5,8),true,(383403/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(113753/1000000)⟩, ⟨areaIndex (1,2,7),true,(30151/200000)⟩, ⟨areaIndex (2,8,9),true,(189953/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(201613/1000000)⟩, ⟨areaIndex (1,5,8),false,(130087/250000)⟩, ⟨areaIndex (0,5,8),false,(479171/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(118543/250000)⟩, ⟨areaIndex (1,2,8),true,(20721/100000)⟩, ⟨areaIndex (4,5,7),true,(69761/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 12, 482, 20, 42, 22, 48],⟨areaIndex (2,3,7),true,(5264/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[8, 13, 483, 21, 490, 69, 6],⟨areaIndex (2,7,9),true,(171007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[17, 58, 41, 50, 18, 19],⟨areaIndex (4,5,8),false,(16481/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,8, false⟩,[19, 14, 480, 481, 9, 0],⟨areaIndex (4,7,8),false,(36881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[449, 467, 50, 60, 26, 25, 72],⟨areaIndex (2,5,8),true,(390407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[450, 468, 51, 61, 4, 483, 3],⟨areaIndex (2,7,8),true,(34949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[451, 469, 52, 62, 20, 17, 468],⟨areaIndex (5,7,8),true,(36337/250000)⟩⟩, .regular ⟨.polynomial 0,[501, 10],⟨areaIndex (0,3,4),true,(713603/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 502, 490],⟨areaIndex (0,1,7),false,(72043/250000)⟩⟩, .regular ⟨.polynomial 95,[53, 503, 3],⟨areaIndex (0,2,8),true,(448881/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 12, 479],⟨areaIndex (0,3,5),true,(390687/500000)⟩⟩, .regular ⟨.polynomial 82,[510, 505, 24],⟨areaIndex (0,3,8),true,(305303/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(305303/1000000)⟩, ⟨areaIndex (0,3,5),true,(390687/500000)⟩, ⟨areaIndex (0,2,8),true,(448881/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(72043/250000)⟩, ⟨areaIndex (0,3,4),true,(713603/1000000)⟩, ⟨areaIndex (5,7,8),true,(36337/250000)⟩,
   ⟨areaIndex (2,7,8),true,(34949/250000)⟩, ⟨areaIndex (2,5,8),true,(390407/1000000)⟩, ⟨areaIndex (4,7,8),false,(36881/250000)⟩,
   ⟨areaIndex (4,5,8),false,(16481/100000)⟩, ⟨areaIndex (2,7,9),true,(171007/1000000)⟩, ⟨areaIndex (2,3,7),true,(5264/15625)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[16, 496, 490],⟨areaIndex (1,2,4),true,(67351/200000)⟩⟩, .regular ⟨.polynomial 107,[58, 33, 27],⟨areaIndex (1,3,5),true,(161581/200000)⟩⟩,
   .regular ⟨.polynomial 48,[498, 496, 17],⟨areaIndex (1,4,8),true,(299753/1000000)⟩⟩, .regular ⟨.polynomial 50,[35, 497, 8],⟨areaIndex (1,5,8),true,(411577/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 498, 9],⟨areaIndex (1,5,7),false,(141/500)⟩⟩, .regular ⟨.polynomial 51,[65, 12, 486],⟨areaIndex (2,3,5),true,(162893/200000)⟩⟩,
   .regular ⟨.polynomial 52,[496, 495, 29],⟨areaIndex (2,4,5),true,(162761/500000)⟩⟩, .regular ⟨.polynomial 53,[496, 17, 481],⟨areaIndex (2,5,9),true,(357007/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[76, 33, 23],⟨areaIndex (3,4,7),true,(86277/250000)⟩⟩, .regular ⟨.polynomial 56,[490, 34, 14],⟨areaIndex (3,5,7),true,(357651/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 62, 511, 49, 471],⟨areaIndex (1,2,3),true,(35047/200000)⟩⟩, .regular ⟨.polynomial 60,[46, 3, 503, 4, 422],⟨areaIndex (2,4,9),true,(132819/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(132819/500000)⟩, ⟨areaIndex (1,2,3),true,(35047/200000)⟩, ⟨areaIndex (3,5,7),true,(357651/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(86277/250000)⟩, ⟨areaIndex (2,5,9),true,(357007/1000000)⟩, ⟨areaIndex (2,4,5),true,(162761/500000)⟩,
   ⟨areaIndex (2,3,5),true,(162893/200000)⟩, ⟨areaIndex (1,5,7),false,(141/500)⟩, ⟨areaIndex (1,5,8),true,(411577/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(299753/1000000)⟩, ⟨areaIndex (1,3,5),true,(161581/200000)⟩, ⟨areaIndex (1,2,4),true,(67351/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 11,[60, 80, 16, 9, 475],⟨areaIndex (0,4,8),true,(11561/40000)⟩⟩, .regular ⟨.polynomial 119,[58, 488, 0, 1, 478],⟨areaIndex (2,4,8),true,(74031/500000)⟩⟩,
   .regular ⟨.polynomial 120,[7, 489, 2, 491, 32],⟨areaIndex (4,5,9),true,(27269/100000)⟩⟩, .regular ⟨.polynomial 13,[78, 509, 521, 511, 23],⟨areaIndex (0,1,7),true,(22369/100000)⟩⟩,
   .regular ⟨.polynomial 121,[75, 510, 522, 48, 19],⟨areaIndex (5,7,8),true,(150809/1000000)⟩⟩, .regular ⟨.polynomial 122,[528, 0, 523, 7, 29],⟨areaIndex (3,7,8),true,(16097/125000)⟩⟩,
   .regular ⟨.polynomial 62,[64, 86, 18, 15, 56],⟨areaIndex (0,4,8),true,(153569/500000)⟩⟩, .regular ⟨.polynomial 123,[0, 513, 525, 16, 27],⟨areaIndex (0,1,8),true,(382587/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[1, 514, 526, 17, 41],⟨areaIndex (4,7,8),true,(11903/100000)⟩⟩, .regular ⟨.polynomial 110,[23, 502, 21, 28, 41],⟨areaIndex (2,3,8),true,(83967/250000)⟩⟩,
   .regular ⟨.polynomial 98,[22, 499, 3, 503, 42],⟨areaIndex (3,4,8),true,(23773/200000)⟩⟩, .regular ⟨.polynomial 111,[45, 498, 20, 40, 41],⟨areaIndex (1,8,9),true,(188999/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(188999/500000)⟩, ⟨areaIndex (3,4,8),true,(23773/200000)⟩, ⟨areaIndex (2,3,8),true,(83967/250000)⟩,
   ⟨areaIndex (4,7,8),true,(11903/100000)⟩, ⟨areaIndex (0,1,8),true,(382587/1000000)⟩, ⟨areaIndex (0,4,8),true,(153569/500000)⟩,
   ⟨areaIndex (3,7,8),true,(16097/125000)⟩, ⟨areaIndex (5,7,8),true,(150809/1000000)⟩, ⟨areaIndex (0,1,7),true,(22369/100000)⟩,
   ⟨areaIndex (4,5,9),true,(27269/100000)⟩, ⟨areaIndex (2,4,8),true,(74031/500000)⟩, ⟨areaIndex (0,4,8),true,(11561/40000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 124,[13, 530, 2, 8, 46, 535, 62],⟨areaIndex (0,2,7),true,(63619/250000)⟩⟩, .regular ⟨.polynomial 19,[23, 531, 506, 9, 21, 536, 37],⟨areaIndex (1,3,8),true,(36551/100000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 532, 507, 1, 33, 537, 39],⟨areaIndex (0,5,7),true,(321111/1000000)⟩⟩, .regular ⟨.polynomial 125,[58, 3, 12, 7, 68, 24, 46],⟨areaIndex (0,4,9),true,(680619/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[29, 14, 509, 73, 28, 21, 55],⟨areaIndex (0,5,8),true,(393119/1000000)⟩⟩, .regular ⟨.polynomial 126,[504, 23, 46, 515, 17, 510, 47],⟨areaIndex (3,5,9),true,(585851/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[23, 12, 519, 7, 520, 511, 43],⟨areaIndex (4,5,7),true,(145799/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 521, 23, 22, 523, 0, 442],⟨areaIndex (4,7,9),true,(210859/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[33, 507, 513, 4, 32, 17, 52],⟨areaIndex (3,4,9),true,(91499/200000)⟩⟩, .regular ⟨.polynomial 86,[544, 508, 539, 0, 33, 1, 498],⟨areaIndex (3,7,8),true,(131759/1000000)⟩⟩,
   .regular ⟨.polynomial 129,[18, 7, 29],⟨areaIndex (0,1,5),true,(262801/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 541, 529],⟨areaIndex (0,1,8),true,(40969/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(40969/100000)⟩, ⟨areaIndex (0,1,5),true,(262801/1000000)⟩, ⟨areaIndex (3,7,8),true,(131759/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(91499/200000)⟩, ⟨areaIndex (4,7,9),true,(210859/1000000)⟩, ⟨areaIndex (4,5,7),true,(145799/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(585851/1000000)⟩, ⟨areaIndex (0,5,8),true,(393119/1000000)⟩, ⟨areaIndex (0,4,9),true,(680619/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(321111/1000000)⟩, ⟨areaIndex (1,3,8),true,(36551/100000)⟩, ⟨areaIndex (0,2,7),true,(63619/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 115,[36, 7, 517],⟨areaIndex (0,3,5),true,(395711/500000)⟩⟩, .regular ⟨.polynomial 74,[548, 543, 3],⟨areaIndex (0,3,8),true,(317759/1000000)⟩⟩,
   .regular ⟨.polynomial 130,[534, 532, 17],⟨areaIndex (1,4,8),true,(30503/100000)⟩⟩, .regular ⟨.polynomial 80,[4],⟨areaIndex (0,4,5),true,(262801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[507, 17, 21, 2, 3, 0],⟨areaIndex (0,5,8),true,(398203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[507, 522, 0, 3, 508, 1],⟨areaIndex (0,4,8),false,(42609/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(42609/125000)⟩, ⟨areaIndex (0,5,8),true,(398203/1000000)⟩, ⟨areaIndex (0,4,5),true,(262801/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30503/100000)⟩, ⟨areaIndex (0,3,8),true,(317759/1000000)⟩, ⟨areaIndex (0,3,5),true,(395711/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def zeroTest : BaryTest := ⟨(1,3,4), 8,0,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (1,3,4),false,(16917397833/20000000000)⟩, ⟨areaIndex (3,4,8),true,(23773/200000)⟩, ⟨areaIndex (1,4,8),true,(30503/100000)⟩,
   ⟨areaIndex (1,3,8),true,(36551/100000)⟩, ⟨areaIndex (0,1,8),true,(40969/100000)⟩, ⟨areaIndex (0,3,8),true,(317759/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(42609/125000)⟩]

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
  have hsub : zeroInputs.all (state41.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-1487003627901/704891576375000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppmmpStage0
