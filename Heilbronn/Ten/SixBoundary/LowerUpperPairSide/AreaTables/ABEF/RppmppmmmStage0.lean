module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppmmmStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(572806332863/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(409149613/500000000)⟩, ⟨areaIndex (3,4,9),false,(335744904167/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(124438165101/200000000000)⟩, ⟨areaIndex (2,3,5),false,(957538711/1000000000)⟩, ⟨areaIndex (1,4,9),false,(86346265047/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(170661056951/250000000000)⟩, ⟨areaIndex (1,3,5),false,(493981133/500000000)⟩, ⟨areaIndex (1,3,4),false,(16917397833/20000000000)⟩,
   ⟨areaIndex (1,2,3),false,(341014767/500000000)⟩, ⟨areaIndex (0,4,9),false,(438571/500000)⟩, ⟨areaIndex (0,3,9),false,(392071/500000)⟩,
   ⟨areaIndex (0,3,5),false,(438571/500000)⟩, ⟨areaIndex (0,3,4),false,(205035395801/250000000000)⟩, ⟨areaIndex (0,2,4),false,(421463447221/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(2081261827/2500000000)⟩, ⟨areaIndex (0,1,8),false,(113970006371/200000000000)⟩, ⟨areaIndex (0,1,5),false,(48226582873/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(62422889743/100000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(7090769793/40000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(173639015253/500000000000)⟩,
   ⟨areaIndex (0,4,5),true,(102760526341/1000000000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(250597852791/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(3814572107/10000000000)⟩, ⟨areaIndex (0,2,3),true,(65465640749/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(13653734953/100000000000)⟩, ⟨areaIndex (0,1,3),true,(20283207247/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (572806332863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (124438165101/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (86346265047/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (170661056951/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (392071/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (173639015253/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3814572107/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 2 1 3 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 3 1 4 5 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 7 1 3 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 1 3 5 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 7 1 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 7 3 5 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 4 0 3 5 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 4 0 3 5 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 3 5 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 7 1 2 3 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 7 2 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 2 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 9 0 1 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 0 2 4 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 5 9 1 2 4 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 8 0 1 3 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 0 3 4 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 1 3 5 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 0 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,1,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,2,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,3,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,2,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,4,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,4,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (4,5,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (5,7,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,1,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,2,4) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,2,8) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,8,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (1,2,4) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,5,8) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (2,4,5) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,5,8) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (5,8,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨9,2,3,4,7⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 0 7 2 3 5 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 1 7 0 3 4 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 8 2 3 5 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 1 8 3 5 7 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 8 3 5 7 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 3 7 1 2 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 4 8 1 2 3 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 4 9 0 3 7 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 5 7 0 1 3 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 5 9 0 2 7 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 7 8 0 1 2 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (0,1,5,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (0,3,7,8)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (1,3,5,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (1,4,7,8)

def clause93 : Clause := [(relation93.index facts true).getD []]

def terms94 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms95 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause95 : Clause := [(terms95.index facts).getD []]

theorem clause95_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause95).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms95 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms95,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation96 : Relation := .fan (0,3,8) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (1,4,8) 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (3,4,9) 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (3,5,7) 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨9,0,1,2,7⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 2 7 0 3 5 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 4 9 0 5 7 8

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 5 7 1 2 3 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (3,5,8,9)

def clause110 : Clause := [(relation110.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   clause94_holds S hs,
   clause95_holds S hs,
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 52],⟨areaIndex (5,7,8),false,(69323/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 26],⟨areaIndex (7,8,9),false,(4369/20000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 57, 29],⟨areaIndex (0,5,8),false,(252571/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 46, 33],⟨areaIndex (1,3,8),false,(47387/100000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 32, 24],⟨areaIndex (3,7,9),false,(4463/10000)⟩⟩, .regular ⟨.polynomial 5,[6, 32, 24],⟨areaIndex (3,8,9),false,(4463/10000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 53, 71, 57, 24],⟨areaIndex (1,2,5),true,(469/4000)⟩⟩, .regular ⟨.polynomial 7,[57, 53, 56, 55, 12],⟨areaIndex (1,2,3),true,(104797/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 48, 57, 49, 17],⟨areaIndex (2,5,9),true,(5531/50000)⟩⟩, .regular ⟨.polynomial 9,[76, 39, 64, 57, 22],⟨areaIndex (1,3,8),true,(31811/125000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 37, 65, 51, 22],⟨areaIndex (2,3,8),true,(24851/100000)⟩⟩, .regular ⟨.polynomial 11,[73, 37, 68, 51, 15],⟨areaIndex (0,3,9),true,(51439/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(51439/200000)⟩, ⟨areaIndex (2,3,8),true,(24851/100000)⟩, ⟨areaIndex (1,3,8),true,(31811/125000)⟩,
   ⟨areaIndex (2,5,9),true,(5531/50000)⟩, ⟨areaIndex (1,2,3),true,(104797/1000000)⟩, ⟨areaIndex (1,2,5),true,(469/4000)⟩,
   ⟨areaIndex (3,8,9),false,(4463/10000)⟩, ⟨areaIndex (3,7,9),false,(4463/10000)⟩, ⟨areaIndex (1,3,8),false,(47387/100000)⟩,
   ⟨areaIndex (0,5,8),false,(252571/500000)⟩, ⟨areaIndex (7,8,9),false,(4369/20000)⟩, ⟨areaIndex (5,7,8),false,(69323/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 39, 67, 44, 24],⟨areaIndex (3,4,8),true,(103163/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 39, 1, 40, 25],⟨areaIndex (3,8,9),true,(49603/200000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 40, 61, 54, 18],⟨areaIndex (1,3,9),true,(71679/500000)⟩⟩, .regular ⟨.polynomial 15,[81, 2, 73, 58, 23],⟨areaIndex (0,4,8),true,(245559/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 36, 69, 44, 17],⟨areaIndex (0,5,7),true,(98639/500000)⟩⟩, .regular ⟨.polynomial 17,[14, 18, 70, 44, 74],⟨areaIndex (5,8,9),false,(549079/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 44, 65, 9, 22],⟨areaIndex (1,5,9),true,(82577/500000)⟩⟩, .regular ⟨.polynomial 19,[66, 39, 0, 47, 20],⟨areaIndex (1,5,7),true,(67591/500000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 40, 11, 48, 21],⟨areaIndex (2,5,7),true,(116589/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 63, 73, 1, 20],⟨areaIndex (0,1,7),true,(55751/500000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 42, 50, 44, 17],⟨areaIndex (4,5,7),true,(29069/250000)⟩⟩, .regular ⟨.polynomial 23,[82, 49, 76, 63, 34],⟨areaIndex (2,5,9),true,(15437/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(15437/125000)⟩, ⟨areaIndex (4,5,7),true,(29069/250000)⟩, ⟨areaIndex (0,1,7),true,(55751/500000)⟩,
   ⟨areaIndex (2,5,7),true,(116589/1000000)⟩, ⟨areaIndex (1,5,7),true,(67591/500000)⟩, ⟨areaIndex (1,5,9),true,(82577/500000)⟩,
   ⟨areaIndex (5,8,9),false,(549079/1000000)⟩, ⟨areaIndex (0,5,7),true,(98639/500000)⟩, ⟨areaIndex (0,4,8),true,(245559/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(71679/500000)⟩, ⟨areaIndex (3,8,9),true,(49603/200000)⟩, ⟨areaIndex (3,4,8),true,(103163/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19, 24, 53, 44, 50],⟨areaIndex (4,7,9),false,(13239/40000)⟩⟩, .regular ⟨.polynomial 25,[72, 84, 51, 93, 10, 85, 40],⟨areaIndex (1,5,9),true,(3097/15625)⟩⟩,
   .regular ⟨.polynomial 26,[71, 81, 50, 93, 69, 83, 39],⟨areaIndex (1,5,8),true,(39349/125000)⟩⟩, .regular ⟨.polynomial 27,[75, 79, 14, 5, 70, 83, 23],⟨areaIndex (0,4,7),true,(215231/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 80, 55, 6, 1, 84, 24],⟨areaIndex (0,5,7),true,(27483/125000)⟩⟩, .regular ⟨.polynomial 29,[55, 7, 3, 85, 14, 0, 36],⟨areaIndex (0,7,9),true,(64443/500000)⟩⟩,
   .regular ⟨.polynomial 30,[57, 0, 49, 86, 56, 82, 24],⟨areaIndex (0,5,7),true,(229611/1000000)⟩⟩, .regular ⟨.polynomial 31,[88, 74, 58, 97, 86, 76, 39],⟨areaIndex (0,5,8),true,(302389/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[89, 69, 59, 93, 87, 71, 29],⟨areaIndex (2,3,4),true,(11003/31250)⟩⟩, .regular ⟨.polynomial 33,[61, 69, 53, 0, 59, 71, 36],⟨areaIndex (3,7,9),true,(12379/62500)⟩⟩,
   .regular ⟨.polynomial 34,[74, 78, 19, 72, 83, 65, 9],⟨areaIndex (1,2,3),true,(144809/1000000)⟩⟩, .regular ⟨.polynomial 35,[61, 73, 11, 66, 75, 12, 39],⟨areaIndex (4,7,9),true,(2867/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2867/25000)⟩, ⟨areaIndex (1,2,3),true,(144809/1000000)⟩, ⟨areaIndex (3,7,9),true,(12379/62500)⟩,
   ⟨areaIndex (2,3,4),true,(11003/31250)⟩, ⟨areaIndex (0,5,8),true,(302389/1000000)⟩, ⟨areaIndex (0,5,7),true,(229611/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(64443/500000)⟩, ⟨areaIndex (0,5,7),true,(27483/125000)⟩, ⟨areaIndex (0,4,7),true,(215231/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(39349/125000)⟩, ⟨areaIndex (1,5,9),true,(3097/15625)⟩, ⟨areaIndex (4,7,9),false,(13239/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[77, 57, 12, 23, 76, 60, 37],⟨areaIndex (2,4,8),true,(105011/1000000)⟩⟩, .regular ⟨.polynomial 37,[79, 90, 89, 11, 101, 57, 19],⟨areaIndex (0,1,7),true,(69823/500000)⟩⟩,
   .regular ⟨.polynomial 38,[99, 58, 76, 91, 10, 14, 38],⟨areaIndex (0,2,7),true,(164719/1000000)⟩⟩, .regular ⟨.polynomial 39,[89, 59, 77, 13, 83, 15, 39],⟨areaIndex (1,2,7),true,(97529/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 92, 28, 82, 103, 65, 38],⟨areaIndex (0,1,3),true,(105059/500000)⟩⟩, .regular ⟨.polynomial 41,[73, 93, 95, 66, 98, 64, 54],⟨areaIndex (5,7,8),true,(50447/500000)⟩⟩,
   .regular ⟨.polynomial 42,[68, 84, 16, 67, 27, 0, 49],⟨areaIndex (7,8,9),true,(49313/500000)⟩⟩, .regular ⟨.polynomial 43,[105, 63, 100, 77, 103, 9, 47],⟨areaIndex (0,7,9),true,(4521/31250)⟩⟩,
   .regular ⟨.polynomial 44,[6, 96, 86],⟨areaIndex (0,1,8),true,(162823/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 17, 83],⟨areaIndex (0,2,4),true,(9459/20000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 98, 81],⟨areaIndex (0,2,8),true,(350719/1000000)⟩⟩, .regular ⟨.polynomial 47,[60, 102, 34],⟨areaIndex (0,4,8),false,(437979/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(437979/1000000)⟩, ⟨areaIndex (0,2,8),true,(350719/1000000)⟩, ⟨areaIndex (0,2,4),true,(9459/20000)⟩,
   ⟨areaIndex (0,1,8),true,(162823/500000)⟩, ⟨areaIndex (0,7,9),true,(4521/31250)⟩, ⟨areaIndex (7,8,9),true,(49313/500000)⟩,
   ⟨areaIndex (5,7,8),true,(50447/500000)⟩, ⟨areaIndex (0,1,3),true,(105059/500000)⟩, ⟨areaIndex (1,2,7),true,(97529/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(164719/1000000)⟩, ⟨areaIndex (0,1,7),true,(69823/500000)⟩, ⟨areaIndex (2,4,8),true,(105011/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[100, 4, 5],⟨areaIndex (0,8,9),true,(168149/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 93, 87],⟨areaIndex (1,2,4),true,(283529/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[58, 40, 37],⟨areaIndex (1,4,8),false,(488219/1000000)⟩⟩, .regular ⟨.polynomial 50,[59, 94, 38],⟨areaIndex (1,3,8),false,(463707/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 94, 10],⟨areaIndex (1,5,8),true,(82269/250000)⟩⟩, .regular ⟨.polynomial 52,[42, 16, 40],⟨areaIndex (2,3,4),true,(114171/250000)⟩⟩,
   .regular ⟨.polynomial 53,[92, 33, 31],⟨areaIndex (2,4,5),true,(65173/200000)⟩⟩, .regular ⟨.polynomial 54,[42, 41, 76],⟨areaIndex (3,4,9),true,(222089/500000)⟩⟩,
   .regular ⟨.polynomial 55,[33, 20, 76],⟨areaIndex (4,5,9),true,(80989/250000)⟩⟩, .regular ⟨.polynomial 56,[15, 77, 14],⟨areaIndex (5,8,9),true,(7313/25000)⟩⟩,
   .support 57 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [13, 7] ⟨areaIndex (0,1,4),true,(170233/1000000)⟩, .regular ⟨.polynomial 58,[24],⟨areaIndex (1,2,5),true,(144809/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(144809/1000000)⟩, ⟨areaIndex (0,1,4),true,(170233/1000000)⟩, ⟨areaIndex (5,8,9),true,(7313/25000)⟩,
   ⟨areaIndex (4,5,9),true,(80989/250000)⟩, ⟨areaIndex (3,4,9),true,(222089/500000)⟩, ⟨areaIndex (2,4,5),true,(65173/200000)⟩,
   ⟨areaIndex (2,3,4),true,(114171/250000)⟩, ⟨areaIndex (1,5,8),true,(82269/250000)⟩, ⟨areaIndex (1,3,8),false,(463707/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(488219/1000000)⟩, ⟨areaIndex (1,2,4),true,(283529/1000000)⟩, ⟨areaIndex (0,8,9),true,(168149/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 59,[92],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 60,[7],⟨areaIndex (2,4,5),false,(135829/250000)⟩⟩,
   .regular ⟨.polynomial 60,[7],⟨areaIndex (2,3,4),false,(134827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[79, 105, 115, 25, 121, 111, 50],⟨areaIndex (3,4,7),true,(296013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[80, 106, 116, 26, 121, 111, 91],⟨areaIndex (3,5,7),true,(289167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[81, 107, 117, 27, 33, 12],⟨areaIndex (5,7,8),true,(20611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[80, 104, 38, 27, 17, 99, 87],⟨areaIndex (7,8,9),true,(119843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[80, 54, 51, 122, 78, 77],⟨areaIndex (0,8,9),false,(184741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[81, 55, 52, 123, 136, 33, 18],⟨areaIndex (1,2,8),true,(173327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[82, 56, 53, 124, 28, 117],⟨areaIndex (1,3,8),true,(131259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[82, 97, 38, 125, 88, 87],⟨areaIndex (0,1,8),false,(512889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[83, 98, 39, 126, 12, 79, 116],⟨areaIndex (1,4,8),false,(206349/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(206349/500000)⟩, ⟨areaIndex (0,1,8),false,(512889/1000000)⟩, ⟨areaIndex (1,3,8),true,(131259/500000)⟩,
   ⟨areaIndex (1,2,8),true,(173327/1000000)⟩, ⟨areaIndex (0,8,9),false,(184741/250000)⟩, ⟨areaIndex (7,8,9),true,(119843/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(20611/200000)⟩, ⟨areaIndex (3,5,7),true,(289167/1000000)⟩, ⟨areaIndex (3,4,7),true,(296013/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(134827/200000)⟩, ⟨areaIndex (2,4,5),false,(135829/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[84, 99, 40, 127, 137, 79],⟨areaIndex (1,5,8),false,(559103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[85, 100, 41, 128, 27, 10, 18],⟨areaIndex (2,4,8),false,(58609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[86, 101, 42, 129, 134, 13],⟨areaIndex (2,5,8),false,(61971/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[87, 102, 43, 130, 134, 115, 51],⟨areaIndex (2,8,9),true,(1027/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[88, 103, 44, 131, 129, 77],⟨areaIndex (5,8,9),false,(86887/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[9, 10, 33, 129, 131, 101, 20],⟨areaIndex (4,5,7),true,(123649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[86, 65, 121, 8, 19, 136],⟨areaIndex (0,4,8),true,(249669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[6, 13, 121, 59, 96, 76],⟨areaIndex (0,5,7),false,(208451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[7, 14, 122, 60, 7],⟨areaIndex (1,5,7),false,(45381/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 15, 123, 61, 46, 122, 70],⟨areaIndex (2,3,7),true,(261233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[9, 16, 124, 62, 131, 58, 6],⟨areaIndex (2,7,9),true,(100417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[20, 70, 46, 72, 98, 97],⟨areaIndex (0,2,8),false,(712311/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(712311/1000000)⟩, ⟨areaIndex (2,7,9),true,(100417/1000000)⟩, ⟨areaIndex (2,3,7),true,(261233/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(45381/125000)⟩, ⟨areaIndex (0,5,7),false,(208451/500000)⟩, ⟨areaIndex (0,4,8),true,(249669/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(123649/1000000)⟩, ⟨areaIndex (5,8,9),false,(86887/200000)⟩, ⟨areaIndex (2,8,9),true,(1027/10000)⟩,
   ⟨areaIndex (2,5,8),false,(61971/125000)⟩, ⟨areaIndex (2,4,8),false,(58609/250000)⟩, ⟨areaIndex (1,5,8),false,(559103/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[21, 71, 47, 73, 143, 95, 94],⟨areaIndex (0,8,9),false,(142839/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[23, 7, 64, 123, 125, 29, 111],⟨areaIndex (3,7,9),true,(4238/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[24, 8, 65, 124, 10, 107, 28],⟨areaIndex (7,8,9),true,(129359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 21, 122, 66, 155, 152, 42],⟨areaIndex (0,1,7),true,(147711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[90, 109, 74, 75, 6, 126, 5],⟨areaIndex (2,7,8),true,(117439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,5, true⟩,[90, 109, 3, 24, 136, 63],⟨areaIndex (1,5,7),true,(29783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[91, 110, 4, 25, 29, 130],⟨areaIndex (2,3,7),false,(28159/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[92, 111, 5, 26, 132, 67],⟨areaIndex (2,5,7),true,(122513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,8, true⟩,[93, 112, 6, 27, 81, 17, 16],⟨areaIndex (2,7,8),false,(199697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[94, 113, 7, 28, 94],⟨areaIndex (3,7,9),false,(436133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[95, 114, 8, 29, 126, 37],⟨areaIndex (4,5,7),true,(125047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[96, 115, 9, 30, 39, 95],⟨areaIndex (4,7,9),false,(25481/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(25481/100000)⟩, ⟨areaIndex (4,5,7),true,(125047/1000000)⟩, ⟨areaIndex (3,7,9),false,(436133/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(199697/1000000)⟩, ⟨areaIndex (2,5,7),true,(122513/1000000)⟩, ⟨areaIndex (2,3,7),false,(28159/62500)⟩,
   ⟨areaIndex (1,5,7),true,(29783/200000)⟩, ⟨areaIndex (2,7,8),true,(117439/1000000)⟩, ⟨areaIndex (0,1,7),true,(147711/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129359/1000000)⟩, ⟨areaIndex (3,7,9),true,(4238/15625)⟩, ⟨areaIndex (0,8,9),false,(142839/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,8,9, false⟩,[97, 116, 10, 31, 82, 19],⟨areaIndex (7,8,9),false,(50839/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[98, 39, 83, 124, 98],⟨areaIndex (3,8,9),false,(21639/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[98, 118, 62, 3, 48, 38, 147],⟨areaIndex (1,2,7),true,(67153/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[22, 12, 119, 33, 159, 52, 158],⟨areaIndex (0,2,7),true,(195097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,9, false⟩,[23, 13, 120, 34, 153, 51],⟨areaIndex (0,7,9),true,(87699/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,5,8, false⟩,[24, 14, 121, 35, 24],⟨areaIndex (5,7,8),false,(53019/250000)⟩⟩,
   .regular ⟨.polynomial 0,[154, 36],⟨areaIndex (0,3,5),true,(140581/200000)⟩⟩, .regular ⟨.polynomial 61,[14, 128],⟨areaIndex (2,3,5),true,(717289/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[129, 17],⟨areaIndex (3,5,9),true,(729209/1000000)⟩⟩, .regular ⟨.polynomial 1,[106, 18],⟨areaIndex (3,7,8),false,(182091/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 158, 148],⟨areaIndex (0,1,8),true,(333711/1000000)⟩⟩, .regular ⟨.polynomial 63,[7, 79, 145],⟨areaIndex (0,2,4),true,(15729/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(15729/31250)⟩, ⟨areaIndex (0,1,8),true,(333711/1000000)⟩, ⟨areaIndex (3,7,8),false,(182091/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(729209/1000000)⟩, ⟨areaIndex (2,3,5),true,(717289/1000000)⟩, ⟨areaIndex (0,3,5),true,(140581/200000)⟩,
   ⟨areaIndex (5,7,8),false,(53019/250000)⟩, ⟨areaIndex (0,7,9),true,(87699/500000)⟩, ⟨areaIndex (0,2,7),true,(195097/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(67153/500000)⟩, ⟨areaIndex (3,8,9),false,(21639/50000)⟩, ⟨areaIndex (7,8,9),false,(50839/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 64,[8, 160, 19],⟨areaIndex (0,2,8),true,(12673/31250)⟩⟩, .regular ⟨.polynomial 65,[161, 8, 22],⟨areaIndex (0,8,9),true,(397757/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 154, 148],⟨areaIndex (1,2,4),true,(160153/500000)⟩⟩, .regular ⟨.polynomial 67,[21, 153, 45],⟨areaIndex (1,5,8),true,(34497/100000)⟩⟩,
   .regular ⟨.polynomial 68,[150, 20, 17],⟨areaIndex (2,4,5),true,(4257/12500)⟩⟩, .regular ⟨.polynomial 69,[21, 24, 47],⟨areaIndex (2,5,8),true,(343007/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[48, 134, 27],⟨areaIndex (5,8,9),true,(162707/500000)⟩⟩, .regular ⟨.polynomial 71,[183, 5, 8, 174, 31],⟨areaIndex (0,1,9),true,(95501/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[81, 60, 164, 156, 53],⟨areaIndex (1,3,9),true,(191153/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 2, 170, 144, 118],⟨areaIndex (0,5,8),true,(318993/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 13, 165, 94, 57],⟨areaIndex (1,5,9),true,(210917/1000000)⟩⟩, .regular ⟨.polynomial 19,[166, 139, 0, 54, 120],⟨areaIndex (1,5,7),true,(76703/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(76703/500000)⟩, ⟨areaIndex (1,5,9),true,(210917/1000000)⟩, ⟨areaIndex (0,5,8),true,(318993/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(191153/1000000)⟩, ⟨areaIndex (0,1,9),true,(95501/1000000)⟩, ⟨areaIndex (5,8,9),true,(162707/500000)⟩,
   ⟨areaIndex (2,5,8),true,(343007/1000000)⟩, ⟨areaIndex (2,4,5),true,(4257/12500)⟩, ⟨areaIndex (1,5,8),true,(34497/100000)⟩,
   ⟨areaIndex (1,2,4),true,(160153/500000)⟩, ⟨areaIndex (0,8,9),true,(397757/1000000)⟩, ⟨areaIndex (0,2,8),true,(12673/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[16, 140, 96, 55, 121],⟨areaIndex (2,5,7),true,(3129/25000)⟩⟩, .regular ⟨.polynomial 21,[90, 163, 173, 1, 19],⟨areaIndex (0,1,7),true,(167961/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[178, 35, 174, 36, 16],⟨areaIndex (0,7,9),true,(40919/200000)⟩⟩, .regular ⟨.polynomial 74,[161, 37, 40, 59, 32],⟨areaIndex (4,7,9),true,(60981/500000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 144, 59, 0, 30],⟨areaIndex (4,5,7),true,(8999/62500)⟩⟩, .regular ⟨.polynomial 75,[46, 167, 177, 168, 54],⟨areaIndex (4,7,8),true,(95861/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 168, 178, 14, 55],⟨areaIndex (5,7,8),true,(120393/1000000)⟩⟩, .regular ⟨.polynomial 77,[176, 22, 8, 167, 133],⟨areaIndex (2,5,9),true,(64039/500000)⟩⟩,
   .regular ⟨.polynomial 78,[168, 4, 45, 72, 34],⟨areaIndex (2,4,9),true,(32069/250000)⟩⟩, .regular ⟨.polynomial 27,[177, 181, 116, 7, 172, 185, 77],⟨areaIndex (0,4,7),true,(232509/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[177, 182, 157, 8, 18, 186, 50],⟨areaIndex (1,3,8),true,(134617/500000)⟩⟩, .regular ⟨.polynomial 79,[27, 183, 158, 31, 17, 187, 51],⟨areaIndex (2,3,8),true,(56009/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(56009/200000)⟩, ⟨areaIndex (1,3,8),true,(134617/500000)⟩, ⟨areaIndex (0,4,7),true,(232509/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(32069/250000)⟩, ⟨areaIndex (2,5,9),true,(64039/500000)⟩, ⟨areaIndex (5,7,8),true,(120393/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(95861/1000000)⟩, ⟨areaIndex (4,5,7),true,(8999/62500)⟩, ⟨areaIndex (4,7,9),true,(60981/500000)⟩,
   ⟨areaIndex (0,7,9),true,(40919/200000)⟩, ⟨areaIndex (0,1,7),true,(167961/1000000)⟩, ⟨areaIndex (2,5,7),true,(3129/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[159, 9, 17, 188, 27, 184, 52],⟨areaIndex (3,8,9),true,(140449/500000)⟩⟩, .regular ⟨.polynomial 30,[160, 10, 18, 189, 28, 185, 35],⟨areaIndex (0,5,7),true,(270593/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[192, 176, 121, 12, 189, 178, 86],⟨areaIndex (1,3,7),true,(246167/1000000)⟩⟩, .regular ⟨.polynomial 81,[30, 66, 7, 4, 175, 23, 74],⟨areaIndex (1,8,9),true,(212741/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[71, 0, 156, 5, 31, 178, 42],⟨areaIndex (1,5,8),true,(176979/500000)⟩⟩, .regular ⟨.polynomial 32,[34, 100, 164, 29, 192, 24, 74],⟨areaIndex (0,5,8),true,(159937/500000)⟩⟩,
   .regular ⟨.polynomial 83,[73, 62, 158, 6, 33, 49, 63],⟨areaIndex (3,7,9),true,(71293/250000)⟩⟩, .regular ⟨.polynomial 84,[79, 0, 11, 4, 188, 74, 48],⟨areaIndex (1,5,9),true,(55331/250000)⟩⟩,
   .regular ⟨.polynomial 34,[180, 184, 23, 178, 189, 76, 44],⟨areaIndex (1,2,3),true,(211747/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 179, 13, 77, 181, 16, 80],⟨areaIndex (4,7,9),true,(131333/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[1, 163, 182, 185, 191, 129, 68],⟨areaIndex (1,3,9),true,(117801/500000)⟩⟩, .regular ⟨.polynomial 36,[39, 164, 15, 130, 183, 167, 144],⟨areaIndex (2,4,8),true,(27059/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(27059/250000)⟩, ⟨areaIndex (1,3,9),true,(117801/500000)⟩, ⟨areaIndex (4,7,9),true,(131333/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(211747/1000000)⟩, ⟨areaIndex (1,5,9),true,(55331/250000)⟩, ⟨areaIndex (3,7,9),true,(71293/250000)⟩,
   ⟨areaIndex (0,5,8),true,(159937/500000)⟩, ⟨areaIndex (1,5,8),true,(176979/500000)⟩, ⟨areaIndex (1,8,9),true,(212741/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(246167/1000000)⟩, ⟨areaIndex (0,5,7),true,(270593/1000000)⟩, ⟨areaIndex (3,8,9),true,(140449/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 86,[200, 165, 196, 88, 199, 2, 154],⟨areaIndex (3,7,8),true,(98729/1000000)⟩⟩, .regular ⟨.polynomial 87,[104, 165, 2, 11, 29, 80, 64],⟨areaIndex (0,3,9),true,(305493/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[188, 199, 198, 6, 39, 166, 69],⟨areaIndex (0,1,7),true,(193159/1000000)⟩⟩, .regular ⟨.polynomial 88,[58, 200, 199, 19, 38, 167, 70],⟨areaIndex (0,2,7),true,(208109/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[216, 61, 197, 200, 207, 190, 55],⟨areaIndex (0,1,9),true,(9179/62500)⟩⟩, .regular ⟨.polynomial 40,[6, 201, 3, 191, 0, 4, 52],⟨areaIndex (0,1,3),true,(318759/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[3, 16, 69],⟨areaIndex (0,1,5),true,(3147/31250)⟩⟩, .regular ⟨.polynomial 44,[4, 203, 193],⟨areaIndex (0,1,8),true,(379159/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 22, 190],⟨areaIndex (0,2,4),true,(266809/500000)⟩⟩, .regular ⟨.polynomial 91,[209, 205, 8],⟨areaIndex (0,3,8),true,(284729/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[23, 17, 181],⟨areaIndex (1,3,5),true,(22381/31250)⟩⟩, .regular ⟨.polynomial 93,[199, 197, 29],⟨areaIndex (1,4,8),true,(281861/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(281861/1000000)⟩, ⟨areaIndex (1,3,5),true,(22381/31250)⟩, ⟨areaIndex (0,3,8),true,(284729/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(266809/500000)⟩, ⟨areaIndex (0,1,8),true,(379159/1000000)⟩, ⟨areaIndex (0,1,5),true,(3147/31250)⟩,
   ⟨areaIndex (0,1,3),true,(318759/1000000)⟩, ⟨areaIndex (0,1,9),true,(9179/62500)⟩, ⟨areaIndex (0,2,7),true,(208109/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(193159/1000000)⟩, ⟨areaIndex (0,3,9),true,(305493/1000000)⟩, ⟨areaIndex (3,7,8),true,(98729/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[36, 198, 29],⟨areaIndex (1,5,8),true,(366799/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 13, 144],⟨areaIndex (2,3,4),true,(122861/250000)⟩⟩,
   .regular ⟨.polynomial 53,[196, 37, 33],⟨areaIndex (2,4,5),true,(11317/31250)⟩⟩, .regular ⟨.polynomial 54,[146, 26, 180],⟨areaIndex (3,4,9),true,(477061/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 180, 73],⟨areaIndex (5,8,9),true,(10711/31250)⟩⟩, .support 57 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 89] ⟨areaIndex (0,1,4),true,(113099/500000)⟩,
   .regular ⟨.polynomial 58,[21],⟨areaIndex (1,2,5),true,(211747/1000000)⟩⟩, .regular ⟨.polynomial 60,[5],⟨areaIndex (2,4,5),false,(127139/250000)⟩⟩,
   .regular ⟨.polynomial 60,[5],⟨areaIndex (2,3,4),false,(19933/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[94, 207, 217, 18, 182, 162],⟨areaIndex (0,5,7),false,(409399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[95, 208, 218, 19, 17, 81],⟨areaIndex (0,7,9),false,(428561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[96, 209, 219, 20, 227, 4, 92],⟨areaIndex (2,5,7),false,(116071/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(116071/500000)⟩, ⟨areaIndex (0,7,9),false,(428561/1000000)⟩, ⟨areaIndex (0,5,7),false,(409399/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(19933/31250)⟩, ⟨areaIndex (2,4,5),false,(127139/250000)⟩, ⟨areaIndex (1,2,5),true,(211747/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(113099/500000)⟩, ⟨areaIndex (5,8,9),true,(10711/31250)⟩, ⟨areaIndex (3,4,9),true,(477061/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(11317/31250)⟩, ⟨areaIndex (2,3,4),true,(122861/250000)⟩, ⟨areaIndex (1,5,8),true,(366799/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[97, 210, 220, 21, 226, 216, 155],⟨areaIndex (3,4,7),true,(31743/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[98, 211, 221, 22, 66, 14, 196],⟨areaIndex (3,5,7),true,(19787/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[99, 212, 222, 23, 16, 39],⟨areaIndex (3,7,8),true,(100447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[100, 213, 223, 24, 92, 15],⟨areaIndex (4,7,8),true,(4819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[101, 214, 224, 25, 34, 15],⟨areaIndex (5,7,8),true,(124511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[186, 160, 94, 19, 241, 32, 62],⟨areaIndex (1,2,8),true,(208063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[187, 161, 95, 20, 233, 214, 45],⟨areaIndex (2,8,9),true,(52623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[187, 202, 37, 21, 187],⟨areaIndex (0,5,8),false,(499413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[188, 203, 38, 22, 14, 184, 221],⟨areaIndex (1,4,8),false,(200041/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[189, 204, 39, 23, 26, 184],⟨areaIndex (1,5,8),false,(551833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[190, 205, 40, 24, 25, 13, 19],⟨areaIndex (2,4,8),false,(2363/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[191, 206, 41, 25, 239, 118],⟨areaIndex (2,5,8),false,(122461/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(122461/250000)⟩, ⟨areaIndex (2,4,8),false,(2363/12500)⟩, ⟨areaIndex (1,5,8),false,(551833/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(200041/500000)⟩, ⟨areaIndex (0,5,8),false,(499413/1000000)⟩, ⟨areaIndex (2,8,9),true,(52623/500000)⟩,
   ⟨areaIndex (1,2,8),true,(208063/1000000)⟩, ⟨areaIndex (5,7,8),true,(124511/1000000)⟩, ⟨areaIndex (4,7,8),true,(4819/50000)⟩,
   ⟨areaIndex (3,7,8),true,(100447/1000000)⟩, ⟨areaIndex (3,5,7),true,(19787/62500)⟩, ⟨areaIndex (3,4,7),true,(31743/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[192, 207, 42, 26, 238, 212],⟨areaIndex (3,4,8),true,(10377/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[193, 208, 43, 27, 234, 182],⟨areaIndex (5,8,9),false,(42909/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 10, 224, 226, 231, 53, 7],⟨areaIndex (2,7,9),true,(52023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[5, 10, 225, 63, 5],⟨areaIndex (1,5,7),false,(167161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 11, 226, 64, 43, 80, 52],⟨areaIndex (2,3,7),true,(78983/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[7, 12, 227, 65, 42, 80, 52],⟨areaIndex (3,7,9),true,(331381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[22, 61, 65, 224, 11, 207, 25],⟨areaIndex (7,8,9),true,(142139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[189, 208, 54, 6, 2, 225, 4],⟨areaIndex (2,7,8),true,(62791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[189, 208, 2, 18, 127, 228],⟨areaIndex (2,3,7),false,(417029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,8, true⟩,[190, 209, 3, 19, 57, 9, 14],⟨areaIndex (2,7,8),false,(10757/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[191, 210, 4, 20, 30, 190],⟨areaIndex (4,7,9),false,(57969/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[192, 30, 58, 218, 198, 48],⟨areaIndex (1,3,8),false,(435087/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(435087/1000000)⟩, ⟨areaIndex (4,7,9),false,(57969/250000)⟩, ⟨areaIndex (2,7,8),false,(10757/62500)⟩,
   ⟨areaIndex (2,3,7),false,(417029/1000000)⟩, ⟨areaIndex (2,7,8),true,(62791/500000)⟩, ⟨areaIndex (7,8,9),true,(142139/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(331381/1000000)⟩, ⟨areaIndex (2,3,7),true,(78983/250000)⟩, ⟨areaIndex (1,5,7),false,(167161/500000)⟩,
   ⟨areaIndex (2,7,9),true,(52023/500000)⟩, ⟨areaIndex (5,8,9),false,(42909/100000)⟩, ⟨areaIndex (3,4,8),true,(10377/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[193, 31, 59, 219, 193],⟨areaIndex (3,8,9),false,(95637/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[11, 6, 213, 20, 30, 19, 242],⟨areaIndex (1,2,7),true,(78637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,8, true⟩,[12, 7, 214, 21, 221, 1],⟨areaIndex (3,7,8),false,(142107/1000000)⟩⟩, .regular ⟨.polynomial 94,[247, 23],⟨areaIndex (0,3,4),true,(69623/100000)⟩⟩,
   .regular ⟨.polynomial 0,[248, 23],⟨areaIndex (0,3,5),true,(724361/1000000)⟩⟩, .regular ⟨.polynomial 95,[239, 26],⟨areaIndex (1,3,4),true,(700297/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[27, 11],⟨areaIndex (3,5,9),true,(187359/250000)⟩⟩, .regular ⟨.polynomial 96,[255, 251, 28],⟨areaIndex (0,3,8),true,(286447/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[244, 242, 28],⟨areaIndex (1,4,8),true,(14119/50000)⟩⟩, .regular ⟨.polynomial 98,[20, 68, 222],⟨areaIndex (3,4,9),true,(119417/250000)⟩⟩,
   .regular ⟨.polynomial 99,[229, 31, 29],⟨areaIndex (3,5,7),true,(158979/500000)⟩⟩, .regular ⟨.polynomial 4,[204, 0, 223],⟨areaIndex (3,7,9),false,(203671/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(203671/500000)⟩, ⟨areaIndex (3,5,7),true,(158979/500000)⟩, ⟨areaIndex (3,4,9),true,(119417/250000)⟩,
   ⟨areaIndex (1,4,8),true,(14119/50000)⟩, ⟨areaIndex (0,3,8),true,(286447/1000000)⟩, ⟨areaIndex (3,5,9),true,(187359/250000)⟩,
   ⟨areaIndex (1,3,4),true,(700297/1000000)⟩, ⟨areaIndex (0,3,5),true,(724361/1000000)⟩, ⟨areaIndex (0,3,4),true,(69623/100000)⟩,
   ⟨areaIndex (3,7,8),false,(142107/1000000)⟩, ⟨areaIndex (1,2,7),true,(78637/500000)⟩, ⟨areaIndex (3,8,9),false,(95637/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 70,[31, 224, 17],⟨areaIndex (5,8,9),true,(7193/20000)⟩⟩, .regular ⟨.polynomial 12,[9, 232, 5, 237, 217],⟨areaIndex (3,4,8),true,(104189/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[65, 4, 8, 246, 41],⟨areaIndex (1,3,9),true,(260673/1000000)⟩⟩, .regular ⟨.polynomial 100,[263, 19, 259, 22, 12],⟨areaIndex (0,2,7),true,(144471/500000)⟩⟩,
   .regular ⟨.polynomial 73,[264, 21, 260, 22, 13],⟨areaIndex (0,7,9),true,(4842/15625)⟩⟩, .regular ⟨.polynomial 73,[265, 22, 261, 23, 42],⟨areaIndex (3,7,8),true,(25689/250000)⟩⟩,
   .regular ⟨.polynomial 101,[16, 0, 252, 25, 20],⟨areaIndex (1,3,7),true,(264609/1000000)⟩⟩, .regular ⟨.polynomial 102,[27, 7, 0, 231, 8],⟨areaIndex (1,7,9),false,(350911/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[250, 26, 29, 43, 23],⟨areaIndex (4,7,9),true,(19137/125000)⟩⟩, .regular ⟨.polynomial 103,[28, 233, 30, 10, 9],⟨areaIndex (2,5,7),true,(30669/200000)⟩⟩,
   .regular ⟨.polynomial 104,[62, 8, 14, 13, 22],⟨areaIndex (0,4,8),true,(55341/200000)⟩⟩, .regular ⟨.polynomial 105,[15, 239, 0, 242, 39],⟨areaIndex (3,4,8),true,(104869/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(104869/1000000)⟩, ⟨areaIndex (0,4,8),true,(55341/200000)⟩, ⟨areaIndex (2,5,7),true,(30669/200000)⟩,
   ⟨areaIndex (4,7,9),true,(19137/125000)⟩, ⟨areaIndex (1,7,9),false,(350911/1000000)⟩, ⟨areaIndex (1,3,7),true,(264609/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25689/250000)⟩, ⟨areaIndex (0,7,9),true,(4842/15625)⟩, ⟨areaIndex (0,2,7),true,(144471/500000)⟩,
   ⟨areaIndex (1,3,9),true,(260673/1000000)⟩, ⟨areaIndex (3,4,8),true,(104189/1000000)⟩, ⟨areaIndex (5,8,9),true,(7193/20000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 106,[67, 33, 7, 265, 4],⟨areaIndex (0,2,9),true,(125673/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 237, 18, 4, 13],⟨areaIndex (4,5,9),true,(15629/40000)⟩⟩,
   .regular ⟨.polynomial 30,[245, 9, 13, 274, 19, 270, 52],⟨areaIndex (3,8,9),true,(322337/1000000)⟩⟩, .regular ⟨.polynomial 30,[246, 10, 14, 275, 20, 271, 26],⟨areaIndex (0,5,7),true,(172481/500000)⟩⟩,
   .regular ⟨.polynomial 107,[23, 32, 247, 12, 20, 6, 31],⟨areaIndex (0,5,8),true,(77579/200000)⟩⟩, .regular ⟨.polynomial 34,[261, 265, 14, 259, 270, 52, 30],⟨areaIndex (1,2,3),true,(269163/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[0, 243, 262, 21, 271, 6, 43],⟨areaIndex (1,3,9),true,(20183/62500)⟩⟩, .regular ⟨.polynomial 86,[279, 244, 275, 21, 23, 10, 233],⟨areaIndex (3,7,8),true,(55251/500000)⟩⟩,
   .regular ⟨.polynomial 108,[4, 245, 276, 6, 3, 11, 234],⟨areaIndex (5,7,8),true,(29141/200000)⟩⟩, .regular ⟨.polynomial 87,[75, 245, 2, 5, 76, 22, 41],⟨areaIndex (0,3,9),true,(561551/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[76, 246, 3, 6, 77, 23, 237],⟨areaIndex (1,5,7),true,(239419/1000000)⟩⟩, .regular ⟨.polynomial 109,[5, 247, 267, 0, 276, 24, 59],⟨areaIndex (1,3,9),true,(2649/8000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(2649/8000)⟩, ⟨areaIndex (1,5,7),true,(239419/1000000)⟩, ⟨areaIndex (0,3,9),true,(561551/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(29141/200000)⟩, ⟨areaIndex (3,7,8),true,(55251/500000)⟩, ⟨areaIndex (1,3,9),true,(20183/62500)⟩,
   ⟨areaIndex (1,2,3),true,(269163/1000000)⟩, ⟨areaIndex (0,5,8),true,(77579/200000)⟩, ⟨areaIndex (0,5,7),true,(172481/500000)⟩,
   ⟨areaIndex (3,8,9),true,(322337/1000000)⟩, ⟨areaIndex (4,5,9),true,(15629/40000)⟩, ⟨areaIndex (0,2,9),true,(125673/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 89,[296, 41, 277, 280, 11, 270, 38],⟨areaIndex (0,1,9),true,(194963/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 281, 3, 271, 0, 5, 247],⟨areaIndex (7,8,9),true,(83753/500000)⟩⟩,
   .regular ⟨.polynomial 110,[257, 231, 11],⟨areaIndex (5,8,9),false,(402963/1000000)⟩⟩, .regular ⟨.polynomial 56,[251, 0, 1],⟨areaIndex (5,7,8),false,(142457/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(142457/1000000)⟩, ⟨areaIndex (5,8,9),false,(402963/1000000)⟩, ⟨areaIndex (7,8,9),true,(83753/500000)⟩,
   ⟨areaIndex (0,1,9),true,(194963/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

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
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (5,7,8)) (low := (29141/200000))
    (high := (142457/1000000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppmmmStage0
