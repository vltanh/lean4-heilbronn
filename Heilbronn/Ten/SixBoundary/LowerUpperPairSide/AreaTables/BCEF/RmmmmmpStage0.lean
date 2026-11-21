module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((10823/40000),(602611/1000000)), ((139273/1000000),(69249/250000)), ((294437/500000),(109089/125000)), ((206713/250000),(907/1000)), ((139273/1000000),(69249/250000)), ((206713/250000),(937707/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((243119/500000),(28629/40000)), ((32223/125000),(496659/1000000)), ((595321/1000000),(31143/40000)), ((507933/1000000),(746601/1000000)), ((387437/500000),(1)), ((126789/1000000),(4137/20000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(200421381891/500000000000)⟩, ⟨areaIndex (3,5,7),false,(332496044867/500000000000)⟩, ⟨areaIndex (2,5,9),false,(253662157491/500000000000)⟩,
   ⟨areaIndex (2,5,8),false,(617537872881/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(525373556201/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(160382513793/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(459812223041/500000000000)⟩, ⟨areaIndex (2,3,4),false,(818914107/1000000000)⟩, ⟨areaIndex (1,5,9),false,(835918353039/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(860727/1000000)⟩, ⟨areaIndex (1,4,5),false,(69249/250000)⟩, ⟨areaIndex (1,3,9),false,(671548673397/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(933430343989/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(860727/1000000)⟩, ⟨areaIndex (1,2,9),false,(3034237143/20000000000)⟩,
   ⟨areaIndex (1,2,3),false,(665229173/1000000000)⟩, ⟨areaIndex (0,8,9),false,(11759483699/20000000000)⟩, ⟨areaIndex (0,5,9),false,(166783/250000)⟩,
   ⟨areaIndex (0,3,9),false,(780211/1000000)⟩, ⟨areaIndex (0,2,8),false,(626096533137/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(108531866621/125000000000)⟩,
   ⟨areaIndex (0,1,5),false,(11549555967/62500000000)⟩, ⟨areaIndex (0,1,4),false,(69249/250000)⟩, ⟨areaIndex (0,1,3),false,(171731383861/250000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(310001/500000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(167279995093/1000000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(206713/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(139273/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(206713/250000)⟩,
   ⟨areaIndex (1,3,4),true,(180751/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(155939/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(78268616139/250000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(317939491789/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(84916692847/500000000000)⟩, ⟨areaIndex (0,1,8),true,(194136540309/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(139273/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (200421381891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (332496044867/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (253662157491/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (617537872881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (525373556201/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (160382513793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (459812223041/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (818914107/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (835918353039/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (860727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (69249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (671548673397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (933430343989/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (860727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (3034237143/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (665229173/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (11759483699/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (166783/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (780211/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (626096533137/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (108531866621/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (11549555967/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (69249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (171731383861/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (310001/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (167279995093/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (206713/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (139273/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (206713/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (180751/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (155939/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (78268616139/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (317939491789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (84916692847/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (194136540309/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (139273/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 3 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 4 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 4 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 1 3 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 1 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 1 3 4

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,3,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,4,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,2,3) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,5) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 3 0 2 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 8 0 3 7 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,3,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,5,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,2,8) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 5 1 3 7 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,2,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,3,5,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 5 0 1 3 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 9 0 1 3 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,2,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,2,5,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (0,2,3) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,2,4,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 52, 42],⟨areaIndex (0,1,3),true,(47517/125000)⟩⟩, .regular ⟨.polynomial 1,[0, 51, 61, 55, 23],⟨areaIndex (0,3,5),true,(232741/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 51, 57, 55, 20],⟨areaIndex (0,2,7),true,(5799/50000)⟩⟩, .regular ⟨.polynomial 3,[60, 33, 0, 39, 22],⟨areaIndex (2,3,7),true,(120313/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 34, 51, 37, 8],⟨areaIndex (1,2,7),true,(20919/200000)⟩⟩, .regular ⟨.polynomial 5,[42, 38, 1, 39, 12],⟨areaIndex (2,5,7),true,(118477/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 36, 42, 0, 9],⟨areaIndex (2,3,7),true,(35591/250000)⟩⟩, .regular ⟨.polynomial 7,[61, 49, 59, 52, 30],⟨areaIndex (3,4,8),true,(14027/100000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 50, 60, 52, 31],⟨areaIndex (3,5,8),true,(143453/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 2, 52, 46, 10],⟨areaIndex (1,2,3),true,(292651/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 36, 3, 1, 11],⟨areaIndex (2,3,8),true,(146347/1000000)⟩⟩, .regular ⟨.polynomial 11,[71, 39, 61, 55, 21],⟨areaIndex (0,3,5),true,(61767/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(61767/200000)⟩, ⟨areaIndex (2,3,8),true,(146347/1000000)⟩, ⟨areaIndex (1,2,3),true,(292651/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(143453/1000000)⟩, ⟨areaIndex (3,4,8),true,(14027/100000)⟩, ⟨areaIndex (2,3,7),true,(35591/250000)⟩,
   ⟨areaIndex (2,5,7),true,(118477/1000000)⟩, ⟨areaIndex (1,2,7),true,(20919/200000)⟩, ⟨areaIndex (2,3,7),true,(120313/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5799/50000)⟩, ⟨areaIndex (0,3,5),true,(232741/1000000)⟩, ⟨areaIndex (0,1,3),true,(47517/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 47, 63, 58, 23],⟨areaIndex (0,2,9),true,(29907/250000)⟩⟩, .regular ⟨.polynomial 13,[64, 37, 62, 40, 13],⟨areaIndex (0,5,9),true,(304863/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[65, 38, 63, 41, 31],⟨areaIndex (3,7,9),true,(7327/40000)⟩⟩, .regular ⟨.polynomial 14,[41, 2, 45, 66, 4, 64, 31],⟨areaIndex (2,3,7),true,(151839/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 15, 65, 60, 2, 59, 27],⟨areaIndex (0,5,7),true,(209369/1000000)⟩⟩, .regular ⟨.polynomial 16,[51, 59, 42, 7, 49, 61, 30],⟨areaIndex (2,5,8),true,(158857/500000)⟩⟩,
   .regular ⟨.polynomial 17,[51, 60, 48, 63, 50, 61, 33],⟨areaIndex (4,7,8),true,(153083/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 61, 49, 63, 1, 62, 34],⟨areaIndex (5,7,8),true,(7063/40000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 52, 62, 76, 72, 68, 27],⟨areaIndex (0,1,8),true,(40207/200000)⟩⟩, .regular ⟨.polynomial 20,[49, 16, 62, 5, 65, 54, 34],⟨areaIndex (2,5,7),true,(12521/100000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 3, 76, 62, 83, 48, 35],⟨areaIndex (0,7,8),true,(116483/1000000)⟩⟩, .regular ⟨.polynomial 22,[50, 53, 54, 49, 58, 3, 29],⟨areaIndex (7,8,9),true,(108771/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(108771/1000000)⟩, ⟨areaIndex (0,7,8),true,(116483/1000000)⟩, ⟨areaIndex (2,5,7),true,(12521/100000)⟩,
   ⟨areaIndex (0,1,8),true,(40207/200000)⟩, ⟨areaIndex (5,7,8),true,(7063/40000)⟩, ⟨areaIndex (4,7,8),true,(153083/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(158857/500000)⟩, ⟨areaIndex (0,5,7),true,(209369/1000000)⟩, ⟨areaIndex (2,3,7),true,(151839/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(7327/40000)⟩, ⟨areaIndex (0,5,9),true,(304863/1000000)⟩, ⟨areaIndex (0,2,9),true,(29907/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62, 48, 52, 53, 58, 9, 30],⟨areaIndex (4,7,9),true,(112907/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 77, 67],⟨areaIndex (0,1,3),true,(77407/200000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 3, 52],⟨areaIndex (0,3,7),true,(302483/1000000)⟩⟩, .regular ⟨.polynomial 26,[45, 76, 12],⟨areaIndex (0,3,7),false,(126009/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 77, 52],⟨areaIndex (0,5,9),true,(395369/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 78, 5],⟨areaIndex (0,8,9),true,(159127/500000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 73, 14],⟨areaIndex (1,2,3),true,(174717/500000)⟩⟩, .regular ⟨.polynomial 30,[74, 70, 16],⟨areaIndex (1,3,9),true,(14767/40000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 16, 65],⟨areaIndex (3,4,7),false,(143519/250000)⟩⟩, .regular ⟨.polynomial 32,[66, 63, 14],⟨areaIndex (2,4,8),true,(339083/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[67, 63, 9],⟨areaIndex (2,4,9),true,(298907/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 65, 15],⟨areaIndex (2,5,8),true,(78957/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78957/200000)⟩, ⟨areaIndex (2,4,9),true,(298907/1000000)⟩, ⟨areaIndex (2,4,8),true,(339083/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(143519/250000)⟩, ⟨areaIndex (1,3,9),true,(14767/40000)⟩, ⟨areaIndex (1,2,3),true,(174717/500000)⟩,
   ⟨areaIndex (0,8,9),true,(159127/500000)⟩, ⟨areaIndex (0,5,9),true,(395369/1000000)⟩, ⟨areaIndex (0,3,7),false,(126009/250000)⟩,
   ⟨areaIndex (0,3,7),true,(302483/1000000)⟩, ⟨areaIndex (0,1,3),true,(77407/200000)⟩, ⟨areaIndex (4,7,9),true,(112907/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[14, 65, 60],⟨areaIndex (2,5,9),true,(31121/100000)⟩⟩, .regular ⟨.polynomial 36,[29, 63, 18],⟨areaIndex (3,4,7),true,(386353/1000000)⟩⟩,
   .support 37 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [9, 40] ⟨areaIndex (0,2,5),true,(99649/500000)⟩, .regular ⟨.polynomial 38,[8],⟨areaIndex (1,2,5),true,(174717/500000)⟩⟩,
   .regular ⟨.polynomial 39,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 40,[79],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[65, 84, 94, 21, 104, 62],⟨areaIndex (0,2,8),false,(310283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[66, 85, 95, 22, 4, 3, 2],⟨areaIndex (2,5,8),false,(7339/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[67, 86, 96, 23, 32, 88],⟨areaIndex (3,5,8),true,(30751/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[68, 87, 97, 24, 96, 13],⟨areaIndex (3,8,9),true,(71969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 76, 23, 43, 97, 81, 0],⟨areaIndex (3,7,9),true,(192587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[19, 73, 24, 99, 104, 31],⟨areaIndex (2,3,8),true,(78033/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(78033/500000)⟩, ⟨areaIndex (3,7,9),true,(192587/1000000)⟩, ⟨areaIndex (3,8,9),true,(71969/500000)⟩,
   ⟨areaIndex (3,5,8),true,(30751/200000)⟩, ⟨areaIndex (2,5,8),false,(7339/12500)⟩, ⟨areaIndex (0,2,8),false,(310283/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(174717/500000)⟩,
   ⟨areaIndex (0,2,5),true,(99649/500000)⟩, ⟨areaIndex (3,4,7),true,(386353/1000000)⟩, ⟨areaIndex (2,5,9),true,(31121/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[20, 74, 25, 100, 99, 1],⟨areaIndex (3,8,9),true,(2556/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[67, 2, 98, 22, 67],⟨areaIndex (0,3,7),false,(15457/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[68, 1, 20, 102, 68],⟨areaIndex (0,8,9),false,(523627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[68, 75, 100, 34, 113, 11, 97],⟨areaIndex (1,2,7),true,(128747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[59, 14, 85, 36, 11, 80],⟨areaIndex (3,5,7),false,(309291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[60, 45, 19, 5, 115, 27, 114],⟨areaIndex (0,1,8),true,(223567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 34, 84, 32, 91, 6],⟨areaIndex (2,3,7),true,(5133/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[22, 36, 81, 47, 90, 20, 84],⟨areaIndex (2,8,9),true,(31589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[3, 36, 82, 11, 29, 39],⟨areaIndex (0,7,8),true,(117821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 37, 83, 12, 94, 2],⟨areaIndex (2,3,8),true,(165139/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[84, 34],⟨areaIndex (0,3,9),true,(708621/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 111, 101],⟨areaIndex (0,1,3),true,(409567/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(409567/1000000)⟩, ⟨areaIndex (0,3,9),true,(708621/1000000)⟩, ⟨areaIndex (2,3,8),true,(165139/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(117821/1000000)⟩, ⟨areaIndex (2,8,9),true,(31589/250000)⟩, ⟨areaIndex (2,3,7),true,(5133/31250)⟩,
   ⟨areaIndex (0,1,8),true,(223567/1000000)⟩, ⟨areaIndex (3,5,7),false,(309291/500000)⟩, ⟨areaIndex (1,2,7),true,(128747/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(523627/1000000)⟩, ⟨areaIndex (0,3,7),false,(15457/31250)⟩, ⟨areaIndex (3,8,9),true,(2556/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[80, 112, 2],⟨areaIndex (0,2,8),false,(152529/250000)⟩⟩, .regular ⟨.polynomial 43,[113, 4, 87],⟨areaIndex (0,3,7),true,(303821/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 105, 7],⟨areaIndex (1,2,3),true,(386003/1000000)⟩⟩, .regular ⟨.polynomial 45,[22, 8, 41],⟨areaIndex (3,5,7),false,(308767/500000)⟩⟩,
   .regular ⟨.polynomial 46,[121, 97, 120, 9, 71],⟨areaIndex (0,2,7),true,(28517/200000)⟩⟩, .regular ⟨.polynomial 47,[122, 31, 121, 7, 72],⟨areaIndex (0,2,8),true,(175737/500000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 100, 26, 104, 25],⟨areaIndex (1,2,4),true,(84641/250000)⟩⟩, .regular ⟨.polynomial 5,[104, 100, 12, 101, 74],⟨areaIndex (2,5,7),true,(63727/500000)⟩⟩,
   .regular ⟨.polynomial 6,[105, 98, 10, 0, 24],⟨areaIndex (2,3,7),true,(83411/500000)⟩⟩, .regular ⟨.polynomial 49,[121, 22, 10, 95, 19],⟨areaIndex (3,8,9),true,(84723/500000)⟩⟩,
   .regular ⟨.polynomial 10,[107, 96, 1, 25, 6],⟨areaIndex (2,3,8),true,(83029/500000)⟩⟩, .regular ⟨.polynomial 50,[131, 34, 42, 31, 79],⟨areaIndex (0,2,5),true,(199897/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(199897/1000000)⟩, ⟨areaIndex (2,3,8),true,(83029/500000)⟩, ⟨areaIndex (3,8,9),true,(84723/500000)⟩,
   ⟨areaIndex (2,3,7),true,(83411/500000)⟩, ⟨areaIndex (2,5,7),true,(63727/500000)⟩, ⟨areaIndex (1,2,4),true,(84641/250000)⟩,
   ⟨areaIndex (0,2,8),true,(175737/500000)⟩, ⟨areaIndex (0,2,7),true,(28517/200000)⟩, ⟨areaIndex (3,5,7),false,(308767/500000)⟩,
   ⟨areaIndex (1,2,3),true,(386003/1000000)⟩, ⟨areaIndex (0,3,7),true,(303821/1000000)⟩, ⟨areaIndex (0,2,8),false,(152529/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[0, 100, 122, 109, 30],⟨areaIndex (0,3,5),true,(312051/1000000)⟩⟩, .regular ⟨.polynomial 12,[131, 108, 14, 119, 84],⟨areaIndex (0,2,9),true,(121653/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[100, 0, 104, 15, 3, 123, 23],⟨areaIndex (2,3,7),true,(35391/200000)⟩⟩, .regular ⟨.polynomial 52,[10, 117, 105, 15, 9, 118, 90],⟨areaIndex (0,7,8),true,(15791/125000)⟩⟩,
   .regular ⟨.polynomial 15,[100, 16, 125, 120, 47, 119, 87],⟨areaIndex (0,5,7),true,(225979/1000000)⟩⟩, .regular ⟨.polynomial 17,[110, 119, 107, 122, 43, 120, 92],⟨areaIndex (4,7,8),true,(80741/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 120, 108, 122, 42, 121, 93],⟨areaIndex (5,7,8),true,(47151/250000)⟩⟩, .regular ⟨.polynomial 19,[19, 45, 121, 135, 131, 12, 86],⟨areaIndex (0,1,8),true,(122071/500000)⟩⟩,
   .regular ⟨.polynomial 20,[108, 28, 121, 5, 124, 113, 93],⟨areaIndex (2,5,7),true,(131883/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 25, 130, 10, 22, 111, 20],⟨areaIndex (3,7,9),true,(196249/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[109, 112, 45, 108, 117, 3, 41],⟨areaIndex (7,8,9),true,(114821/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 135, 125],⟨areaIndex (0,1,3),true,(215071/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(215071/500000)⟩, ⟨areaIndex (7,8,9),true,(114821/1000000)⟩, ⟨areaIndex (3,7,9),true,(196249/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(131883/1000000)⟩, ⟨areaIndex (0,1,8),true,(122071/500000)⟩, ⟨areaIndex (5,7,8),true,(47151/250000)⟩,
   ⟨areaIndex (4,7,8),true,(80741/500000)⟩, ⟨areaIndex (0,5,7),true,(225979/1000000)⟩, ⟨areaIndex (0,7,8),true,(15791/125000)⟩,
   ⟨areaIndex (2,3,7),true,(35391/200000)⟩, ⟨areaIndex (0,2,9),true,(121653/1000000)⟩, ⟨areaIndex (0,3,5),true,(312051/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[104, 136, 13],⟨areaIndex (0,2,8),false,(609197/1000000)⟩⟩, .regular ⟨.polynomial 25,[137, 9, 111],⟨areaIndex (0,3,7),true,(39041/125000)⟩⟩,
   .regular ⟨.polynomial 26,[104, 135, 4],⟨areaIndex (0,3,7),false,(245481/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 136, 111],⟨areaIndex (0,5,9),true,(411979/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 137, 5],⟨areaIndex (0,8,9),true,(334149/1000000)⟩⟩, .regular ⟨.polynomial 29,[37, 132, 14],⟨areaIndex (1,2,3),true,(199351/500000)⟩⟩,
   .regular ⟨.polynomial 32,[123, 120, 12],⟨areaIndex (2,4,8),true,(173741/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 121, 12],⟨areaIndex (2,5,8),true,(413487/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 121, 116],⟨areaIndex (2,5,9),true,(317883/1000000)⟩⟩, .regular ⟨.polynomial 36,[85, 119, 15],⟨areaIndex (3,4,7),true,(6168/15625)⟩⟩,
   .regular ⟨.polynomial 55,[49, 120, 15],⟨areaIndex (3,5,7),true,(435359/1000000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(199351/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(199351/500000)⟩, ⟨areaIndex (3,5,7),true,(435359/1000000)⟩, ⟨areaIndex (3,4,7),true,(6168/15625)⟩,
   ⟨areaIndex (2,5,9),true,(317883/1000000)⟩, ⟨areaIndex (2,5,8),true,(413487/1000000)⟩, ⟨areaIndex (2,4,8),true,(173741/500000)⟩,
   ⟨areaIndex (1,2,3),true,(199351/500000)⟩, ⟨areaIndex (0,8,9),true,(334149/1000000)⟩, ⟨areaIndex (0,5,9),true,(411979/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(245481/500000)⟩, ⟨areaIndex (0,3,7),true,(39041/125000)⟩, ⟨areaIndex (0,2,8),false,(609197/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[119, 138, 148, 16, 23, 140],⟨areaIndex (3,5,8),true,(154191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[12, 127, 21, 32, 38, 132, 27],⟨areaIndex (3,7,9),true,(204873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[11, 124, 22, 150, 39, 0],⟨areaIndex (3,8,9),true,(173037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[117, 1, 148, 13, 117],⟨areaIndex (0,3,7),false,(241169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[118, 1, 11, 152, 118],⟨areaIndex (0,8,9),false,(257087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[108, 7, 134, 26, 158, 157],⟨areaIndex (0,2,7),true,(36879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[109, 8, 135, 27, 61, 130],⟨areaIndex (3,5,7),false,(73489/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[62, 8, 22, 28, 13, 7],⟨areaIndex (1,2,7),true,(1697/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[63, 7, 12, 33, 166, 20, 164],⟨areaIndex (0,1,8),true,(246697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[2, 26, 131, 8, 19, 28],⟨areaIndex (0,7,8),true,(67971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 27, 132, 9, 143, 31],⟨areaIndex (2,3,8),true,(88603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 28, 133, 10, 142, 14, 136],⟨areaIndex (2,8,9),true,(128573/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(128573/1000000)⟩, ⟨areaIndex (2,3,8),true,(88603/500000)⟩, ⟨areaIndex (0,7,8),true,(67971/500000)⟩,
   ⟨areaIndex (0,1,8),true,(246697/1000000)⟩, ⟨areaIndex (1,2,7),true,(1697/12500)⟩, ⟨areaIndex (3,5,7),false,(73489/125000)⟩,
   ⟨areaIndex (0,2,7),true,(36879/250000)⟩, ⟨areaIndex (0,8,9),false,(257087/500000)⟩, ⟨areaIndex (0,3,7),false,(241169/500000)⟩,
   ⟨areaIndex (3,8,9),true,(173037/1000000)⟩, ⟨areaIndex (3,7,9),true,(204873/1000000)⟩, ⟨areaIndex (3,5,8),true,(154191/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[134, 25],⟨areaIndex (0,3,9),true,(714671/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 161, 151],⟨areaIndex (0,1,3),true,(432697/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[130, 162, 3],⟨areaIndex (0,2,8),false,(598049/1000000)⟩⟩, .regular ⟨.polynomial 43,[163, 5, 137],⟨areaIndex (0,3,7),true,(160971/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 155, 37],⟨areaIndex (1,2,3),true,(81143/200000)⟩⟩, .regular ⟨.polynomial 56,[9, 153, 143],⟨areaIndex (1,2,8),true,(2011/6250)⟩⟩,
   .regular ⟨.polynomial 57,[73, 7, 17],⟨areaIndex (2,5,8),false,(575603/1000000)⟩⟩, .regular ⟨.polynomial 58,[18, 141, 36],⟨areaIndex (3,5,7),true,(87159/200000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 150, 20, 154, 75],⟨areaIndex (1,2,4),true,(379897/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 147, 3, 36, 2],⟨areaIndex (1,2,7),true,(6907/50000)⟩⟩,
   .regular ⟨.polynomial 49,[170, 20, 9, 144, 18],⟨areaIndex (3,8,9),true,(88649/500000)⟩⟩, .regular ⟨.polynomial 50,[179, 26, 31, 23, 127],⟨areaIndex (0,2,5),true,(28983/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(28983/125000)⟩, ⟨areaIndex (3,8,9),true,(88649/500000)⟩, ⟨areaIndex (1,2,7),true,(6907/50000)⟩,
   ⟨areaIndex (1,2,4),true,(379897/1000000)⟩, ⟨areaIndex (3,5,7),true,(87159/200000)⟩, ⟨areaIndex (2,5,8),false,(575603/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(2011/6250)⟩, ⟨areaIndex (1,2,3),true,(81143/200000)⟩, ⟨areaIndex (0,3,7),true,(160971/500000)⟩,
   ⟨areaIndex (0,2,8),false,(598049/1000000)⟩, ⟨areaIndex (0,1,3),true,(432697/1000000)⟩, ⟨areaIndex (0,3,9),true,(714671/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[0, 148, 170, 157, 78],⟨areaIndex (0,3,5),true,(160883/500000)⟩⟩, .regular ⟨.polynomial 60,[9, 42, 44, 147, 18],⟨areaIndex (0,7,8),true,(69513/500000)⟩⟩,
   .regular ⟨.polynomial 12,[180, 157, 13, 168, 133],⟨areaIndex (0,2,9),true,(122491/1000000)⟩⟩, .regular ⟨.polynomial 14,[149, 0, 153, 14, 16, 172, 22],⟨areaIndex (2,3,7),true,(183471/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[148, 14, 173, 168, 36, 167, 135],⟨areaIndex (0,5,7),true,(231483/1000000)⟩⟩, .regular ⟨.polynomial 17,[158, 167, 155, 170, 34, 168, 140],⟨areaIndex (4,7,8),true,(162657/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 168, 156, 170, 34, 169, 141],⟨areaIndex (5,7,8),true,(95919/500000)⟩⟩, .regular ⟨.polynomial 19,[17, 36, 169, 183, 179, 10, 134],⟨areaIndex (0,1,8),true,(65713/250000)⟩⟩,
   .regular ⟨.polynomial 61,[171, 36, 154, 32, 170, 47, 87],⟨areaIndex (1,7,8),true,(96801/1000000)⟩⟩, .regular ⟨.polynomial 20,[157, 11, 170, 5, 173, 162, 142],⟨areaIndex (2,5,7),true,(2093/15625)⟩⟩,
   .regular ⟨.polynomial 53,[18, 22, 179, 23, 21, 160, 19],⟨areaIndex (3,7,9),true,(41581/200000)⟩⟩, .regular ⟨.polynomial 22,[158, 161, 38, 157, 166, 4, 90],⟨areaIndex (7,8,9),true,(115837/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(115837/1000000)⟩, ⟨areaIndex (3,7,9),true,(41581/200000)⟩, ⟨areaIndex (2,5,7),true,(2093/15625)⟩,
   ⟨areaIndex (1,7,8),true,(96801/1000000)⟩, ⟨areaIndex (0,1,8),true,(65713/250000)⟩, ⟨areaIndex (5,7,8),true,(95919/500000)⟩,
   ⟨areaIndex (4,7,8),true,(162657/1000000)⟩, ⟨areaIndex (0,5,7),true,(231483/1000000)⟩, ⟨areaIndex (2,3,7),true,(183471/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(122491/1000000)⟩, ⟨areaIndex (0,7,8),true,(69513/500000)⟩, ⟨areaIndex (0,3,5),true,(160883/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[4, 184, 174],⟨areaIndex (0,1,3),true,(112213/250000)⟩⟩, .regular ⟨.polynomial 25,[185, 11, 159],⟨areaIndex (0,3,7),true,(162513/500000)⟩⟩,
   .regular ⟨.polynomial 26,[152, 183, 3],⟨areaIndex (0,3,7),false,(239653/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 184, 159],⟨areaIndex (0,5,9),true,(417483/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 185, 4],⟨areaIndex (0,8,9),true,(347863/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 180, 13],⟨areaIndex (1,2,3),true,(414611/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 9, 168],⟨areaIndex (1,2,8),true,(327941/1000000)⟩⟩, .regular ⟨.polynomial 63,[98, 15, 23],⟨areaIndex (2,5,7),false,(143867/500000)⟩⟩,
   .regular ⟨.polynomial 32,[173, 170, 14],⟨areaIndex (2,4,8),true,(348657/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 171, 14],⟨areaIndex (2,5,8),true,(41879/100000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 171, 166],⟨areaIndex (2,5,9),true,(19997/62500)⟩⟩, .regular ⟨.polynomial 36,[135, 169, 17],⟨areaIndex (3,4,7),true,(395927/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(395927/1000000)⟩, ⟨areaIndex (2,5,9),true,(19997/62500)⟩, ⟨areaIndex (2,5,8),true,(41879/100000)⟩,
   ⟨areaIndex (2,4,8),true,(348657/1000000)⟩, ⟨areaIndex (2,5,7),false,(143867/500000)⟩, ⟨areaIndex (1,2,8),true,(327941/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(414611/1000000)⟩, ⟨areaIndex (0,8,9),true,(347863/1000000)⟩, ⟨areaIndex (0,5,9),true,(417483/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(239653/500000)⟩, ⟨areaIndex (0,3,7),true,(162513/500000)⟩, ⟨areaIndex (0,1,3),true,(112213/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(414611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[168, 187, 197, 17, 24, 189],⟨areaIndex (3,5,8),true,(77753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[35, 176, 24, 44, 37, 181, 27],⟨areaIndex (3,7,9),true,(105233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[12, 173, 25, 199, 27, 106, 7],⟨areaIndex (2,5,8),false,(56587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[13, 174, 26, 200, 39, 1],⟨areaIndex (3,8,9),true,(11219/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[167, 2, 198, 15, 167],⟨areaIndex (0,3,7),false,(95349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[168, 1, 13, 202, 168],⟨areaIndex (0,8,9),false,(507707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[158, 7, 184, 27, 208, 207],⟨areaIndex (0,2,7),true,(30009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[159, 8, 185, 28, 111, 180],⟨areaIndex (3,5,7),false,(115991/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 26, 183, 23, 8, 14],⟨areaIndex (1,2,7),true,(14577/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[1, 27, 180, 8, 20, 29],⟨areaIndex (0,7,8),true,(18079/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 28, 181, 9, 192, 31],⟨areaIndex (2,3,8),true,(90893/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(90893/500000)⟩, ⟨areaIndex (0,7,8),true,(18079/125000)⟩, ⟨areaIndex (1,2,7),true,(14577/100000)⟩,
   ⟨areaIndex (3,5,7),false,(115991/200000)⟩, ⟨areaIndex (0,2,7),true,(30009/200000)⟩, ⟨areaIndex (0,8,9),false,(507707/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(95349/200000)⟩, ⟨areaIndex (3,8,9),true,(11219/62500)⟩, ⟨areaIndex (2,5,8),false,(56587/100000)⟩,
   ⟨areaIndex (3,7,9),true,(105233/500000)⟩, ⟨areaIndex (3,5,8),true,(77753/500000)⟩, ⟨areaIndex (1,2,5),true,(414611/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 29, 182, 10, 191, 13, 185],⟨areaIndex (2,8,9),true,(129393/1000000)⟩⟩, .regular ⟨.polynomial 41,[183, 25],⟨areaIndex (0,3,9),true,(715687/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[178, 210, 2],⟨areaIndex (0,2,8),false,(593469/1000000)⟩⟩, .regular ⟨.polynomial 43,[211, 4, 185],⟨areaIndex (0,3,7),true,(41329/125000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 31, 190],⟨areaIndex (1,2,8),true,(335571/1000000)⟩⟩, .regular ⟨.polynomial 58,[15, 187, 34],⟨areaIndex (3,5,7),true,(55043/125000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 192, 1, 32, 14],⟨areaIndex (1,2,7),true,(18447/125000)⟩⟩, .regular ⟨.polynomial 64,[220, 191, 42, 201, 122],⟨areaIndex (0,3,4),true,(158681/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 8, 216, 202, 184],⟨areaIndex (3,4,8),true,(140781/1000000)⟩⟩, .regular ⟨.polynomial 66,[44, 9, 217, 202, 185],⟨areaIndex (3,5,8),true,(155933/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[218, 19, 8, 192, 16],⟨areaIndex (3,8,9),true,(180667/1000000)⟩⟩, .regular ⟨.polynomial 10,[204, 193, 43, 1, 14],⟨areaIndex (2,3,8),true,(181921/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(181921/1000000)⟩, ⟨areaIndex (3,8,9),true,(180667/1000000)⟩, ⟨areaIndex (3,5,8),true,(155933/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(140781/1000000)⟩, ⟨areaIndex (0,3,4),true,(158681/500000)⟩, ⟨areaIndex (1,2,7),true,(18447/125000)⟩,
   ⟨areaIndex (3,5,7),true,(55043/125000)⟩, ⟨areaIndex (1,2,8),true,(335571/1000000)⟩, ⟨areaIndex (0,3,7),true,(41329/125000)⟩,
   ⟨areaIndex (0,2,8),false,(593469/1000000)⟩, ⟨areaIndex (0,3,9),true,(715687/1000000)⟩, ⟨areaIndex (2,8,9),true,(129393/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 50,[228, 25, 32, 23, 176],⟨areaIndex (0,2,5),true,(48533/200000)⟩⟩, .regular ⟨.polynomial 51,[0, 197, 219, 206, 127],⟨areaIndex (0,3,5),true,(325049/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 43, 45, 196, 17],⟨areaIndex (0,7,8),true,(73243/500000)⟩⟩, .regular ⟨.polynomial 12,[229, 206, 13, 217, 182],⟨areaIndex (0,2,9),true,(15329/125000)⟩⟩,
   .regular ⟨.polynomial 14,[198, 0, 202, 14, 4, 221, 21],⟨areaIndex (2,3,7),true,(46721/250000)⟩⟩, .regular ⟨.polynomial 15,[197, 40, 222, 217, 37, 216, 184],⟨areaIndex (0,5,7),true,(117241/500000)⟩⟩,
   .regular ⟨.polynomial 17,[207, 216, 204, 219, 33, 217, 189],⟨areaIndex (4,7,8),true,(162821/1000000)⟩⟩, .regular ⟨.polynomial 18,[45, 217, 205, 219, 33, 218, 190],⟨areaIndex (5,7,8),true,(192869/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[43, 34, 218, 7, 228, 31, 135],⟨areaIndex (0,1,8),true,(274643/1000000)⟩⟩, .regular ⟨.polynomial 61,[220, 35, 203, 32, 219, 47, 136],⟨areaIndex (1,7,8),true,(24797/250000)⟩⟩,
   .regular ⟨.polynomial 20,[206, 15, 219, 5, 222, 211, 191],⟨areaIndex (2,5,7),true,(33881/250000)⟩⟩, .regular ⟨.polynomial 53,[19, 22, 228, 11, 21, 209, 20],⟨areaIndex (3,7,9),true,(212747/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(212747/1000000)⟩, ⟨areaIndex (2,5,7),true,(33881/250000)⟩, ⟨areaIndex (1,7,8),true,(24797/250000)⟩,
   ⟨areaIndex (0,1,8),true,(274643/1000000)⟩, ⟨areaIndex (5,7,8),true,(192869/1000000)⟩, ⟨areaIndex (4,7,8),true,(162821/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(117241/500000)⟩, ⟨areaIndex (2,3,7),true,(46721/250000)⟩, ⟨areaIndex (0,2,9),true,(15329/125000)⟩,
   ⟨areaIndex (0,7,8),true,(73243/500000)⟩, ⟨areaIndex (0,3,5),true,(325049/1000000)⟩, ⟨areaIndex (0,2,5),true,(48533/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 68,[47, 37, 10, 226, 201, 185, 192],⟨areaIndex (0,2,9),true,(7671/62500)⟩⟩, .regular ⟨.polynomial 22,[208, 211, 38, 207, 216, 5, 140],⟨areaIndex (7,8,9),true,(58077/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 234, 224],⟨areaIndex (0,1,3),true,(460643/1000000)⟩⟩, .regular ⟨.polynomial 54,[203, 235, 15],⟨areaIndex (0,2,8),false,(296667/500000)⟩⟩,
   .regular ⟨.polynomial 69,[32, 13, 214],⟨areaIndex (0,2,8),true,(389531/1000000)⟩⟩, .regular ⟨.polynomial 25,[237, 14, 211],⟨areaIndex (0,3,7),true,(166243/500000)⟩⟩,
   .regular ⟨.polynomial 26,[204, 235, 6],⟨areaIndex (0,3,7),false,(14827/31250)⟩⟩, .regular ⟨.polynomial 27,[13, 236, 211],⟨areaIndex (0,5,9),true,(210241/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 237, 6],⟨areaIndex (0,8,9),true,(8891/25000)⟩⟩, .regular ⟨.polynomial 29,[26, 232, 16],⟨areaIndex (1,2,3),true,(21373/50000)⟩⟩,
   .regular ⟨.polynomial 62,[27, 12, 220],⟨areaIndex (1,2,8),true,(84941/250000)⟩⟩, .regular ⟨.polynomial 63,[150, 18, 29],⟨areaIndex (2,5,7),false,(69943/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(69943/250000)⟩, ⟨areaIndex (1,2,8),true,(84941/250000)⟩, ⟨areaIndex (1,2,3),true,(21373/50000)⟩,
   ⟨areaIndex (0,8,9),true,(8891/25000)⟩, ⟨areaIndex (0,5,9),true,(210241/500000)⟩, ⟨areaIndex (0,3,7),false,(14827/31250)⟩,
   ⟨areaIndex (0,3,7),true,(166243/500000)⟩, ⟨areaIndex (0,2,8),true,(389531/1000000)⟩, ⟨areaIndex (0,2,8),false,(296667/500000)⟩,
   ⟨areaIndex (0,1,3),true,(460643/1000000)⟩, ⟨areaIndex (7,8,9),true,(58077/500000)⟩, ⟨areaIndex (0,2,9),true,(7671/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[225, 222, 17],⟨areaIndex (2,4,8),true,(348821/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 223, 17],⟨areaIndex (2,5,8),true,(421393/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 223, 218],⟨areaIndex (2,5,9),true,(80381/250000)⟩⟩, .regular ⟨.polynomial 36,[30, 221, 20],⟨areaIndex (3,4,7),true,(198301/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(21373/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[217, 29, 249, 12, 27, 234],⟨areaIndex (3,5,8),true,(156671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 228, 27, 46, 40, 233, 31],⟨areaIndex (3,7,9),true,(21277/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[12, 225, 28, 251, 30, 158, 7],⟨areaIndex (2,5,8),false,(558711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[13, 226, 29, 252, 42, 1],⟨areaIndex (3,8,9),true,(181987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[219, 0, 12, 253, 219],⟨areaIndex (0,8,9),false,(63153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[209, 6, 235, 29, 161, 230],⟨areaIndex (3,5,7),false,(575787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 27, 233, 24, 6, 12],⟨areaIndex (1,2,7),true,(153567/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(153567/1000000)⟩, ⟨areaIndex (3,5,7),false,(575787/1000000)⟩, ⟨areaIndex (0,8,9),false,(63153/125000)⟩,
   ⟨areaIndex (3,8,9),true,(181987/1000000)⟩, ⟨areaIndex (2,5,8),false,(558711/1000000)⟩, ⟨areaIndex (3,7,9),true,(21277/100000)⟩,
   ⟨areaIndex (3,5,8),true,(156671/1000000)⟩, ⟨areaIndex (1,2,5),true,(21373/50000)⟩, ⟨areaIndex (3,4,7),true,(198301/500000)⟩,
   ⟨areaIndex (2,5,9),true,(80381/250000)⟩, ⟨areaIndex (2,5,8),true,(421393/1000000)⟩, ⟨areaIndex (2,4,8),true,(348821/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[1, 28, 230, 6, 18, 30],⟨areaIndex (0,7,8),true,(37311/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 29, 231, 7, 242, 32],⟨areaIndex (2,3,8),true,(92201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 232, 8, 241, 11, 235],⟨areaIndex (2,8,9),true,(12991/100000)⟩⟩, .regular ⟨.polynomial 41,[233, 25],⟨areaIndex (0,3,9),true,(179001/250000)⟩⟩,
   .regular ⟨.polynomial 42,[228, 260, 2],⟨areaIndex (0,2,8),false,(590853/1000000)⟩⟩, .regular ⟨.polynomial 43,[261, 4, 235],⟨areaIndex (0,3,7),true,(83811/250000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 32, 240],⟨areaIndex (1,2,8),true,(69151/200000)⟩⟩, .regular ⟨.polynomial 59,[14, 241, 0, 32, 11],⟨areaIndex (1,2,7),true,(7751/50000)⟩⟩,
   .regular ⟨.polynomial 64,[269, 240, 42, 250, 171],⟨areaIndex (0,3,4),true,(159937/500000)⟩⟩, .regular ⟨.polynomial 65,[0, 7, 265, 251, 233],⟨areaIndex (3,4,8),true,(14227/100000)⟩⟩,
   .regular ⟨.polynomial 66,[44, 8, 266, 251, 234],⟨areaIndex (3,5,8),true,(157599/1000000)⟩⟩, .regular ⟨.polynomial 10,[252, 241, 42, 0, 12],⟨areaIndex (2,3,8),true,(184703/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(184703/1000000)⟩, ⟨areaIndex (3,5,8),true,(157599/1000000)⟩, ⟨areaIndex (3,4,8),true,(14227/100000)⟩,
   ⟨areaIndex (0,3,4),true,(159937/500000)⟩, ⟨areaIndex (1,2,7),true,(7751/50000)⟩, ⟨areaIndex (1,2,8),true,(69151/200000)⟩,
   ⟨areaIndex (0,3,7),true,(83811/250000)⟩, ⟨areaIndex (0,2,8),false,(590853/1000000)⟩, ⟨areaIndex (0,3,9),true,(179001/250000)⟩,
   ⟨areaIndex (2,8,9),true,(12991/100000)⟩, ⟨areaIndex (2,3,8),true,(92201/500000)⟩, ⟨areaIndex (0,7,8),true,(37311/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[276, 21, 28, 19, 224],⟨areaIndex (0,2,5),true,(250791/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 245, 267, 254, 175],⟨areaIndex (0,3,5),true,(163759/500000)⟩⟩,
   .regular ⟨.polynomial 70,[8, 39, 44, 45, 15],⟨areaIndex (0,2,7),true,(155013/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 43, 45, 245, 16],⟨areaIndex (0,7,8),true,(18771/125000)⟩⟩,
   .regular ⟨.polynomial 14,[246, 39, 250, 12, 4, 269, 18],⟨areaIndex (2,3,7),true,(23549/125000)⟩⟩, .regular ⟨.polynomial 15,[245, 38, 270, 265, 33, 264, 232],⟨areaIndex (0,5,7),true,(23653/100000)⟩⟩,
   .regular ⟨.polynomial 17,[255, 264, 252, 267, 29, 265, 237],⟨areaIndex (4,7,8),true,(40711/250000)⟩⟩, .regular ⟨.polynomial 18,[44, 265, 253, 267, 29, 266, 238],⟨areaIndex (5,7,8),true,(48363/250000)⟩⟩,
   .regular ⟨.polynomial 67,[41, 30, 266, 7, 276, 27, 183],⟨areaIndex (0,1,8),true,(7089/25000)⟩⟩, .regular ⟨.polynomial 61,[268, 31, 251, 28, 267, 46, 184],⟨areaIndex (1,7,8),true,(100933/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[254, 14, 267, 5, 270, 259, 239],⟨areaIndex (2,5,7),true,(34143/250000)⟩⟩, .regular ⟨.polynomial 53,[17, 20, 276, 11, 19, 257, 18],⟨areaIndex (3,7,9),true,(5387/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5387/25000)⟩, ⟨areaIndex (2,5,7),true,(34143/250000)⟩, ⟨areaIndex (1,7,8),true,(100933/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(7089/25000)⟩, ⟨areaIndex (5,7,8),true,(48363/250000)⟩, ⟨areaIndex (4,7,8),true,(40711/250000)⟩,
   ⟨areaIndex (0,5,7),true,(23653/100000)⟩, ⟨areaIndex (2,3,7),true,(23549/125000)⟩, ⟨areaIndex (0,7,8),true,(18771/125000)⟩,
   ⟨areaIndex (0,2,7),true,(155013/1000000)⟩, ⟨areaIndex (0,3,5),true,(163759/500000)⟩, ⟨areaIndex (0,2,5),true,(250791/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 68,[45, 33, 10, 274, 249, 233, 240],⟨areaIndex (0,2,9),true,(127799/1000000)⟩⟩, .regular ⟨.polynomial 22,[256, 259, 34, 255, 264, 5, 188],⟨areaIndex (7,8,9),true,(931/8000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 282, 272],⟨areaIndex (0,1,3),true,(11739/25000)⟩⟩, .regular ⟨.polynomial 69,[12, 11, 261],⟨areaIndex (0,2,8),true,(398181/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[284, 12, 258],⟨areaIndex (0,3,7),true,(42021/125000)⟩⟩, .regular ⟨.polynomial 26,[251, 282, 5],⟨areaIndex (0,3,7),false,(471731/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 283, 258],⟨areaIndex (0,5,9),true,(42253/100000)⟩⟩, .regular ⟨.polynomial 28,[15, 284, 5],⟨areaIndex (0,8,9),true,(359543/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 279, 15],⟨areaIndex (1,2,3),true,(109103/250000)⟩⟩, .regular ⟨.polynomial 62,[25, 11, 267],⟨areaIndex (1,2,8),true,(348953/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[271, 268, 15],⟨areaIndex (2,4,8),true,(87211/250000)⟩⟩, .regular ⟨.polynomial 34,[39, 269, 15],⟨areaIndex (2,5,7),false,(272259/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(272259/1000000)⟩, ⟨areaIndex (2,4,8),true,(87211/250000)⟩, ⟨areaIndex (1,2,8),true,(348953/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(109103/250000)⟩, ⟨areaIndex (0,8,9),true,(359543/1000000)⟩, ⟨areaIndex (0,5,9),true,(42253/100000)⟩,
   ⟨areaIndex (0,3,7),false,(471731/1000000)⟩, ⟨areaIndex (0,3,7),true,(42021/125000)⟩, ⟨areaIndex (0,2,8),true,(398181/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(11739/25000)⟩, ⟨areaIndex (7,8,9),true,(931/8000)⟩, ⟨areaIndex (0,2,9),true,(127799/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[13, 270, 16],⟨areaIndex (2,5,8),true,(26439/62500)⟩⟩, .regular ⟨.polynomial 35,[14, 270, 265],⟨areaIndex (2,5,9),true,(80643/250000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 268, 19],⟨areaIndex (3,4,7),true,(199057/500000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(109103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[264, 28, 296, 12, 26, 281],⟨areaIndex (3,5,8),true,(158237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[11, 271, 25, 297, 28, 204, 5],⟨areaIndex (2,5,8),false,(55361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[12, 272, 26, 298, 38, 18],⟨areaIndex (3,8,9),true,(91819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[265, 0, 11, 299, 265],⟨areaIndex (0,8,9),false,(503573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[255, 5, 281, 27, 207, 276],⟨areaIndex (3,5,7),false,(286973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 25, 279, 22, 5, 11],⟨areaIndex (1,2,7),true,(39849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[1, 26, 276, 5, 17, 28],⟨areaIndex (0,7,8),true,(151633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 27, 277, 6, 288, 30],⟨areaIndex (2,3,8),true,(185919/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(185919/1000000)⟩, ⟨areaIndex (0,7,8),true,(151633/1000000)⟩, ⟨areaIndex (1,2,7),true,(39849/250000)⟩,
   ⟨areaIndex (3,5,7),false,(286973/500000)⟩, ⟨areaIndex (0,8,9),false,(503573/1000000)⟩, ⟨areaIndex (3,8,9),true,(91819/500000)⟩,
   ⟨areaIndex (2,5,8),false,(55361/100000)⟩, ⟨areaIndex (3,5,8),true,(158237/1000000)⟩, ⟨areaIndex (1,2,5),true,(109103/250000)⟩,
   ⟨areaIndex (3,4,7),true,(199057/500000)⟩, ⟨areaIndex (2,5,9),true,(80643/250000)⟩, ⟨areaIndex (2,5,8),true,(26439/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 28, 278, 7, 287, 10, 281],⟨areaIndex (2,8,9),true,(65099/500000)⟩⟩, .regular ⟨.polynomial 41,[279, 23],⟨areaIndex (0,3,9),true,(28649/40000)⟩⟩,
   .regular ⟨.polynomial 42,[274, 306, 2],⟨areaIndex (0,2,8),false,(73667/125000)⟩⟩, .regular ⟨.polynomial 43,[307, 4, 281],⟨areaIndex (0,3,7),true,(337633/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 30, 286],⟨areaIndex (1,2,8),true,(353329/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 287, 0, 30, 11],⟨areaIndex (1,2,7),true,(40119/250000)⟩⟩,
   .regular ⟨.polynomial 64,[315, 286, 40, 296, 217],⟨areaIndex (0,3,4),true,(321763/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 7, 311, 297, 279],⟨areaIndex (3,4,8),true,(71617/500000)⟩⟩,
   .regular ⟨.polynomial 66,[42, 8, 312, 297, 280],⟨areaIndex (3,5,8),true,(19837/125000)⟩⟩, .regular ⟨.polynomial 10,[298, 287, 40, 0, 12],⟨areaIndex (2,3,8),true,(18607/100000)⟩⟩,
   .regular ⟨.polynomial 50,[322, 20, 27, 18, 270],⟨areaIndex (0,2,5),true,(1603/6250)⟩⟩, .regular ⟨.polynomial 51,[0, 291, 313, 300, 221],⟨areaIndex (0,3,5),true,(329247/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(329247/1000000)⟩, ⟨areaIndex (0,2,5),true,(1603/6250)⟩, ⟨areaIndex (2,3,8),true,(18607/100000)⟩,
   ⟨areaIndex (3,5,8),true,(19837/125000)⟩, ⟨areaIndex (3,4,8),true,(71617/500000)⟩, ⟨areaIndex (0,3,4),true,(321763/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(40119/250000)⟩, ⟨areaIndex (1,2,8),true,(353329/1000000)⟩, ⟨areaIndex (0,3,7),true,(337633/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(73667/125000)⟩, ⟨areaIndex (0,3,9),true,(28649/40000)⟩, ⟨areaIndex (2,8,9),true,(65099/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 70,[8, 37, 42, 43, 15],⟨areaIndex (0,2,7),true,(157979/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 41, 43, 291, 16],⟨areaIndex (0,7,8),true,(152127/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[292, 37, 296, 12, 4, 315, 18],⟨areaIndex (2,3,7),true,(95119/500000)⟩⟩, .regular ⟨.polynomial 15,[291, 36, 316, 311, 32, 310, 278],⟨areaIndex (0,5,7),true,(238049/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[301, 310, 298, 313, 29, 311, 283],⟨areaIndex (4,7,8),true,(162847/1000000)⟩⟩, .regular ⟨.polynomial 18,[42, 311, 299, 313, 28, 312, 284],⟨areaIndex (5,7,8),true,(193827/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[39, 29, 312, 7, 322, 26, 229],⟨areaIndex (0,1,8),true,(4532/15625)⟩⟩, .regular ⟨.polynomial 61,[314, 30, 297, 27, 313, 44, 230],⟨areaIndex (1,7,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 20,[300, 14, 313, 5, 316, 305, 285],⟨areaIndex (2,5,7),true,(137461/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 20, 322, 11, 19, 303, 18],⟨areaIndex (3,7,9),true,(216977/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[43, 32, 10, 320, 295, 279, 286],⟨areaIndex (0,2,9),true,(13157/100000)⟩⟩, .regular ⟨.polynomial 22,[302, 305, 33, 301, 310, 5, 234],⟨areaIndex (7,8,9),true,(116521/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(116521/1000000)⟩, ⟨areaIndex (0,2,9),true,(13157/100000)⟩, ⟨areaIndex (3,7,9),true,(216977/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(137461/1000000)⟩, ⟨areaIndex (1,7,8),true,(51063/500000)⟩, ⟨areaIndex (0,1,8),true,(4532/15625)⟩,
   ⟨areaIndex (5,7,8),true,(193827/1000000)⟩, ⟨areaIndex (4,7,8),true,(162847/1000000)⟩, ⟨areaIndex (0,5,7),true,(238049/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(95119/500000)⟩, ⟨areaIndex (0,7,8),true,(152127/1000000)⟩, ⟨areaIndex (0,2,7),true,(157979/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[5, 328, 318],⟨areaIndex (0,1,3),true,(29753/62500)⟩⟩, .regular ⟨.polynomial 69,[12, 11, 307],⟨areaIndex (0,2,8),true,(201553/500000)⟩⟩,
   .regular ⟨.polynomial 25,[330, 12, 304],⟨areaIndex (0,3,7),true,(338127/1000000)⟩⟩, .regular ⟨.polynomial 26,[297, 328, 5],⟨areaIndex (0,3,7),false,(235117/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 329, 304],⟨areaIndex (0,5,9),true,(424049/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 330, 5],⟨areaIndex (0,8,9),true,(22603/62500)⟩⟩,
   .regular ⟨.polynomial 29,[24, 325, 15],⟨areaIndex (1,2,3),true,(221857/500000)⟩⟩, .regular ⟨.polynomial 71,[297, 291, 41],⟨areaIndex (1,2,5),false,(665059/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 12, 314],⟨areaIndex (1,2,8),true,(177801/500000)⟩⟩, .regular ⟨.polynomial 32,[318, 315, 16],⟨areaIndex (2,4,8),true,(348847/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 316, 16],⟨areaIndex (2,5,7),false,(266783/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 317, 17],⟨areaIndex (2,5,8),true,(13259/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(13259/31250)⟩, ⟨areaIndex (2,5,7),false,(266783/1000000)⟩, ⟨areaIndex (2,4,8),true,(348847/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(177801/500000)⟩, ⟨areaIndex (1,2,5),false,(665059/1000000)⟩, ⟨areaIndex (1,2,3),true,(221857/500000)⟩,
   ⟨areaIndex (0,8,9),true,(22603/62500)⟩, ⟨areaIndex (0,5,9),true,(424049/1000000)⟩, ⟨areaIndex (0,3,7),false,(235117/500000)⟩,
   ⟨areaIndex (0,3,7),true,(338127/1000000)⟩, ⟨areaIndex (0,2,8),true,(201553/500000)⟩, ⟨areaIndex (0,1,3),true,(29753/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[15, 317, 312],⟨areaIndex (2,5,9),true,(323461/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 315, 20],⟨areaIndex (3,4,7),true,(399081/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,5),true,(221857/500000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,3),false,(665059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[312, 30, 344, 14, 28, 329],⟨areaIndex (3,5,8),true,(39781/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[13, 319, 27, 345, 30, 252, 6],⟨areaIndex (2,5,8),false,(137569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[14, 320, 28, 346, 40, 20],⟨areaIndex (3,8,9),true,(92281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[313, 0, 13, 347, 313],⟨areaIndex (0,8,9),false,(502649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[303, 6, 329, 29, 255, 324],⟨areaIndex (3,5,7),false,(142923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 27, 327, 24, 6, 12],⟨areaIndex (1,2,7),true,(163821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[1, 28, 324, 5, 19, 30],⟨areaIndex (0,7,8),true,(153363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 29, 325, 6, 336, 32],⟨areaIndex (2,3,8),true,(93729/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(93729/500000)⟩, ⟨areaIndex (0,7,8),true,(153363/1000000)⟩, ⟨areaIndex (1,2,7),true,(163821/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(142923/250000)⟩, ⟨areaIndex (0,8,9),false,(502649/1000000)⟩, ⟨areaIndex (3,8,9),true,(92281/500000)⟩,
   ⟨areaIndex (2,5,8),false,(137569/250000)⟩, ⟨areaIndex (3,5,8),true,(39781/250000)⟩, ⟨areaIndex (1,2,3),false,(665059/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(221857/500000)⟩, ⟨areaIndex (3,4,7),true,(399081/1000000)⟩, ⟨areaIndex (2,5,9),true,(323461/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 326, 7, 335, 11, 329],⟨areaIndex (2,8,9),true,(13049/100000)⟩⟩, .regular ⟨.polynomial 41,[327, 25],⟨areaIndex (0,3,9),true,(716371/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[322, 354, 2],⟨areaIndex (0,2,8),false,(587797/1000000)⟩⟩, .regular ⟨.polynomial 43,[355, 4, 329],⟨areaIndex (0,3,7),true,(339363/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 32, 334],⟨areaIndex (1,2,8),true,(358947/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 335, 0, 32, 11],⟨areaIndex (1,2,7),true,(10291/62500)⟩⟩,
   .regular ⟨.polynomial 64,[363, 334, 42, 344, 265],⟨areaIndex (0,3,4),true,(161543/500000)⟩⟩, .regular ⟨.polynomial 65,[0, 7, 359, 345, 327],⟨areaIndex (3,4,8),true,(14409/100000)⟩⟩,
   .regular ⟨.polynomial 66,[44, 8, 360, 345, 328],⟨areaIndex (3,5,8),true,(3193/20000)⟩⟩, .regular ⟨.polynomial 10,[346, 335, 42, 0, 12],⟨areaIndex (2,3,8),true,(187633/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[370, 21, 29, 19, 318],⟨areaIndex (0,2,5),true,(65269/250000)⟩⟩, .regular ⟨.polynomial 51,[0, 339, 361, 348, 269],⟨areaIndex (0,3,5),true,(82661/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(82661/250000)⟩, ⟨areaIndex (0,2,5),true,(65269/250000)⟩, ⟨areaIndex (2,3,8),true,(187633/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3193/20000)⟩, ⟨areaIndex (3,4,8),true,(14409/100000)⟩, ⟨areaIndex (0,3,4),true,(161543/500000)⟩,
   ⟨areaIndex (1,2,7),true,(10291/62500)⟩, ⟨areaIndex (1,2,8),true,(358947/1000000)⟩, ⟨areaIndex (0,3,7),true,(339363/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(587797/1000000)⟩, ⟨areaIndex (0,3,9),true,(716371/1000000)⟩, ⟨areaIndex (2,8,9),true,(13049/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[8, 39, 44, 45, 15],⟨areaIndex (0,2,7),true,(40203/250000)⟩⟩, .regular ⟨.polynomial 60,[9, 43, 45, 339, 16],⟨areaIndex (0,7,8),true,(76891/500000)⟩⟩,
   .regular ⟨.polynomial 14,[340, 39, 344, 12, 4, 363, 18],⟨areaIndex (2,3,7),true,(191601/1000000)⟩⟩, .regular ⟨.polynomial 15,[339, 38, 364, 359, 34, 358, 326],⟨areaIndex (0,5,7),true,(119579/500000)⟩⟩,
   .regular ⟨.polynomial 17,[349, 358, 346, 361, 30, 359, 24],⟨areaIndex (4,7,8),true,(162889/1000000)⟩⟩, .regular ⟨.polynomial 18,[44, 359, 347, 361, 29, 360, 25],⟨areaIndex (5,7,8),true,(97089/500000)⟩⟩,
   .regular ⟨.polynomial 67,[41, 30, 360, 7, 370, 27, 277],⟨areaIndex (0,1,8),true,(147479/500000)⟩⟩, .regular ⟨.polynomial 61,[362, 31, 345, 28, 361, 46, 278],⟨areaIndex (1,7,8),true,(20619/200000)⟩⟩,
   .regular ⟨.polynomial 20,[348, 14, 361, 5, 364, 353, 333],⟨areaIndex (2,5,7),true,(138133/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 20, 370, 11, 19, 351, 18],⟨areaIndex (3,7,9),true,(218367/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[45, 33, 10, 368, 343, 327, 334],⟨areaIndex (0,2,9),true,(26881/200000)⟩⟩, .regular ⟨.polynomial 22,[350, 353, 34, 349, 358, 5, 282],⟨areaIndex (7,8,9),true,(14581/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(14581/125000)⟩, ⟨areaIndex (0,2,9),true,(26881/200000)⟩, ⟨areaIndex (3,7,9),true,(218367/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(138133/1000000)⟩, ⟨areaIndex (1,7,8),true,(20619/200000)⟩, ⟨areaIndex (0,1,8),true,(147479/500000)⟩,
   ⟨areaIndex (5,7,8),true,(97089/500000)⟩, ⟨areaIndex (4,7,8),true,(162889/1000000)⟩, ⟨areaIndex (0,5,7),true,(119579/500000)⟩,
   ⟨areaIndex (2,3,7),true,(191601/1000000)⟩, ⟨areaIndex (0,7,8),true,(76891/500000)⟩, ⟨areaIndex (0,2,7),true,(40203/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[5, 376, 366],⟨areaIndex (0,1,3),true,(240479/500000)⟩⟩, .regular ⟨.polynomial 69,[12, 11, 355],⟨areaIndex (0,2,8),true,(203797/500000)⟩⟩,
   .regular ⟨.polynomial 25,[378, 12, 352],⟨areaIndex (0,3,7),true,(169891/500000)⟩⟩, .regular ⟨.polynomial 26,[345, 376, 5],⟨areaIndex (0,3,7),false,(117211/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 377, 352],⟨areaIndex (0,5,9),true,(212579/500000)⟩⟩, .regular ⟨.polynomial 28,[15, 378, 5],⟨areaIndex (0,8,9),true,(36343/100000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 373, 15],⟨areaIndex (1,2,3),true,(449257/1000000)⟩⟩, .regular ⟨.polynomial 71,[345, 339, 42],⟨areaIndex (1,2,5),false,(66417/100000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 12, 362],⟨areaIndex (1,2,8),true,(360751/1000000)⟩⟩, .regular ⟨.polynomial 32,[366, 363, 16],⟨areaIndex (2,4,8),true,(348889/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 364, 16],⟨areaIndex (2,5,7),false,(131549/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 365, 17],⟨areaIndex (2,5,8),true,(425311/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(425311/1000000)⟩, ⟨areaIndex (2,5,7),false,(131549/500000)⟩, ⟨areaIndex (2,4,8),true,(348889/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(360751/1000000)⟩, ⟨areaIndex (1,2,5),false,(66417/100000)⟩, ⟨areaIndex (1,2,3),true,(449257/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(36343/100000)⟩, ⟨areaIndex (0,5,9),true,(212579/500000)⟩, ⟨areaIndex (0,3,7),false,(117211/250000)⟩,
   ⟨areaIndex (0,3,7),true,(169891/500000)⟩, ⟨areaIndex (0,2,8),true,(203797/500000)⟩, ⟨areaIndex (0,1,3),true,(240479/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[15, 365, 360],⟨areaIndex (2,5,9),true,(324133/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 363, 20],⟨areaIndex (3,4,7),true,(399979/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,5),true,(449257/1000000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,3),false,(66417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[360, 30, 392, 14, 28, 377],⟨areaIndex (3,5,8),true,(80009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[13, 367, 27, 393, 30, 300, 6],⟨areaIndex (2,5,8),false,(68447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[14, 368, 28, 394, 40, 20],⟨areaIndex (3,8,9),true,(92707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[361, 0, 13, 395, 361],⟨areaIndex (0,8,9),false,(501797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[351, 6, 377, 29, 303, 372],⟨areaIndex (3,5,7),false,(570027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 27, 375, 24, 6, 12],⟨areaIndex (1,2,7),true,(33461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[1, 28, 372, 5, 19, 30],⟨areaIndex (0,7,8),true,(38691/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 29, 373, 6, 384, 32],⟨areaIndex (2,3,8),true,(188687/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(188687/1000000)⟩, ⟨areaIndex (0,7,8),true,(38691/250000)⟩, ⟨areaIndex (1,2,7),true,(33461/200000)⟩,
   ⟨areaIndex (3,5,7),false,(570027/1000000)⟩, ⟨areaIndex (0,8,9),false,(501797/1000000)⟩, ⟨areaIndex (3,8,9),true,(92707/500000)⟩,
   ⟨areaIndex (2,5,8),false,(68447/125000)⟩, ⟨areaIndex (3,5,8),true,(80009/500000)⟩, ⟨areaIndex (1,2,3),false,(66417/100000)⟩,
   ⟨areaIndex (1,2,5),true,(449257/1000000)⟩, ⟨areaIndex (3,4,7),true,(399979/1000000)⟩, ⟨areaIndex (2,5,9),true,(324133/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 374, 7, 383, 11, 377],⟨areaIndex (2,8,9),true,(130709/1000000)⟩⟩, .regular ⟨.polynomial 41,[375, 25],⟨areaIndex (0,3,9),true,(358249/500000)⟩⟩,
   .regular ⟨.polynomial 42,[370, 402, 2],⟨areaIndex (0,2,8),false,(73321/125000)⟩⟩, .regular ⟨.polynomial 43,[403, 4, 377],⟨areaIndex (0,3,7),true,(85191/250000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 32, 382],⟨areaIndex (1,2,8),true,(1817/5000)⟩⟩, .regular ⟨.polynomial 59,[14, 383, 0, 32, 11],⟨areaIndex (1,2,7),true,(167973/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[411, 382, 42, 392, 313],⟨areaIndex (0,3,4),true,(64831/200000)⟩⟩, .regular ⟨.polynomial 65,[0, 7, 407, 393, 375],⟨areaIndex (3,4,8),true,(144779/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[44, 8, 408, 393, 376],⟨areaIndex (3,5,8),true,(8021/50000)⟩⟩, .regular ⟨.polynomial 10,[394, 383, 42, 0, 12],⟨areaIndex (2,3,8),true,(94411/500000)⟩⟩,
   .regular ⟨.polynomial 50,[418, 21, 29, 19, 366],⟨areaIndex (0,2,5),true,(132279/500000)⟩⟩, .regular ⟨.polynomial 51,[0, 387, 409, 396, 317],⟨areaIndex (0,3,5),true,(331703/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(331703/1000000)⟩, ⟨areaIndex (0,2,5),true,(132279/500000)⟩, ⟨areaIndex (2,3,8),true,(94411/500000)⟩,
   ⟨areaIndex (3,5,8),true,(8021/50000)⟩, ⟨areaIndex (3,4,8),true,(144779/1000000)⟩, ⟨areaIndex (0,3,4),true,(64831/200000)⟩,
   ⟨areaIndex (1,2,7),true,(167973/1000000)⟩, ⟨areaIndex (1,2,8),true,(1817/5000)⟩, ⟨areaIndex (0,3,7),true,(85191/250000)⟩,
   ⟨areaIndex (0,2,8),false,(73321/125000)⟩, ⟨areaIndex (0,3,9),true,(358249/500000)⟩, ⟨areaIndex (2,8,9),true,(130709/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 70,[8, 39, 44, 45, 15],⟨areaIndex (0,2,7),true,(162963/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 43, 45, 387, 16],⟨areaIndex (0,7,8),true,(77549/500000)⟩⟩,
   .regular ⟨.polynomial 14,[388, 39, 392, 12, 4, 411, 18],⟨areaIndex (2,3,7),true,(24087/125000)⟩⟩, .regular ⟨.polynomial 15,[387, 38, 412, 407, 34, 406, 374],⟨areaIndex (0,5,7),true,(239991/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[397, 406, 394, 409, 30, 407, 24],⟨areaIndex (4,7,8),true,(163113/1000000)⟩⟩, .regular ⟨.polynomial 18,[44, 407, 395, 409, 29, 408, 25],⟨areaIndex (5,7,8),true,(7787/40000)⟩⟩,
   .regular ⟨.polynomial 67,[41, 30, 408, 7, 418, 27, 325],⟨areaIndex (0,1,8),true,(149361/500000)⟩⟩, .regular ⟨.polynomial 61,[410, 31, 393, 28, 409, 46, 326],⟨areaIndex (1,7,8),true,(51919/500000)⟩⟩,
   .regular ⟨.polynomial 20,[396, 14, 409, 5, 412, 401, 381],⟨areaIndex (2,5,7),true,(34667/250000)⟩⟩, .regular ⟨.polynomial 53,[17, 20, 418, 11, 19, 399, 18],⟨areaIndex (3,7,9),true,(13717/62500)⟩⟩,
   .regular ⟨.polynomial 68,[45, 33, 10, 416, 391, 375, 382],⟨areaIndex (0,2,9),true,(68279/500000)⟩⟩, .regular ⟨.polynomial 22,[398, 401, 34, 397, 406, 5, 330],⟨areaIndex (7,8,9),true,(3649/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3649/31250)⟩, ⟨areaIndex (0,2,9),true,(68279/500000)⟩, ⟨areaIndex (3,7,9),true,(13717/62500)⟩,
   ⟨areaIndex (2,5,7),true,(34667/250000)⟩, ⟨areaIndex (1,7,8),true,(51919/500000)⟩, ⟨areaIndex (0,1,8),true,(149361/500000)⟩,
   ⟨areaIndex (5,7,8),true,(7787/40000)⟩, ⟨areaIndex (4,7,8),true,(163113/1000000)⟩, ⟨areaIndex (0,5,7),true,(239991/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(24087/125000)⟩, ⟨areaIndex (0,7,8),true,(77549/500000)⟩, ⟨areaIndex (0,2,7),true,(162963/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[5, 424, 414],⟨areaIndex (0,1,3),true,(242361/500000)⟩⟩, .regular ⟨.polynomial 69,[12, 11, 403],⟨areaIndex (0,2,8),true,(411061/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[426, 12, 400],⟨areaIndex (0,3,7),true,(170549/500000)⟩⟩, .regular ⟨.polynomial 26,[393, 424, 5],⟨areaIndex (0,3,7),false,(467739/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 425, 400],⟨areaIndex (0,5,9),true,(425991/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 426, 5],⟨areaIndex (0,8,9),true,(182433/500000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 421, 15],⟨areaIndex (1,2,3),true,(453669/1000000)⟩⟩, .regular ⟨.polynomial 71,[393, 387, 42],⟨areaIndex (1,2,5),false,(331749/500000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 12, 410],⟨areaIndex (1,2,8),true,(364811/1000000)⟩⟩, .regular ⟨.polynomial 32,[414, 411, 16],⟨areaIndex (2,4,8),true,(349113/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 412, 16],⟨areaIndex (2,5,7),false,(259901/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 413, 17],⟨areaIndex (2,5,8),true,(426343/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(426343/1000000)⟩, ⟨areaIndex (2,5,7),false,(259901/1000000)⟩, ⟨areaIndex (2,4,8),true,(349113/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(364811/1000000)⟩, ⟨areaIndex (1,2,5),false,(331749/500000)⟩, ⟨areaIndex (1,2,3),true,(453669/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(182433/500000)⟩, ⟨areaIndex (0,5,9),true,(425991/1000000)⟩, ⟨areaIndex (0,3,7),false,(467739/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(170549/500000)⟩, ⟨areaIndex (0,2,8),true,(411061/1000000)⟩, ⟨areaIndex (0,1,3),true,(242361/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[15, 413, 408],⟨areaIndex (2,5,9),true,(81167/250000)⟩⟩, .regular ⟨.polynomial 36,[29, 411, 20],⟨areaIndex (3,4,7),true,(100223/250000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,5),true,(453669/1000000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,3),false,(331749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[408, 30, 440, 14, 28, 425],⟨areaIndex (3,5,8),true,(160701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[13, 415, 27, 441, 30, 348, 6],⟨areaIndex (2,5,8),false,(545399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[14, 416, 28, 442, 40, 20],⟨areaIndex (3,8,9),true,(186097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[409, 0, 13, 443, 409],⟨areaIndex (0,8,9),false,(250557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[399, 6, 425, 29, 351, 420],⟨areaIndex (3,5,7),false,(56869/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 27, 423, 24, 6, 12],⟨areaIndex (1,2,7),true,(170111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[1, 28, 420, 5, 19, 30],⟨areaIndex (0,7,8),true,(156011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 29, 421, 6, 432, 32],⟨areaIndex (2,3,8),true,(18967/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(18967/100000)⟩, ⟨areaIndex (0,7,8),true,(156011/1000000)⟩, ⟨areaIndex (1,2,7),true,(170111/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(56869/100000)⟩, ⟨areaIndex (0,8,9),false,(250557/500000)⟩, ⟨areaIndex (3,8,9),true,(186097/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(545399/1000000)⟩, ⟨areaIndex (3,5,8),true,(160701/1000000)⟩, ⟨areaIndex (1,2,3),false,(331749/500000)⟩,
   ⟨areaIndex (1,2,5),true,(453669/1000000)⟩, ⟨areaIndex (3,4,7),true,(100223/250000)⟩, ⟨areaIndex (2,5,9),true,(81167/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 422, 7, 431, 11, 425],⟨areaIndex (2,8,9),true,(26177/200000)⟩⟩, .regular ⟨.polynomial 41,[423, 25],⟨areaIndex (0,3,9),true,(358309/500000)⟩⟩,
   .regular ⟨.polynomial 72,[37, 23, 35],⟨areaIndex (0,2,3),true,(696757/1000000)⟩⟩, .regular ⟨.polynomial 42,[419, 451, 3],⟨areaIndex (0,2,8),false,(117117/200000)⟩⟩,
   .regular ⟨.polynomial 43,[452, 5, 426],⟨areaIndex (0,3,7),true,(342011/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 33, 431],⟨areaIndex (1,2,8),true,(366949/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 432, 0, 33, 12],⟨areaIndex (1,2,7),true,(34131/200000)⟩⟩, .regular ⟨.polynomial 64,[4, 431, 43, 441, 362],⟨areaIndex (0,3,4),true,(5082/15625)⟩⟩,
   .regular ⟨.polynomial 65,[0, 8, 456, 442, 424],⟨areaIndex (3,4,8),true,(29077/200000)⟩⟩, .regular ⟨.polynomial 66,[45, 9, 457, 442, 425],⟨areaIndex (3,5,8),true,(6441/40000)⟩⟩,
   .regular ⟨.polynomial 10,[443, 432, 43, 0, 13],⟨areaIndex (2,3,8),true,(9489/50000)⟩⟩, .regular ⟨.polynomial 50,[467, 22, 30, 20, 415],⟨areaIndex (0,2,5),true,(133657/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(133657/500000)⟩, ⟨areaIndex (2,3,8),true,(9489/50000)⟩, ⟨areaIndex (3,5,8),true,(6441/40000)⟩,
   ⟨areaIndex (3,4,8),true,(29077/200000)⟩, ⟨areaIndex (0,3,4),true,(5082/15625)⟩, ⟨areaIndex (1,2,7),true,(34131/200000)⟩,
   ⟨areaIndex (1,2,8),true,(366949/1000000)⟩, ⟨areaIndex (0,3,7),true,(342011/1000000)⟩, ⟨areaIndex (0,2,8),false,(117117/200000)⟩,
   ⟨areaIndex (0,2,3),true,(696757/1000000)⟩, ⟨areaIndex (0,3,9),true,(358309/500000)⟩, ⟨areaIndex (2,8,9),true,(26177/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 51,[0, 436, 458, 445, 366],⟨areaIndex (0,3,5),true,(16627/50000)⟩⟩, .regular ⟨.polynomial 73,[22, 437, 450, 446, 421],⟨areaIndex (2,4,5),true,(168571/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 41, 46, 47, 17],⟨areaIndex (0,2,7),true,(82357/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 45, 47, 437, 18],⟨areaIndex (0,7,8),true,(39081/250000)⟩⟩,
   .regular ⟨.polynomial 14,[438, 41, 442, 14, 5, 461, 20],⟨areaIndex (2,3,7),true,(96779/500000)⟩⟩, .regular ⟨.polynomial 17,[446, 455, 443, 458, 31, 456, 25],⟨areaIndex (4,7,8),true,(16331/100000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 456, 444, 458, 30, 457, 26],⟨areaIndex (5,7,8),true,(48773/250000)⟩⟩, .regular ⟨.polynomial 20,[443, 12, 456, 2, 459, 448, 428],⟨areaIndex (2,5,7),true,(69549/500000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 19, 465, 9, 18, 446, 16],⟨areaIndex (3,7,9),true,(220393/1000000)⟩⟩, .regular ⟨.polynomial 68,[44, 32, 8, 463, 438, 422, 429],⟨areaIndex (0,2,9),true,(69113/500000)⟩⟩,
   .regular ⟨.polynomial 22,[445, 448, 33, 444, 453, 3, 377],⟨areaIndex (7,8,9),true,(58433/500000)⟩⟩, .regular ⟨.polynomial 23,[457, 443, 447, 448, 9, 2, 378],⟨areaIndex (4,7,9),true,(15207/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(15207/125000)⟩, ⟨areaIndex (7,8,9),true,(58433/500000)⟩, ⟨areaIndex (0,2,9),true,(69113/500000)⟩,
   ⟨areaIndex (3,7,9),true,(220393/1000000)⟩, ⟨areaIndex (2,5,7),true,(69549/500000)⟩, ⟨areaIndex (5,7,8),true,(48773/250000)⟩,
   ⟨areaIndex (4,7,8),true,(16331/100000)⟩, ⟨areaIndex (2,3,7),true,(96779/500000)⟩, ⟨areaIndex (0,7,8),true,(39081/250000)⟩,
   ⟨areaIndex (0,2,7),true,(82357/500000)⟩, ⟨areaIndex (2,4,5),true,(168571/1000000)⟩, ⟨areaIndex (0,3,5),true,(16627/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 69,[9, 8, 450],⟨areaIndex (0,2,8),true,(207019/500000)⟩⟩, .regular ⟨.polynomial 26,[439, 470, 4],⟨areaIndex (0,3,7),false,(233409/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 471, 3],⟨areaIndex (0,8,9),true,(36619/100000)⟩⟩, .regular ⟨.polynomial 29,[20, 466, 10],⟨areaIndex (1,2,3),true,(457213/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[457, 453, 4],⟨areaIndex (2,4,9),true,(38457/125000)⟩⟩, .regular ⟨.polynomial 34,[9, 455, 10],⟨areaIndex (2,5,8),true,(42719/100000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 452, 12],⟨areaIndex (3,4,7),true,(80339/200000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (1,2,5),true,(457213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[448, 21, 480, 7, 19, 465],⟨areaIndex (3,5,8),true,(129/800)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[7, 455, 17, 481, 31, 12],⟨areaIndex (3,8,9),true,(11667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[448, 0, 7, 482, 448],⟨areaIndex (0,8,9),false,(500539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[438, 4, 464, 18, 390, 459],⟨areaIndex (3,5,7),false,(283819/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(283819/500000)⟩, ⟨areaIndex (0,8,9),false,(500539/1000000)⟩, ⟨areaIndex (3,8,9),true,(11667/62500)⟩,
   ⟨areaIndex (3,5,8),true,(129/800)⟩, ⟨areaIndex (1,2,5),true,(457213/1000000)⟩, ⟨areaIndex (3,4,7),true,(80339/200000)⟩,
   ⟨areaIndex (2,5,8),true,(42719/100000)⟩, ⟨areaIndex (2,4,9),true,(38457/125000)⟩, ⟨areaIndex (1,2,3),true,(457213/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(36619/100000)⟩, ⟨areaIndex (0,3,7),false,(233409/500000)⟩, ⟨areaIndex (0,2,8),true,(207019/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 17, 458, 3, 469, 19],⟨areaIndex (2,3,8),true,(190453/1000000)⟩⟩, .regular ⟨.polynomial 41,[459, 14],⟨areaIndex (0,3,9),true,(179179/250000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 1, 486, 471, 454],⟨areaIndex (3,5,8),true,(40377/250000)⟩⟩, .regular ⟨.polynomial 10,[472, 461, 22, 0, 3],⟨areaIndex (2,3,8),true,(190541/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[462, 18, 466, 2, 0, 485, 5],⟨areaIndex (2,3,7),true,(777/4000)⟩⟩, .regular ⟨.polynomial 61,[480, 11, 463, 9, 479, 21, 396],⟨areaIndex (1,7,8),true,(20989/200000)⟩⟩,
   .regular ⟨.polynomial 74,[452, 447, 13],⟨areaIndex (1,2,4),false,(704783/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(704783/1000000)⟩, ⟨areaIndex (1,7,8),true,(20989/200000)⟩, ⟨areaIndex (2,3,7),true,(777/4000)⟩,
   ⟨areaIndex (2,3,8),true,(190541/1000000)⟩, ⟨areaIndex (3,5,8),true,(40377/250000)⟩, ⟨areaIndex (0,3,9),true,(179179/250000)⟩,
   ⟨areaIndex (2,3,8),true,(190453/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(704783/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(20989/200000)⟩, ⟨areaIndex (2,3,7),true,(777/4000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmmpStage0
