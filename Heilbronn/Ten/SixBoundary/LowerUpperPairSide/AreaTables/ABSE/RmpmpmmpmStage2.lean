module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((18677/62500),(7689/10000)), ((26527/200000),(201211/500000)), ((253081/500000),(440599/500000)), ((12723/20000),(907/1000)), ((26527/200000),(421939/500000)), ((12723/20000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((45127/200000),(160893/250000)), ((185621/1000000),(623697/1000000)), ((91717/200000),(440599/500000)), ((29203/125000),(21111/31250)), ((165327/200000),(1)), ((24847/200000),(537521/1000000))]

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
  [⟨areaIndex (4,5,9),false,(79584380637/100000000000)⟩, ⟨areaIndex (3,5,9),false,(159777589/200000000)⟩, ⟨areaIndex (2,5,9),false,(382955352201/500000000000)⟩,
   ⟨areaIndex (2,3,9),false,(38655910207/100000000000)⟩, ⟨areaIndex (2,3,5),false,(476463467/500000000)⟩, ⟨areaIndex (1,4,9),false,(173473/200000)⟩,
   ⟨areaIndex (1,3,9),false,(27157718569/40000000000)⟩, ⟨areaIndex (1,3,5),false,(197532989/200000000)⟩, ⟨areaIndex (1,3,4),false,(173473/200000)⟩,
   ⟨areaIndex (1,2,9),false,(402368332323/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(748563/1000000)⟩, ⟨areaIndex (1,2,3),false,(678946641/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(43823/62500)⟩, ⟨areaIndex (0,4,9),false,(424253283583/500000000000)⟩, ⟨areaIndex (0,3,9),false,(156553/200000)⟩,
   ⟨areaIndex (0,2,9),false,(325892371301/500000000000)⟩, ⟨areaIndex (0,2,3),false,(4452967219/5000000000)⟩, ⟨areaIndex (0,1,9),false,(147642209267/200000000000)⟩,
   ⟨areaIndex (0,1,8),false,(33258596511/50000000000)⟩, ⟨areaIndex (0,1,4),false,(463660949/625000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (0,1,2),false,(5755700907/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(999556241/3125000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(12723/20000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(572802241/5000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(34357217293/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (79584380637/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (159777589/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (382955352201/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (38655910207/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (476463467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (173473/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (27157718569/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197532989/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (173473/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (402368332323/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (748563/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (678946641/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (43823/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (424253283583/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (156553/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (325892371301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4452967219/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (147642209267/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (33258596511/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (463660949/625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (5755700907/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (999556241/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (12723/20000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (572802241/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (34357217293/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation33 : Relation := .six 1 3 4 7 8 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 1 3 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,1,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,5,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,3,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,3,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 8 9 0 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 8 9 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,7,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,1,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,2,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,4,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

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
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 62, 39],⟨areaIndex (0,3,7),false,(259297/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 43, 25],⟨areaIndex (1,4,8),false,(136273/200000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 44, 47, 45, 0],⟨areaIndex (1,7,9),true,(53709/500000)⟩⟩, .regular ⟨.polynomial 3,[67, 39, 66, 42, 7],⟨areaIndex (0,2,7),true,(94959/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 42, 68, 51, 15],⟨areaIndex (0,3,8),true,(142123/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 43, 52, 45, 16],⟨areaIndex (3,5,8),true,(182199/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 34, 60, 45, 5],⟨areaIndex (2,7,9),true,(316/3125)⟩⟩, .regular ⟨.polynomial 7,[52, 30, 51, 31, 7],⟨areaIndex (1,8,9),true,(29619/250000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 58, 32, 57, 34, 55, 14],⟨areaIndex (4,5,8),true,(163571/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 72, 63, 49, 68, 45, 11],⟨areaIndex (0,3,7),true,(76011/500000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 1, 70, 47, 73, 40, 14],⟨areaIndex (0,4,8),true,(68639/500000)⟩⟩, .regular ⟨.polynomial 11,[63, 34, 49, 55, 58, 45, 12],⟨areaIndex (1,2,8),true,(102193/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(102193/1000000)⟩, ⟨areaIndex (0,4,8),true,(68639/500000)⟩, ⟨areaIndex (0,3,7),true,(76011/500000)⟩,
   ⟨areaIndex (4,5,8),true,(163571/1000000)⟩, ⟨areaIndex (1,8,9),true,(29619/250000)⟩, ⟨areaIndex (2,7,9),true,(316/3125)⟩,
   ⟨areaIndex (3,5,8),true,(182199/1000000)⟩, ⟨areaIndex (0,3,8),true,(142123/1000000)⟩, ⟨areaIndex (0,2,7),true,(94959/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(53709/500000)⟩, ⟨areaIndex (1,4,8),false,(136273/200000)⟩, ⟨areaIndex (0,3,7),false,(259297/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 66, 72, 9, 79, 40, 32],⟨areaIndex (5,7,9),true,(7209/62500)⟩⟩, .regular ⟨.polynomial 13,[9, 67, 6],⟨areaIndex (0,2,9),true,(289079/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 67, 41],⟨areaIndex (0,3,9),true,(328123/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 62, 53],⟨areaIndex (1,2,3),true,(288193/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 8, 43],⟨areaIndex (1,3,9),true,(76119/250000)⟩⟩, .regular ⟨.polynomial 17,[11, 44, 40],⟨areaIndex (3,5,9),true,(368199/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 42, 41],⟨areaIndex (4,5,9),true,(349571/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(288193/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[62],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[40, 65, 77, 88, 8, 73, 54],⟨areaIndex (2,7,9),true,(60207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[38, 0, 77, 19, 83, 63, 5],⟨areaIndex (3,5,7),true,(218847/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(218847/1000000)⟩, ⟨areaIndex (2,7,9),true,(60207/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(288193/1000000)⟩, ⟨areaIndex (4,5,9),true,(349571/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(368199/1000000)⟩, ⟨areaIndex (1,3,9),true,(76119/250000)⟩, ⟨areaIndex (1,2,3),true,(288193/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(328123/1000000)⟩, ⟨areaIndex (0,2,9),true,(289079/1000000)⟩, ⟨areaIndex (5,7,9),true,(7209/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[39, 1, 78, 20, 80, 59, 47],⟨areaIndex (5,7,8),true,(119539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[39, 52, 78, 20, 94, 9, 76],⟨areaIndex (1,2,8),true,(11619/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[39, 50, 79, 15, 45, 43],⟨areaIndex (0,1,8),false,(659957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[38, 65, 74, 1, 7, 6],⟨areaIndex (2,5,8),false,(619049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[7, 4, 64, 67, 8, 77],⟨areaIndex (1,5,7),true,(26953/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 5, 65, 68, 8],⟨areaIndex (3,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 5, 63, 66, 99, 97, 95],⟨areaIndex (0,1,7),true,(60471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 6, 64, 67, 72, 62, 61],⟨areaIndex (3,4,7),true,(32229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[33, 55, 59, 26, 22, 89, 86],⟨areaIndex (0,7,8),true,(9987/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[34, 56, 60, 27, 17, 13, 84],⟨areaIndex (1,2,8),true,(27689/200000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 63],⟨areaIndex (0,2,3),true,(17493/25000)⟩⟩, .regular ⟨.polynomial 23,[64, 10],⟨areaIndex (2,3,5),true,(719389/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(719389/1000000)⟩, ⟨areaIndex (0,2,3),true,(17493/25000)⟩, ⟨areaIndex (1,2,8),true,(27689/200000)⟩,
   ⟨areaIndex (0,7,8),true,(9987/100000)⟩, ⟨areaIndex (3,4,7),true,(32229/250000)⟩, ⟨areaIndex (0,1,7),true,(60471/500000)⟩,
   ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (1,5,7),true,(26953/200000)⟩, ⟨areaIndex (2,5,8),false,(619049/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(659957/1000000)⟩, ⟨areaIndex (1,2,8),true,(11619/100000)⟩, ⟨areaIndex (5,7,8),true,(119539/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[5, 3, 79],⟨areaIndex (0,1,8),true,(78453/250000)⟩⟩, .regular ⟨.polynomial 25,[3, 84, 75],⟨areaIndex (1,2,3),true,(64889/200000)⟩⟩,
   .regular ⟨.polynomial 26,[86, 84, 6],⟨areaIndex (1,3,4),true,(78729/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 82, 14],⟨areaIndex (1,5,8),true,(43413/125000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 73, 15],⟨areaIndex (2,5,8),true,(305539/1000000)⟩⟩, .regular ⟨.polynomial 29,[77, 18, 28],⟨areaIndex (2,5,9),true,(164379/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 78, 105, 81, 21],⟨areaIndex (0,2,7),true,(100353/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 2, 23, 81, 22],⟨areaIndex (1,2,8),true,(27769/200000)⟩⟩,
   .regular ⟨.polynomial 5,[93, 82, 91, 8, 55],⟨areaIndex (3,5,8),true,(185677/1000000)⟩⟩, .regular ⟨.polynomial 31,[112, 9, 105, 25, 52],⟨areaIndex (0,2,5),true,(759/8000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 77, 104, 10, 24],⟨areaIndex (0,3,5),true,(105029/1000000)⟩⟩, .regular ⟨.polynomial 8,[70, 8, 71, 96, 28, 94, 53],⟨areaIndex (4,5,8),true,(89079/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(89079/500000)⟩, ⟨areaIndex (0,3,5),true,(105029/1000000)⟩, ⟨areaIndex (0,2,5),true,(759/8000)⟩,
   ⟨areaIndex (3,5,8),true,(185677/1000000)⟩, ⟨areaIndex (1,2,8),true,(27769/200000)⟩, ⟨areaIndex (0,2,7),true,(100353/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(164379/500000)⟩, ⟨areaIndex (2,5,8),true,(305539/1000000)⟩, ⟨areaIndex (1,5,8),true,(43413/125000)⟩,
   ⟨areaIndex (1,3,4),true,(78729/250000)⟩, ⟨areaIndex (1,2,3),true,(64889/200000)⟩, ⟨areaIndex (0,1,8),true,(78453/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[70, 9, 72, 96, 73, 95, 54],⟨areaIndex (4,7,8),true,(23523/250000)⟩⟩, .regular ⟨.polynomial 9,[77, 3, 103, 13, 34, 85, 51],⟨areaIndex (0,3,7),true,(161753/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[98, 8, 78, 30, 33, 86, 29],⟨areaIndex (1,7,9),true,(153579/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 3, 4, 88, 5, 81, 30],⟨areaIndex (0,4,8),true,(7897/50000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 106, 5, 1, 119, 80, 72],⟨areaIndex (5,7,9),true,(15349/125000)⟩⟩, .regular ⟨.polynomial 35,[22, 3, 101],⟨areaIndex (0,1,3),true,(75139/200000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 108, 31],⟨areaIndex (0,2,9),true,(313767/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 102, 93],⟨areaIndex (1,2,3),true,(64969/200000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 5, 3],⟨areaIndex (1,5,9),true,(6424/15625)⟩⟩, .regular ⟨.polynomial 17,[12, 84, 80],⟨areaIndex (3,5,9),true,(371677/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 82, 81],⟨areaIndex (4,5,9),true,(182079/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 83, 81],⟨areaIndex (4,7,9),true,(70023/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(70023/250000)⟩, ⟨areaIndex (4,5,9),true,(182079/500000)⟩, ⟨areaIndex (3,5,9),true,(371677/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(6424/15625)⟩, ⟨areaIndex (1,2,3),true,(64969/200000)⟩, ⟨areaIndex (0,2,9),true,(313767/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(75139/200000)⟩, ⟨areaIndex (5,7,9),true,(15349/125000)⟩, ⟨areaIndex (0,4,8),true,(7897/50000)⟩,
   ⟨areaIndex (1,7,9),true,(153579/1000000)⟩, ⟨areaIndex (0,3,7),true,(161753/1000000)⟩, ⟨areaIndex (4,7,8),true,(23523/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(64969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[34, 104, 28, 30, 6, 112, 93],⟨areaIndex (2,7,9),true,(12411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[35, 105, 29, 31, 123, 23, 92],⟨areaIndex (3,4,7),true,(6481/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[80, 12, 117, 32, 119, 23, 86],⟨areaIndex (5,7,8),true,(125037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[79, 2, 118, 21, 17, 28, 6],⟨areaIndex (3,5,7),true,(233743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[78, 89, 118, 13, 84, 82],⟨areaIndex (0,1,8),false,(164967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[77, 104, 113, 22, 12, 31],⟨areaIndex (0,3,8),true,(147307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[78, 105, 114, 23, 6, 46],⟨areaIndex (2,5,8),false,(153507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[76, 5, 114, 116, 135, 21, 126],⟨areaIndex (0,5,7),true,(94289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[48, 4, 105, 108, 8, 118],⟨areaIndex (1,5,7),true,(148943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[49, 5, 106, 109, 49],⟨areaIndex (2,3,7),false,(580257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[0, 100, 104, 109, 25, 24, 2],⟨areaIndex (0,5,8),true,(12013/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12013/125000)⟩, ⟨areaIndex (2,3,7),false,(580257/1000000)⟩, ⟨areaIndex (1,5,7),true,(148943/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(94289/1000000)⟩, ⟨areaIndex (2,5,8),false,(153507/250000)⟩, ⟨areaIndex (0,3,8),true,(147307/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(164967/250000)⟩, ⟨areaIndex (3,5,7),true,(233743/1000000)⟩, ⟨areaIndex (5,7,8),true,(125037/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(6481/50000)⟩, ⟨areaIndex (2,7,9),true,(12411/100000)⟩, ⟨areaIndex (1,2,5),true,(64969/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 8, 105, 108, 141, 139, 35],⟨areaIndex (0,1,7),true,(126443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 106, 109, 114, 104, 103],⟨areaIndex (3,4,7),true,(1047/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[75, 97, 101, 29, 24, 5, 128],⟨areaIndex (0,7,8),true,(101153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[76, 98, 102, 30, 19, 14, 126],⟨areaIndex (1,2,8),true,(73489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, false⟩,[76, 99, 100, 28, 121, 19],⟨areaIndex (1,8,9),true,(64571/500000)⟩⟩, .regular ⟨.polynomial 22,[2, 106],⟨areaIndex (0,2,3),true,(701003/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[107, 14],⟨areaIndex (2,3,5),true,(724887/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 132, 106],⟨areaIndex (0,3,9),true,(333307/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 127, 118],⟨areaIndex (1,2,3),true,(166489/500000)⟩⟩, .regular ⟨.polynomial 26,[129, 127, 7],⟨areaIndex (1,3,4),true,(507/1600)⟩⟩,
   .regular ⟨.polynomial 39,[129, 5, 109],⟨areaIndex (1,3,9),true,(157571/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 126, 19],⟨areaIndex (1,5,8),true,(18349/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(18349/50000)⟩, ⟨areaIndex (1,3,9),true,(157571/500000)⟩, ⟨areaIndex (1,3,4),true,(507/1600)⟩,
   ⟨areaIndex (1,2,3),true,(166489/500000)⟩, ⟨areaIndex (0,3,9),true,(333307/1000000)⟩, ⟨areaIndex (2,3,5),true,(724887/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(701003/1000000)⟩, ⟨areaIndex (1,8,9),true,(64571/500000)⟩, ⟨areaIndex (1,2,8),true,(73489/500000)⟩,
   ⟨areaIndex (0,7,8),true,(101153/1000000)⟩, ⟨areaIndex (3,4,7),true,(1047/8000)⟩, ⟨areaIndex (0,1,7),true,(126443/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[120, 117, 20],⟨areaIndex (2,5,8),true,(311037/1000000)⟩⟩, .regular ⟨.polynomial 29,[121, 23, 32],⟨areaIndex (2,5,9),true,(169951/500000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 122, 40, 125, 65],⟨areaIndex (0,2,7),true,(50531/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 2, 26, 125, 66],⟨areaIndex (1,2,8),true,(18437/125000)⟩⟩,
   .regular ⟨.polynomial 5,[137, 126, 135, 9, 99],⟨areaIndex (3,5,8),true,(18643/100000)⟩⟩, .regular ⟨.polynomial 31,[156, 10, 42, 28, 96],⟨areaIndex (0,2,5),true,(257/2500)⟩⟩,
   .regular ⟨.polynomial 32,[0, 121, 148, 11, 68],⟨areaIndex (0,3,5),true,(106761/1000000)⟩⟩, .regular ⟨.polynomial 8,[114, 9, 115, 140, 32, 138, 97],⟨areaIndex (4,5,8),true,(22553/125000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 10, 116, 140, 32, 139, 98],⟨areaIndex (4,7,8),true,(9451/100000)⟩⟩, .regular ⟨.polynomial 9,[121, 3, 147, 14, 13, 129, 95],⟨areaIndex (0,3,7),true,(165937/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[142, 8, 122, 33, 11, 130, 73],⟨areaIndex (1,7,9),true,(16709/100000)⟩⟩, .regular ⟨.polynomial 10,[17, 3, 4, 132, 5, 125, 74],⟨areaIndex (0,4,8),true,(160933/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(160933/1000000)⟩, ⟨areaIndex (1,7,9),true,(16709/100000)⟩, ⟨areaIndex (0,3,7),true,(165937/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9451/100000)⟩, ⟨areaIndex (4,5,8),true,(22553/125000)⟩, ⟨areaIndex (0,3,5),true,(106761/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(257/2500)⟩, ⟨areaIndex (3,5,8),true,(18643/100000)⟩, ⟨areaIndex (1,2,8),true,(18437/125000)⟩,
   ⟨areaIndex (0,2,7),true,(50531/500000)⟩, ⟨areaIndex (2,5,9),true,(169951/500000)⟩, ⟨areaIndex (2,5,8),true,(311037/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[145, 150, 5, 1, 163, 124, 116],⟨areaIndex (5,7,9),true,(1951/15625)⟩⟩, .regular ⟨.polynomial 40,[19, 120, 6, 129, 7, 124, 76],⟨areaIndex (0,8,9),true,(18673/200000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 121, 147, 130, 37, 125, 77],⟨areaIndex (1,8,9),true,(66339/500000)⟩⟩, .regular ⟨.polynomial 35,[26, 5, 147],⟨areaIndex (0,1,3),true,(19269/50000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 154, 5],⟨areaIndex (0,1,9),true,(386533/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 155, 39],⟨areaIndex (0,2,9),true,(79543/250000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 149, 140],⟨areaIndex (1,2,3),true,(41687/125000)⟩⟩, .regular ⟨.polynomial 16,[150, 4, 130],⟨areaIndex (1,3,9),true,(159339/500000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 131, 127],⟨areaIndex (3,5,9),true,(37243/100000)⟩⟩, .regular ⟨.polynomial 18,[13, 129, 128],⟨areaIndex (4,5,9),true,(45803/125000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 130, 128],⟨areaIndex (4,7,9),true,(28051/100000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(41687/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(41687/125000)⟩, ⟨areaIndex (4,7,9),true,(28051/100000)⟩, ⟨areaIndex (4,5,9),true,(45803/125000)⟩,
   ⟨areaIndex (3,5,9),true,(37243/100000)⟩, ⟨areaIndex (1,3,9),true,(159339/500000)⟩, ⟨areaIndex (1,2,3),true,(41687/125000)⟩,
   ⟨areaIndex (0,2,9),true,(79543/250000)⟩, ⟨areaIndex (0,1,9),true,(386533/1000000)⟩, ⟨areaIndex (0,1,3),true,(19269/50000)⟩,
   ⟨areaIndex (1,8,9),true,(66339/500000)⟩, ⟨areaIndex (0,8,9),true,(18673/200000)⟩, ⟨areaIndex (5,7,9),true,(1951/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[42, 151, 33, 35, 6, 159, 140],⟨areaIndex (2,7,9),true,(24947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[126, 14, 163, 36, 37, 25, 132],⟨areaIndex (5,7,8),true,(64109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[125, 1, 164, 23, 19, 31, 5],⟨areaIndex (3,5,7),true,(236151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[124, 135, 13, 15, 130, 128],⟨areaIndex (0,1,8),false,(41241/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[123, 150, 159, 24, 12, 34],⟨areaIndex (0,3,8),true,(148809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[124, 151, 160, 25, 5, 92],⟨areaIndex (2,5,8),false,(612843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[122, 40, 160, 162, 181, 23, 172],⟨areaIndex (0,5,7),true,(3779/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[94, 4, 151, 154, 7, 164],⟨areaIndex (1,5,7),true,(76029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[95, 5, 152, 155, 95],⟨areaIndex (2,3,7),false,(577849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[0, 146, 150, 155, 27, 26, 2],⟨areaIndex (0,5,8),true,(1528/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 8, 151, 154, 159, 149, 148],⟨areaIndex (3,4,7),true,(65957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[121, 22, 10, 155, 188, 186, 18],⟨areaIndex (0,1,7),true,(128641/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128641/1000000)⟩, ⟨areaIndex (3,4,7),true,(65957/500000)⟩, ⟨areaIndex (0,5,8),true,(1528/15625)⟩,
   ⟨areaIndex (2,3,7),false,(577849/1000000)⟩, ⟨areaIndex (1,5,7),true,(76029/500000)⟩, ⟨areaIndex (0,5,7),true,(3779/40000)⟩,
   ⟨areaIndex (2,5,8),false,(612843/1000000)⟩, ⟨areaIndex (0,3,8),true,(148809/1000000)⟩, ⟨areaIndex (0,1,8),false,(41241/62500)⟩,
   ⟨areaIndex (3,5,7),true,(236151/1000000)⟩, ⟨areaIndex (5,7,8),true,(64109/500000)⟩, ⟨areaIndex (2,7,9),true,(24947/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[121, 143, 147, 31, 26, 5, 174],⟨areaIndex (0,7,8),true,(50831/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[122, 144, 148, 32, 18, 13, 172],⟨areaIndex (1,2,8),true,(148993/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 151],⟨areaIndex (0,2,3),true,(87689/125000)⟩⟩, .regular ⟨.polynomial 23,[152, 13],⟨areaIndex (2,3,5),true,(182017/250000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 26, 151],⟨areaIndex (0,3,9),true,(167587/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 172, 163],⟨areaIndex (1,2,3),true,(334993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[174, 172, 7],⟨areaIndex (1,3,4),true,(158957/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 170, 17],⟨areaIndex (1,5,8),true,(93319/250000)⟩⟩,
   .regular ⟨.polynomial 28,[164, 161, 18],⟨areaIndex (2,5,8),true,(157109/500000)⟩⟩, .regular ⟨.polynomial 29,[165, 20, 32],⟨areaIndex (2,5,9),true,(342599/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 166, 40, 169, 109],⟨areaIndex (0,2,7),true,(1618/15625)⟩⟩, .regular ⟨.polynomial 30,[5, 2, 23, 169, 110],⟨areaIndex (1,2,8),true,(150249/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(150249/1000000)⟩, ⟨areaIndex (0,2,7),true,(1618/15625)⟩, ⟨areaIndex (2,5,9),true,(342599/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(157109/500000)⟩, ⟨areaIndex (1,5,8),true,(93319/250000)⟩, ⟨areaIndex (1,3,4),true,(158957/500000)⟩,
   ⟨areaIndex (1,2,3),true,(334993/1000000)⟩, ⟨areaIndex (0,3,9),true,(167587/500000)⟩, ⟨areaIndex (2,3,5),true,(182017/250000)⟩,
   ⟨areaIndex (0,2,3),true,(87689/125000)⟩, ⟨areaIndex (1,2,8),true,(148993/1000000)⟩, ⟨areaIndex (0,7,8),true,(50831/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[181, 170, 179, 8, 143],⟨areaIndex (3,5,8),true,(93433/500000)⟩⟩, .regular ⟨.polynomial 31,[200, 9, 42, 25, 140],⟨areaIndex (0,2,5),true,(26151/250000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 165, 192, 10, 112],⟨areaIndex (0,3,5),true,(26851/250000)⟩⟩, .regular ⟨.polynomial 8,[158, 8, 159, 184, 29, 182, 141],⟨areaIndex (4,5,8),true,(180877/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[158, 9, 160, 184, 29, 183, 142],⟨areaIndex (4,7,8),true,(94709/1000000)⟩⟩, .regular ⟨.polynomial 9,[165, 3, 191, 13, 12, 173, 139],⟨areaIndex (0,3,7),true,(167207/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[186, 8, 166, 30, 34, 174, 117],⟨areaIndex (1,7,9),true,(17039/100000)⟩⟩, .regular ⟨.polynomial 10,[16, 3, 4, 176, 5, 169, 118],⟨areaIndex (0,4,8),true,(40409/250000)⟩⟩,
   .regular ⟨.polynomial 12,[189, 194, 5, 1, 207, 168, 160],⟨areaIndex (5,7,9),true,(7839/62500)⟩⟩, .regular ⟨.polynomial 40,[18, 164, 6, 173, 7, 168, 120],⟨areaIndex (0,8,9),true,(23417/250000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 165, 191, 174, 34, 169, 121],⟨areaIndex (1,8,9),true,(33443/250000)⟩⟩, .regular ⟨.polynomial 35,[23, 5, 191],⟨areaIndex (0,1,3),true,(24303/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(24303/62500)⟩, ⟨areaIndex (1,8,9),true,(33443/250000)⟩, ⟨areaIndex (0,8,9),true,(23417/250000)⟩,
   ⟨areaIndex (5,7,9),true,(7839/62500)⟩, ⟨areaIndex (0,4,8),true,(40409/250000)⟩, ⟨areaIndex (1,7,9),true,(17039/100000)⟩,
   ⟨areaIndex (0,3,7),true,(167207/1000000)⟩, ⟨areaIndex (4,7,8),true,(94709/1000000)⟩, ⟨areaIndex (4,5,8),true,(180877/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(26851/250000)⟩, ⟨areaIndex (0,2,5),true,(26151/250000)⟩, ⟨areaIndex (3,5,8),true,(93433/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[24, 198, 5],⟨areaIndex (0,1,9),true,(392031/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 199, 36],⟨areaIndex (0,2,9),true,(321287/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 193, 184],⟨areaIndex (1,2,3),true,(336249/1000000)⟩⟩, .regular ⟨.polynomial 16,[194, 4, 174],⟨areaIndex (1,3,9),true,(79943/250000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 175, 171],⟨areaIndex (3,5,9),true,(186433/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 173, 172],⟨areaIndex (4,5,9),true,(366877/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 174, 172],⟨areaIndex (4,7,9),true,(280709/1000000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(336249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[40, 195, 31, 32, 6, 203, 184],⟨areaIndex (2,7,9),true,(62587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[170, 14, 207, 33, 35, 25, 176],⟨areaIndex (5,7,8),true,(25883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[169, 1, 208, 23, 19, 30, 5],⟨areaIndex (3,5,7),true,(119069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[168, 179, 13, 15, 174, 172],⟨areaIndex (0,1,8),false,(659853/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(659853/1000000)⟩, ⟨areaIndex (3,5,7),true,(119069/500000)⟩, ⟨areaIndex (5,7,8),true,(25883/200000)⟩,
   ⟨areaIndex (2,7,9),true,(62587/500000)⟩, ⟨areaIndex (1,2,5),true,(336249/1000000)⟩, ⟨areaIndex (4,7,9),true,(280709/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(366877/1000000)⟩, ⟨areaIndex (3,5,9),true,(186433/500000)⟩, ⟨areaIndex (1,3,9),true,(79943/250000)⟩,
   ⟨areaIndex (1,2,3),true,(336249/1000000)⟩, ⟨areaIndex (0,2,9),true,(321287/1000000)⟩, ⟨areaIndex (0,1,9),true,(392031/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[167, 194, 203, 24, 12, 33],⟨areaIndex (0,3,8),true,(74677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[168, 195, 204, 25, 5, 136],⟨areaIndex (2,5,8),false,(306233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[166, 39, 204, 206, 225, 23, 216],⟨areaIndex (0,5,7),true,(5909/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[138, 4, 195, 198, 7, 208],⟨areaIndex (1,5,7),true,(19189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[139, 5, 196, 199, 139],⟨areaIndex (2,3,7),false,(287931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[140, 28, 32, 199, 14, 9],⟨areaIndex (1,2,8),true,(75483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 191, 195, 200, 28, 27, 3],⟨areaIndex (0,5,8),true,(19649/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 196, 199, 204, 194, 193],⟨areaIndex (3,4,7),true,(66151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[166, 23, 11, 200, 233, 231, 19],⟨areaIndex (0,1,7),true,(129309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[166, 188, 192, 32, 27, 6, 219],⟨areaIndex (0,7,8),true,(50909/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 195],⟨areaIndex (0,2,3),true,(175417/250000)⟩⟩, .regular ⟨.polynomial 23,[196, 13],⟨areaIndex (2,3,5),true,(145853/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(145853/200000)⟩, ⟨areaIndex (0,2,3),true,(175417/250000)⟩, ⟨areaIndex (0,7,8),true,(50909/500000)⟩,
   ⟨areaIndex (0,1,7),true,(129309/1000000)⟩, ⟨areaIndex (3,4,7),true,(66151/500000)⟩, ⟨areaIndex (0,5,8),true,(19649/200000)⟩,
   ⟨areaIndex (1,2,8),true,(75483/500000)⟩, ⟨areaIndex (2,3,7),false,(287931/500000)⟩, ⟨areaIndex (1,5,7),true,(19189/125000)⟩,
   ⟨areaIndex (0,5,7),true,(5909/62500)⟩, ⟨areaIndex (2,5,8),false,(306233/500000)⟩, ⟨areaIndex (0,3,8),true,(74677/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[11, 26, 195],⟨areaIndex (0,3,9),true,(168011/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 216, 207],⟨areaIndex (1,2,3),true,(168483/500000)⟩⟩,
   .regular ⟨.polynomial 26,[218, 216, 6],⟨areaIndex (1,3,4),true,(159151/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 214, 17],⟨areaIndex (1,5,8),true,(375927/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[208, 205, 18],⟨areaIndex (2,5,8),true,(63083/200000)⟩⟩, .regular ⟨.polynomial 29,[209, 20, 32],⟨areaIndex (2,5,9),true,(171799/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 210, 40, 213, 153],⟨areaIndex (0,2,7),true,(104123/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 2, 23, 213, 154],⟨areaIndex (1,2,8),true,(151659/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[225, 214, 223, 8, 187],⟨areaIndex (3,5,8),true,(18703/100000)⟩⟩, .regular ⟨.polynomial 31,[244, 9, 42, 25, 184],⟨areaIndex (0,2,5),true,(52617/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 209, 236, 10, 156],⟨areaIndex (0,3,5),true,(107639/1000000)⟩⟩, .regular ⟨.polynomial 8,[202, 8, 203, 228, 29, 226, 185],⟨areaIndex (4,5,8),true,(2828/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(2828/15625)⟩, ⟨areaIndex (0,3,5),true,(107639/1000000)⟩, ⟨areaIndex (0,2,5),true,(52617/500000)⟩,
   ⟨areaIndex (3,5,8),true,(18703/100000)⟩, ⟨areaIndex (1,2,8),true,(151659/1000000)⟩, ⟨areaIndex (0,2,7),true,(104123/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(171799/500000)⟩, ⟨areaIndex (2,5,8),true,(63083/200000)⟩, ⟨areaIndex (1,5,8),true,(375927/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(159151/500000)⟩, ⟨areaIndex (1,2,3),true,(168483/500000)⟩, ⟨areaIndex (0,3,9),true,(168011/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[202, 9, 204, 228, 29, 227, 186],⟨areaIndex (4,7,8),true,(9479/100000)⟩⟩, .regular ⟨.polynomial 9,[209, 3, 235, 13, 12, 217, 183],⟨areaIndex (0,3,7),true,(33537/200000)⟩⟩,
   .regular ⟨.polynomial 34,[230, 8, 210, 30, 34, 218, 161],⟨areaIndex (1,7,9),true,(171451/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 3, 4, 220, 5, 213, 162],⟨areaIndex (0,4,8),true,(32369/200000)⟩⟩,
   .regular ⟨.polynomial 12,[233, 238, 5, 1, 251, 212, 204],⟨areaIndex (5,7,9),true,(125611/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 208, 6, 217, 7, 212, 164],⟨areaIndex (0,8,9),true,(93773/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 209, 235, 218, 34, 213, 165],⟨areaIndex (1,8,9),true,(8391/62500)⟩⟩, .regular ⟨.polynomial 35,[22, 5, 235],⟨areaIndex (0,1,3),true,(194997/500000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 242, 5],⟨areaIndex (0,1,9),true,(2461/6250)⟩⟩, .regular ⟨.polynomial 13,[14, 243, 36],⟨areaIndex (0,2,9),true,(322297/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 237, 228],⟨areaIndex (1,2,3),true,(337659/1000000)⟩⟩, .regular ⟨.polynomial 16,[238, 4, 218],⟨areaIndex (1,3,9),true,(5004/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(5004/15625)⟩, ⟨areaIndex (1,2,3),true,(337659/1000000)⟩, ⟨areaIndex (0,2,9),true,(322297/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(2461/6250)⟩, ⟨areaIndex (0,1,3),true,(194997/500000)⟩, ⟨areaIndex (1,8,9),true,(8391/62500)⟩,
   ⟨areaIndex (0,8,9),true,(93773/1000000)⟩, ⟨areaIndex (5,7,9),true,(125611/1000000)⟩, ⟨areaIndex (0,4,8),true,(32369/200000)⟩,
   ⟨areaIndex (1,7,9),true,(171451/1000000)⟩, ⟨areaIndex (0,3,7),true,(33537/200000)⟩, ⟨areaIndex (4,7,8),true,(9479/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[15, 219, 215],⟨areaIndex (3,5,9),true,(37303/100000)⟩⟩, .regular ⟨.polynomial 18,[13, 217, 216],⟨areaIndex (4,5,9),true,(22937/62500)⟩⟩,
   .regular ⟨.polynomial 37,[13, 218, 216],⟨areaIndex (4,7,9),true,(28079/100000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(337659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[40, 239, 30, 31, 6, 247, 228],⟨areaIndex (2,7,9),true,(125317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[214, 14, 251, 32, 34, 25, 220],⟨areaIndex (5,7,8),true,(129861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[213, 1, 252, 23, 19, 30, 5],⟨areaIndex (3,5,7),true,(59683/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[212, 223, 13, 15, 218, 216],⟨areaIndex (0,1,8),false,(164963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[211, 238, 247, 24, 12, 33],⟨areaIndex (0,3,8),true,(37383/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[212, 239, 248, 25, 5, 180],⟨areaIndex (2,5,8),false,(612273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[210, 38, 248, 250, 269, 23, 260],⟨areaIndex (0,5,7),true,(94569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[182, 4, 239, 242, 7, 252],⟨areaIndex (1,5,7),true,(154103/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(154103/1000000)⟩, ⟨areaIndex (0,5,7),true,(94569/1000000)⟩, ⟨areaIndex (2,5,8),false,(612273/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(37383/250000)⟩, ⟨areaIndex (0,1,8),false,(164963/250000)⟩, ⟨areaIndex (3,5,7),true,(59683/250000)⟩,
   ⟨areaIndex (5,7,8),true,(129861/1000000)⟩, ⟨areaIndex (2,7,9),true,(125317/1000000)⟩, ⟨areaIndex (1,2,5),true,(337659/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(28079/100000)⟩, ⟨areaIndex (4,5,9),true,(22937/62500)⟩, ⟨areaIndex (3,5,9),true,(37303/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[183, 5, 240, 243, 183],⟨areaIndex (2,3,7),false,(143817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[184, 28, 32, 243, 14, 9],⟨areaIndex (1,2,8),true,(30409/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 235, 239, 244, 28, 27, 3],⟨areaIndex (0,5,8),true,(49203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 240, 243, 248, 238, 237],⟨areaIndex (3,4,7),true,(132449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[210, 23, 11, 244, 277, 275, 19],⟨areaIndex (0,1,7),true,(129519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[210, 232, 236, 32, 27, 6, 263],⟨areaIndex (0,7,8),true,(25469/250000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 239],⟨areaIndex (0,2,3),true,(350863/500000)⟩⟩, .regular ⟨.polynomial 23,[240, 13],⟨areaIndex (2,3,5),true,(729711/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 26, 239],⟨areaIndex (0,3,9),true,(67261/200000)⟩⟩, .regular ⟨.polynomial 25,[7, 260, 251],⟨areaIndex (1,2,3),true,(67609/200000)⟩⟩,
   .regular ⟨.polynomial 26,[262, 260, 6],⟨areaIndex (1,3,4),true,(318449/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 258, 17],⟨areaIndex (1,5,8),true,(94241/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(94241/250000)⟩, ⟨areaIndex (1,3,4),true,(318449/1000000)⟩, ⟨areaIndex (1,2,3),true,(67609/200000)⟩,
   ⟨areaIndex (0,3,9),true,(67261/200000)⟩, ⟨areaIndex (2,3,5),true,(729711/1000000)⟩, ⟨areaIndex (0,2,3),true,(350863/500000)⟩,
   ⟨areaIndex (0,7,8),true,(25469/250000)⟩, ⟨areaIndex (0,1,7),true,(129519/1000000)⟩, ⟨areaIndex (3,4,7),true,(132449/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49203/500000)⟩, ⟨areaIndex (1,2,8),true,(30409/200000)⟩, ⟨areaIndex (2,3,7),false,(143817/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[252, 249, 18],⟨areaIndex (2,5,8),true,(315861/1000000)⟩⟩, .regular ⟨.polynomial 29,[253, 20, 32],⟨areaIndex (2,5,9),true,(42991/125000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 254, 40, 257, 197],⟨areaIndex (0,2,7),true,(52161/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 2, 23, 257, 198],⟨areaIndex (1,2,8),true,(30469/200000)⟩⟩,
   .regular ⟨.polynomial 5,[269, 258, 267, 8, 231],⟨areaIndex (3,5,8),true,(187091/1000000)⟩⟩, .regular ⟨.polynomial 31,[288, 9, 42, 25, 228],⟨areaIndex (0,2,5),true,(105509/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 253, 280, 10, 200],⟨areaIndex (0,3,5),true,(26933/250000)⟩⟩, .regular ⟨.polynomial 8,[246, 8, 247, 272, 29, 270, 229],⟨areaIndex (4,5,8),true,(45257/250000)⟩⟩,
   .regular ⟨.polynomial 33,[246, 9, 248, 272, 29, 271, 230],⟨areaIndex (4,7,8),true,(94821/1000000)⟩⟩, .regular ⟨.polynomial 9,[253, 3, 279, 13, 12, 261, 227],⟨areaIndex (0,3,7),true,(83937/500000)⟩⟩,
   .regular ⟨.polynomial 34,[274, 8, 254, 30, 34, 262, 205],⟨areaIndex (1,7,9),true,(171969/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 3, 4, 264, 5, 257, 206],⟨areaIndex (0,4,8),true,(80961/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(80961/500000)⟩, ⟨areaIndex (1,7,9),true,(171969/1000000)⟩, ⟨areaIndex (0,3,7),true,(83937/500000)⟩,
   ⟨areaIndex (4,7,8),true,(94821/1000000)⟩, ⟨areaIndex (4,5,8),true,(45257/250000)⟩, ⟨areaIndex (0,3,5),true,(26933/250000)⟩,
   ⟨areaIndex (0,2,5),true,(105509/1000000)⟩, ⟨areaIndex (3,5,8),true,(187091/1000000)⟩, ⟨areaIndex (1,2,8),true,(30469/200000)⟩,
   ⟨areaIndex (0,2,7),true,(52161/500000)⟩, ⟨areaIndex (2,5,9),true,(42991/125000)⟩, ⟨areaIndex (2,5,8),true,(315861/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[277, 282, 5, 1, 295, 256, 248],⟨areaIndex (5,7,9),true,(62849/500000)⟩⟩, .regular ⟨.polynomial 40,[18, 252, 6, 261, 7, 256, 208],⟨areaIndex (0,8,9),true,(11727/125000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 253, 279, 262, 34, 257, 209],⟨areaIndex (1,8,9),true,(8407/62500)⟩⟩, .regular ⟨.polynomial 35,[22, 5, 279],⟨areaIndex (0,1,3),true,(390393/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 286, 5],⟨areaIndex (0,1,9),true,(49311/125000)⟩⟩, .regular ⟨.polynomial 13,[14, 287, 36],⟨areaIndex (0,2,9),true,(322639/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 281, 272],⟨areaIndex (1,2,3),true,(67669/200000)⟩⟩, .regular ⟨.polynomial 16,[282, 4, 262],⟨areaIndex (1,3,9),true,(5008/15625)⟩⟩,
   .regular ⟨.polynomial 17,[15, 263, 259],⟨areaIndex (3,5,9),true,(373091/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 261, 260],⟨areaIndex (4,5,9),true,(91757/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 262, 260],⟨areaIndex (4,7,9),true,(280821/1000000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(67669/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(67669/200000)⟩, ⟨areaIndex (4,7,9),true,(280821/1000000)⟩, ⟨areaIndex (4,5,9),true,(91757/250000)⟩,
   ⟨areaIndex (3,5,9),true,(373091/1000000)⟩, ⟨areaIndex (1,3,9),true,(5008/15625)⟩, ⟨areaIndex (1,2,3),true,(67669/200000)⟩,
   ⟨areaIndex (0,2,9),true,(322639/1000000)⟩, ⟨areaIndex (0,1,9),true,(49311/125000)⟩, ⟨areaIndex (0,1,3),true,(390393/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(8407/62500)⟩, ⟨areaIndex (0,8,9),true,(11727/125000)⟩, ⟨areaIndex (5,7,9),true,(62849/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[40, 283, 30, 31, 6, 291, 272],⟨areaIndex (2,7,9),true,(25073/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[258, 14, 295, 32, 34, 25, 264],⟨areaIndex (5,7,8),true,(130033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[257, 1, 296, 23, 19, 30, 5],⟨areaIndex (3,5,7),true,(238951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[256, 267, 13, 15, 262, 260],⟨areaIndex (0,1,8),false,(659851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[255, 282, 291, 24, 12, 33],⟨areaIndex (0,3,8),true,(29919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[256, 283, 292, 25, 5, 224],⟨areaIndex (2,5,8),false,(612179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[254, 38, 292, 294, 313, 23, 304],⟨areaIndex (0,5,7),true,(94579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[226, 4, 283, 286, 7, 296],⟨areaIndex (1,5,7),true,(30873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[227, 5, 284, 287, 227],⟨areaIndex (2,3,7),false,(575049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[228, 28, 32, 287, 14, 9],⟨areaIndex (1,2,8),true,(3813/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 279, 283, 288, 28, 27, 3],⟨areaIndex (0,5,8),true,(98473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 9, 284, 287, 292, 282, 281],⟨areaIndex (3,4,7),true,(33127/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33127/250000)⟩, ⟨areaIndex (0,5,8),true,(98473/1000000)⟩, ⟨areaIndex (1,2,8),true,(3813/25000)⟩,
   ⟨areaIndex (2,3,7),false,(575049/1000000)⟩, ⟨areaIndex (1,5,7),true,(30873/200000)⟩, ⟨areaIndex (0,5,7),true,(94579/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(612179/1000000)⟩, ⟨areaIndex (0,3,8),true,(29919/200000)⟩, ⟨areaIndex (0,1,8),false,(659851/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(238951/1000000)⟩, ⟨areaIndex (5,7,8),true,(130033/1000000)⟩, ⟨areaIndex (2,7,9),true,(25073/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[254, 23, 11, 288, 321, 319, 19],⟨areaIndex (0,1,7),true,(129607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[254, 276, 280, 32, 27, 6, 307],⟨areaIndex (0,7,8),true,(1019/10000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 283],⟨areaIndex (0,2,3),true,(2807/4000)⟩⟩, .regular ⟨.polynomial 23,[284, 13],⟨areaIndex (2,3,5),true,(729883/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 26, 283],⟨areaIndex (0,3,9),true,(336411/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 304, 295],⟨areaIndex (1,2,3),true,(8463/25000)⟩⟩,
   .regular ⟨.polynomial 26,[306, 304, 6],⟨areaIndex (1,3,4),true,(79627/250000)⟩⟩, .regular ⟨.polynomial 27,[11, 302, 17],⟨areaIndex (1,5,8),true,(188699/500000)⟩⟩,
   .regular ⟨.polynomial 28,[296, 293, 18],⟨areaIndex (2,5,8),true,(316033/1000000)⟩⟩, .regular ⟨.polynomial 29,[297, 20, 32],⟨areaIndex (2,5,9),true,(344063/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 298, 40, 301, 241],⟨areaIndex (0,2,7),true,(104409/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 2, 23, 301, 242],⟨areaIndex (1,2,8),true,(30529/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(30529/200000)⟩, ⟨areaIndex (0,2,7),true,(104409/1000000)⟩, ⟨areaIndex (2,5,9),true,(344063/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(316033/1000000)⟩, ⟨areaIndex (1,5,8),true,(188699/500000)⟩, ⟨areaIndex (1,3,4),true,(79627/250000)⟩,
   ⟨areaIndex (1,2,3),true,(8463/25000)⟩, ⟨areaIndex (0,3,9),true,(336411/1000000)⟩, ⟨areaIndex (2,3,5),true,(729883/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(2807/4000)⟩, ⟨areaIndex (0,7,8),true,(1019/10000)⟩, ⟨areaIndex (0,1,7),true,(129607/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 5,[313, 302, 311, 8, 275],⟨areaIndex (3,5,8),true,(93557/500000)⟩⟩, .regular ⟨.polynomial 31,[332, 9, 42, 25, 272],⟨areaIndex (0,2,5),true,(3301/31250)⟩⟩,
   .regular ⟨.polynomial 32,[0, 297, 324, 10, 244],⟨areaIndex (0,3,5),true,(107771/1000000)⟩⟩, .regular ⟨.polynomial 8,[290, 8, 291, 316, 29, 314, 273],⟨areaIndex (4,5,8),true,(181041/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[290, 9, 292, 316, 29, 315, 274],⟨areaIndex (4,7,8),true,(94833/1000000)⟩⟩, .regular ⟨.polynomial 9,[297, 3, 323, 13, 12, 305, 271],⟨areaIndex (0,3,7),true,(10497/62500)⟩⟩,
   .regular ⟨.polynomial 34,[318, 8, 298, 30, 34, 306, 249],⟨areaIndex (1,7,9),true,(8611/50000)⟩⟩, .regular ⟨.polynomial 12,[320, 325, 4, 0, 338, 299, 291],⟨areaIndex (5,7,9),true,(125739/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 295, 5, 304, 6, 299, 251],⟨areaIndex (0,8,9),true,(18767/200000)⟩⟩, .regular ⟨.polynomial 41,[15, 296, 322, 305, 33, 300, 252],⟨areaIndex (1,8,9),true,(134631/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 4, 322],⟨areaIndex (0,1,3),true,(390559/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 329, 4],⟨areaIndex (0,1,9),true,(394827/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(394827/1000000)⟩, ⟨areaIndex (0,1,3),true,(390559/1000000)⟩, ⟨areaIndex (1,8,9),true,(134631/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(18767/200000)⟩, ⟨areaIndex (5,7,9),true,(125739/1000000)⟩, ⟨areaIndex (1,7,9),true,(8611/50000)⟩,
   ⟨areaIndex (0,3,7),true,(10497/62500)⟩, ⟨areaIndex (4,7,8),true,(94833/1000000)⟩, ⟨areaIndex (4,5,8),true,(181041/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(107771/1000000)⟩, ⟨areaIndex (0,2,5),true,(3301/31250)⟩, ⟨areaIndex (3,5,8),true,(93557/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 13,[13, 330, 35],⟨areaIndex (0,2,9),true,(161387/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 324, 315],⟨areaIndex (1,2,3),true,(67729/200000)⟩⟩,
   .regular ⟨.polynomial 16,[325, 4, 305],⟨areaIndex (1,3,9),true,(320631/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 306, 302],⟨areaIndex (3,5,9),true,(186557/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 304, 303],⟨areaIndex (4,5,9),true,(367041/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 305, 303],⟨areaIndex (4,7,9),true,(280833/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(67729/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[39, 326, 29, 30, 6, 334, 315],⟨areaIndex (2,7,9),true,(15673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[301, 13, 338, 31, 33, 24, 307],⟨areaIndex (5,7,8),true,(26021/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[300, 1, 339, 22, 18, 29, 5],⟨areaIndex (3,5,7),true,(119521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[297, 324, 333, 22, 11, 31],⟨areaIndex (0,3,8),true,(149621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[298, 325, 334, 23, 4, 266],⟨areaIndex (2,5,8),false,(306069/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(306069/500000)⟩, ⟨areaIndex (0,3,8),true,(149621/1000000)⟩, ⟨areaIndex (3,5,7),true,(119521/500000)⟩,
   ⟨areaIndex (5,7,8),true,(26021/200000)⟩, ⟨areaIndex (2,7,9),true,(15673/125000)⟩, ⟨areaIndex (1,2,5),true,(67729/200000)⟩,
   ⟨areaIndex (4,7,9),true,(280833/1000000)⟩, ⟨areaIndex (4,5,9),true,(367041/1000000)⟩, ⟨areaIndex (3,5,9),true,(186557/500000)⟩,
   ⟨areaIndex (1,3,9),true,(320631/1000000)⟩, ⟨areaIndex (1,2,3),true,(67729/200000)⟩, ⟨areaIndex (0,2,9),true,(161387/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[296, 36, 334, 336, 355, 21, 346],⟨areaIndex (0,5,7),true,(94583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[268, 3, 325, 328, 6, 338],⟨areaIndex (1,5,7),true,(77239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[269, 4, 326, 329, 269],⟨areaIndex (2,3,7),false,(287479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[270, 26, 30, 329, 13, 8],⟨areaIndex (1,2,8),true,(152719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 321, 325, 330, 26, 25, 3],⟨areaIndex (0,5,8),true,(98503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 8, 326, 329, 334, 324, 323],⟨areaIndex (3,4,7),true,(33133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[296, 22, 10, 330, 363, 361, 18],⟨areaIndex (0,1,7),true,(129649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[296, 318, 322, 30, 25, 6, 349],⟨areaIndex (0,7,8),true,(101909/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 325],⟨areaIndex (0,2,3),true,(701759/1000000)⟩⟩, .regular ⟨.polynomial 23,[326, 12],⟨areaIndex (2,3,5),true,(145991/200000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 25, 325],⟨areaIndex (0,3,9),true,(42057/125000)⟩⟩, .regular ⟨.polynomial 25,[7, 346, 337],⟨areaIndex (1,2,3),true,(338719/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(338719/1000000)⟩, ⟨areaIndex (0,3,9),true,(42057/125000)⟩, ⟨areaIndex (2,3,5),true,(145991/200000)⟩,
   ⟨areaIndex (0,2,3),true,(701759/1000000)⟩, ⟨areaIndex (0,7,8),true,(101909/1000000)⟩, ⟨areaIndex (0,1,7),true,(129649/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(33133/250000)⟩, ⟨areaIndex (0,5,8),true,(98503/1000000)⟩, ⟨areaIndex (1,2,8),true,(152719/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(287479/500000)⟩, ⟨areaIndex (1,5,7),true,(77239/500000)⟩, ⟨areaIndex (0,5,7),true,(94583/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[348, 346, 6],⟨areaIndex (1,3,4),true,(79633/250000)⟩⟩, .regular ⟨.polynomial 27,[11, 344, 16],⟨areaIndex (1,5,8),true,(377583/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[338, 335, 17],⟨areaIndex (2,5,8),true,(63221/200000)⟩⟩, .regular ⟨.polynomial 29,[339, 19, 31],⟨areaIndex (2,5,9),true,(344123/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 340, 38, 343, 283],⟨areaIndex (0,2,7),true,(1632/15625)⟩⟩, .regular ⟨.polynomial 30,[5, 2, 22, 343, 284],⟨areaIndex (1,2,8),true,(38193/250000)⟩⟩,
   .regular ⟨.polynomial 5,[355, 344, 353, 8, 317],⟨areaIndex (3,5,8),true,(46781/250000)⟩⟩, .regular ⟨.polynomial 31,[374, 9, 40, 24, 314],⟨areaIndex (0,2,5),true,(21137/200000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 339, 366, 10, 286],⟨areaIndex (0,3,5),true,(107787/1000000)⟩⟩, .regular ⟨.polynomial 8,[332, 8, 333, 358, 28, 356, 315],⟨areaIndex (4,5,8),true,(90523/500000)⟩⟩,
   .regular ⟨.polynomial 33,[332, 9, 334, 358, 28, 357, 316],⟨areaIndex (4,7,8),true,(47419/500000)⟩⟩, .regular ⟨.polynomial 9,[339, 3, 365, 13, 12, 347, 313],⟨areaIndex (0,3,7),true,(83993/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(83993/500000)⟩, ⟨areaIndex (4,7,8),true,(47419/500000)⟩, ⟨areaIndex (4,5,8),true,(90523/500000)⟩,
   ⟨areaIndex (0,3,5),true,(107787/1000000)⟩, ⟨areaIndex (0,2,5),true,(21137/200000)⟩, ⟨areaIndex (3,5,8),true,(46781/250000)⟩,
   ⟨areaIndex (1,2,8),true,(38193/250000)⟩, ⟨areaIndex (0,2,7),true,(1632/15625)⟩, ⟨areaIndex (2,5,9),true,(344123/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63221/200000)⟩, ⟨areaIndex (1,5,8),true,(377583/1000000)⟩, ⟨areaIndex (1,3,4),true,(79633/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[360, 8, 340, 29, 33, 348, 291],⟨areaIndex (1,7,9),true,(17233/100000)⟩⟩, .regular ⟨.polynomial 12,[362, 367, 4, 0, 380, 341, 333],⟨areaIndex (5,7,9),true,(125757/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 337, 5, 346, 6, 341, 293],⟨areaIndex (0,8,9),true,(93843/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 338, 364, 347, 32, 342, 294],⟨areaIndex (1,8,9),true,(67341/500000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 4, 364],⟨areaIndex (0,1,3),true,(78127/200000)⟩⟩, .regular ⟨.polynomial 42,[22, 371, 4],⟨areaIndex (0,1,9),true,(394979/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 372, 34],⟨areaIndex (0,2,9),true,(20177/62500)⟩⟩, .regular ⟨.polynomial 15,[13, 366, 357],⟨areaIndex (1,2,3),true,(84693/250000)⟩⟩,
   .regular ⟨.polynomial 16,[367, 4, 347],⟨areaIndex (1,3,9),true,(160341/500000)⟩⟩, .regular ⟨.polynomial 17,[14, 348, 344],⟨areaIndex (3,5,9),true,(93281/250000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 346, 345],⟨areaIndex (4,5,9),true,(183523/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 347, 345],⟨areaIndex (4,7,9),true,(140419/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(140419/500000)⟩, ⟨areaIndex (4,5,9),true,(183523/500000)⟩, ⟨areaIndex (3,5,9),true,(93281/250000)⟩,
   ⟨areaIndex (1,3,9),true,(160341/500000)⟩, ⟨areaIndex (1,2,3),true,(84693/250000)⟩, ⟨areaIndex (0,2,9),true,(20177/62500)⟩,
   ⟨areaIndex (0,1,9),true,(394979/1000000)⟩, ⟨areaIndex (0,1,3),true,(78127/200000)⟩, ⟨areaIndex (1,8,9),true,(67341/500000)⟩,
   ⟨areaIndex (0,8,9),true,(93843/1000000)⟩, ⟨areaIndex (5,7,9),true,(125757/1000000)⟩, ⟨areaIndex (1,7,9),true,(17233/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(84693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[81, 368, 29, 30, 6, 376, 357],⟨areaIndex (2,7,9),true,(7837/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[343, 13, 380, 31, 33, 24, 349],⟨areaIndex (5,7,8),true,(16267/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[342, 1, 381, 22, 18, 29, 5],⟨areaIndex (3,5,7),true,(239081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[339, 366, 375, 22, 11, 31],⟨areaIndex (0,3,8),true,(2338/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[340, 367, 376, 23, 4, 308],⟨areaIndex (2,5,8),false,(15303/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[338, 36, 376, 378, 397, 21, 388],⟨areaIndex (0,5,7),true,(18917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[310, 3, 367, 370, 6, 380],⟨areaIndex (1,5,7),true,(77263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[311, 4, 368, 371, 311],⟨areaIndex (2,3,7),false,(574919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[312, 5, 369, 372, 335, 11],⟨areaIndex (5,7,9),false,(413519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[313, 27, 31, 372, 14, 9],⟨areaIndex (1,2,8),true,(38201/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[2, 364, 368, 373, 27, 26, 4],⟨areaIndex (0,5,8),true,(24629/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24629/250000)⟩, ⟨areaIndex (1,2,8),true,(38201/250000)⟩, ⟨areaIndex (5,7,9),false,(413519/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(574919/1000000)⟩, ⟨areaIndex (1,5,7),true,(77263/500000)⟩, ⟨areaIndex (0,5,7),true,(18917/200000)⟩,
   ⟨areaIndex (2,5,8),false,(15303/25000)⟩, ⟨areaIndex (0,3,8),true,(2338/15625)⟩, ⟨areaIndex (3,5,7),true,(239081/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(16267/125000)⟩, ⟨areaIndex (2,7,9),true,(7837/62500)⟩, ⟨areaIndex (1,2,5),true,(84693/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 9, 369, 372, 377, 367, 366],⟨areaIndex (3,4,7),true,(132543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[339, 23, 11, 373, 406, 404, 19],⟨areaIndex (0,1,7),true,(129667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[339, 361, 365, 31, 26, 7, 392],⟨areaIndex (0,7,8),true,(101913/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 368],⟨areaIndex (0,2,3),true,(701763/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[369, 13],⟨areaIndex (2,3,5),true,(364993/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 26, 368],⟨areaIndex (0,3,9),true,(13459/40000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 389, 380],⟨areaIndex (1,2,3),true,(84701/250000)⟩⟩, .regular ⟨.polynomial 26,[391, 389, 6],⟨areaIndex (1,3,4),true,(318543/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 387, 17],⟨areaIndex (1,5,8),true,(188831/500000)⟩⟩, .regular ⟨.polynomial 28,[381, 378, 18],⟨areaIndex (2,5,8),true,(39517/125000)⟩⟩,
   .regular ⟨.polynomial 29,[382, 20, 32],⟨areaIndex (2,5,9),true,(344149/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 383, 39, 386, 326],⟨areaIndex (0,2,7),true,(20893/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20893/200000)⟩, ⟨areaIndex (2,5,9),true,(344149/1000000)⟩, ⟨areaIndex (2,5,8),true,(39517/125000)⟩,
   ⟨areaIndex (1,5,8),true,(188831/500000)⟩, ⟨areaIndex (1,3,4),true,(318543/1000000)⟩, ⟨areaIndex (1,2,3),true,(84701/250000)⟩,
   ⟨areaIndex (0,3,9),true,(13459/40000)⟩, ⟨areaIndex (2,3,5),true,(364993/500000)⟩, ⟨areaIndex (0,2,3),true,(701763/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101913/1000000)⟩, ⟨areaIndex (0,1,7),true,(129667/1000000)⟩, ⟨areaIndex (3,4,7),true,(132543/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[5, 2, 23, 386, 327],⟨areaIndex (1,2,8),true,(76413/500000)⟩⟩, .regular ⟨.polynomial 5,[398, 387, 396, 8, 360],⟨areaIndex (3,5,8),true,(187129/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[417, 9, 41, 25, 357],⟨areaIndex (0,2,5),true,(105707/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 382, 409, 10, 329],⟨areaIndex (0,3,5),true,(107793/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[375, 8, 376, 401, 29, 399, 358],⟨areaIndex (4,5,8),true,(22631/125000)⟩⟩, .regular ⟨.polynomial 33,[375, 9, 377, 401, 29, 400, 359],⟨areaIndex (4,7,8),true,(2371/25000)⟩⟩,
   .regular ⟨.polynomial 9,[382, 3, 408, 13, 12, 390, 356],⟨areaIndex (0,3,7),true,(21/125)⟩⟩, .regular ⟨.polynomial 34,[403, 8, 383, 30, 34, 391, 334],⟨areaIndex (1,7,9),true,(172377/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[405, 410, 4, 0, 423, 384, 376],⟨areaIndex (5,7,9),true,(31441/250000)⟩⟩, .regular ⟨.polynomial 40,[17, 380, 5, 389, 6, 384, 336],⟨areaIndex (0,8,9),true,(93847/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 381, 407, 390, 33, 385, 337],⟨areaIndex (1,8,9),true,(134703/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 4, 407],⟨areaIndex (0,1,3),true,(390667/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(390667/1000000)⟩, ⟨areaIndex (1,8,9),true,(134703/1000000)⟩, ⟨areaIndex (0,8,9),true,(93847/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(31441/250000)⟩, ⟨areaIndex (1,7,9),true,(172377/1000000)⟩, ⟨areaIndex (0,3,7),true,(21/125)⟩,
   ⟨areaIndex (4,7,8),true,(2371/25000)⟩, ⟨areaIndex (4,5,8),true,(22631/125000)⟩, ⟨areaIndex (0,3,5),true,(107793/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(105707/1000000)⟩, ⟨areaIndex (3,5,8),true,(187129/1000000)⟩, ⟨areaIndex (1,2,8),true,(76413/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 42,[22, 414, 4],⟨areaIndex (0,1,9),true,(98761/250000)⟩⟩, .regular ⟨.polynomial 13,[13, 415, 35],⟨areaIndex (0,2,9),true,(322857/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 409, 400],⟨areaIndex (1,2,3),true,(169413/500000)⟩⟩, .regular ⟨.polynomial 16,[410, 4, 390],⟨areaIndex (1,3,9),true,(320703/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 391, 387],⟨areaIndex (3,5,9),true,(373129/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 389, 388],⟨areaIndex (4,5,9),true,(45881/125000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 390, 388],⟨areaIndex (4,7,9),true,(7021/25000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(169413/500000)⟩⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(135007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[125, 412, 30, 31, 7, 420, 401],⟨areaIndex (2,7,9),true,(31349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[387, 14, 424, 32, 34, 25, 393],⟨areaIndex (5,7,8),true,(130149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[386, 1, 425, 23, 19, 30, 6],⟨areaIndex (3,5,7),true,(239097/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(239097/1000000)⟩, ⟨areaIndex (5,7,8),true,(130149/1000000)⟩, ⟨areaIndex (2,7,9),true,(31349/250000)⟩,
   ⟨areaIndex (3,4,5),false,(135007/500000)⟩, ⟨areaIndex (1,2,5),true,(169413/500000)⟩, ⟨areaIndex (4,7,9),true,(7021/25000)⟩,
   ⟨areaIndex (4,5,9),true,(45881/125000)⟩, ⟨areaIndex (3,5,9),true,(373129/1000000)⟩, ⟨areaIndex (1,3,9),true,(320703/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(169413/500000)⟩, ⟨areaIndex (0,2,9),true,(322857/1000000)⟩, ⟨areaIndex (0,1,9),true,(98761/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[383, 410, 419, 23, 12, 32],⟨areaIndex (0,3,8),true,(149637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[384, 411, 420, 24, 5, 352],⟨areaIndex (2,5,8),false,(612113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,9, true⟩,[385, 412, 421, 25, 383, 377],⟨areaIndex (2,8,9),false,(68739/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[383, 38, 421, 423, 442, 23, 433],⟨areaIndex (0,5,7),true,(47293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[355, 4, 412, 415, 36, 25],⟨areaIndex (0,2,7),true,(13059/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[356, 5, 413, 416, 9, 426],⟨areaIndex (1,5,7),true,(154547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[357, 6, 414, 417, 357],⟨areaIndex (2,3,7),false,(574903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[358, 7, 415, 418, 357, 10],⟨areaIndex (4,5,7),false,(452973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[359, 30, 34, 418, 17, 12],⟨areaIndex (1,2,8),true,(3821/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[2, 410, 414, 419, 30, 29, 5],⟨areaIndex (0,5,8),true,(98521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 11, 415, 418, 423, 413, 412],⟨areaIndex (3,4,7),true,(132547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[385, 26, 13, 419, 452, 450, 22],⟨areaIndex (0,1,7),true,(5187/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5187/40000)⟩, ⟨areaIndex (3,4,7),true,(132547/1000000)⟩, ⟨areaIndex (0,5,8),true,(98521/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(3821/25000)⟩, ⟨areaIndex (4,5,7),false,(452973/1000000)⟩, ⟨areaIndex (2,3,7),false,(574903/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(154547/1000000)⟩, ⟨areaIndex (0,2,7),true,(13059/125000)⟩, ⟨areaIndex (0,5,7),true,(47293/500000)⟩,
   ⟨areaIndex (2,8,9),false,(68739/200000)⟩, ⟨areaIndex (2,5,8),false,(612113/1000000)⟩, ⟨areaIndex (0,3,8),true,(149637/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[385, 407, 411, 34, 29, 8, 438],⟨areaIndex (0,7,8),true,(20383/200000)⟩⟩, .regular ⟨.polynomial 22,[0, 414],⟨areaIndex (0,2,3),true,(140353/200000)⟩⟩,
   .regular ⟨.polynomial 23,[415, 15],⟨areaIndex (2,3,5),true,(729999/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 32, 435],⟨areaIndex (0,1,3),true,(15627/40000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 3, 421],⟨areaIndex (0,2,8),true,(299387/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 443, 19],⟨areaIndex (0,2,9),true,(80717/250000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 32, 417],⟨areaIndex (0,3,9),true,(84121/250000)⟩⟩, .regular ⟨.polynomial 25,[10, 438, 429],⟨areaIndex (1,2,3),true,(8471/25000)⟩⟩,
   .regular ⟨.polynomial 26,[440, 438, 9],⟨areaIndex (1,3,4),true,(318547/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 436, 22],⟨areaIndex (1,5,8),true,(11803/31250)⟩⟩,
   .regular ⟨.polynomial 28,[430, 427, 23],⟨areaIndex (2,5,8),true,(316149/1000000)⟩⟩, .regular ⟨.polynomial 29,[431, 25, 38],⟨areaIndex (2,5,9),true,(2151/6250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(2151/6250)⟩, ⟨areaIndex (2,5,8),true,(316149/1000000)⟩, ⟨areaIndex (1,5,8),true,(11803/31250)⟩,
   ⟨areaIndex (1,3,4),true,(318547/1000000)⟩, ⟨areaIndex (1,2,3),true,(8471/25000)⟩, ⟨areaIndex (0,3,9),true,(84121/250000)⟩,
   ⟨areaIndex (0,2,9),true,(80717/250000)⟩, ⟨areaIndex (0,2,8),true,(299387/1000000)⟩, ⟨areaIndex (0,1,3),true,(15627/40000)⟩,
   ⟨areaIndex (2,3,5),true,(729999/1000000)⟩, ⟨areaIndex (0,2,3),true,(140353/200000)⟩, ⟨areaIndex (0,7,8),true,(20383/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[4, 1, 28, 434, 375],⟨areaIndex (1,2,8),true,(152849/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 435, 11, 444, 408],⟨areaIndex (0,3,8),true,(149639/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[447, 436, 445, 11, 409],⟨areaIndex (3,5,8),true,(18713/100000)⟩⟩, .regular ⟨.polynomial 31,[466, 12, 47, 31, 406],⟨areaIndex (0,2,5),true,(105717/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 431, 458, 13, 378],⟨areaIndex (0,3,5),true,(26949/250000)⟩⟩, .regular ⟨.polynomial 46,[459, 44, 25, 35, 21],⟨areaIndex (0,5,9),true,(1601/15625)⟩⟩,
   .regular ⟨.polynomial 33,[424, 9, 426, 450, 35, 449, 408],⟨areaIndex (4,7,8),true,(94841/1000000)⟩⟩, .regular ⟨.polynomial 9,[431, 3, 457, 16, 12, 439, 405],⟨areaIndex (0,3,7),true,(84003/500000)⟩⟩,
   .regular ⟨.polynomial 34,[452, 8, 432, 36, 40, 440, 383],⟨areaIndex (1,7,9),true,(172397/1000000)⟩⟩, .regular ⟨.polynomial 12,[454, 459, 4, 0, 472, 433, 425],⟨areaIndex (5,7,9),true,(15721/125000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 429, 5, 438, 6, 433, 385],⟨areaIndex (0,8,9),true,(11731/125000)⟩⟩, .regular ⟨.polynomial 41,[15, 430, 456, 439, 39, 434, 386],⟨areaIndex (1,8,9),true,(134713/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(134713/1000000)⟩, ⟨areaIndex (0,8,9),true,(11731/125000)⟩, ⟨areaIndex (5,7,9),true,(15721/125000)⟩,
   ⟨areaIndex (1,7,9),true,(172397/1000000)⟩, ⟨areaIndex (0,3,7),true,(84003/500000)⟩, ⟨areaIndex (4,7,8),true,(94841/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(1601/15625)⟩, ⟨areaIndex (0,3,5),true,(26949/250000)⟩, ⟨areaIndex (0,2,5),true,(105717/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(18713/100000)⟩, ⟨areaIndex (0,3,8),true,(149639/1000000)⟩, ⟨areaIndex (1,2,8),true,(152849/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 42,[24, 462, 3],⟨areaIndex (0,1,9),true,(6173/15625)⟩⟩, .regular ⟨.polynomial 14,[11, 2, 436],⟨areaIndex (0,3,9),true,(336487/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 457, 448],⟨areaIndex (1,2,3),true,(338849/1000000)⟩⟩, .regular ⟨.polynomial 16,[458, 3, 438],⟨areaIndex (1,3,9),true,(320713/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[458, 455, 9],⟨areaIndex (1,4,8),true,(280841/1000000)⟩⟩, .regular ⟨.polynomial 48,[392, 451, 18],⟨areaIndex (3,5,8),false,(497851/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[450, 44, 8],⟨areaIndex (2,5,9),true,(86041/250000)⟩⟩, .regular ⟨.polynomial 17,[16, 442, 438],⟨areaIndex (3,5,9),true,(37313/100000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 440, 438],⟨areaIndex (4,7,9),true,(280841/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(338849/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (3,4,5),false,(270001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[175, 462, 34, 35, 29, 470, 451],⟨areaIndex (2,7,9),true,(125397/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125397/1000000)⟩, ⟨areaIndex (3,4,5),false,(270001/1000000)⟩, ⟨areaIndex (1,2,5),true,(338849/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(280841/1000000)⟩, ⟨areaIndex (3,5,9),true,(37313/100000)⟩, ⟨areaIndex (2,5,9),true,(86041/250000)⟩,
   ⟨areaIndex (3,5,8),false,(497851/1000000)⟩, ⟨areaIndex (1,4,8),true,(280841/1000000)⟩, ⟨areaIndex (1,3,9),true,(320713/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(338849/1000000)⟩, ⟨areaIndex (0,3,9),true,(336487/1000000)⟩, ⟨areaIndex (0,1,9),true,(6173/15625)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[437, 15, 474, 36, 38, 26, 443],⟨areaIndex (5,7,8),true,(26031/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,2, true⟩,[436, 1, 475, 44, 442, 430],⟨areaIndex (1,2,7),false,(465683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[437, 2, 476, 45, 21, 35, 6],⟨areaIndex (3,5,7),true,(3736/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[434, 461, 470, 26, 5, 402],⟨areaIndex (2,5,8),false,(61211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[429, 7, 19, 470, 429],⟨areaIndex (1,7,9),false,(123381/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[430, 449, 17, 12, 16, 438],⟨areaIndex (0,8,9),false,(220217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[405, 3, 462, 465, 40, 26],⟨areaIndex (0,2,7),true,(4179/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[406, 4, 463, 466, 406],⟨areaIndex (2,3,7),false,(35931/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,8, true⟩,[407, 5, 464, 467, 466, 4],⟨areaIndex (2,7,8),false,(378447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[430, 452, 456, 30, 25, 53, 483],⟨areaIndex (0,7,8),true,(25479/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25479/250000)⟩, ⟨areaIndex (2,7,8),false,(378447/1000000)⟩, ⟨areaIndex (2,3,7),false,(35931/62500)⟩,
   ⟨areaIndex (0,2,7),true,(4179/40000)⟩, ⟨areaIndex (0,8,9),false,(220217/500000)⟩, ⟨areaIndex (1,7,9),false,(123381/250000)⟩,
   ⟨areaIndex (2,5,8),false,(61211/100000)⟩, ⟨areaIndex (3,5,7),true,(3736/15625)⟩, ⟨areaIndex (1,2,7),false,(465683/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(26031/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(4179/40000)⟩,
   ⟨areaIndex (0,2,8),true,(299387/1000000)⟩, ⟨areaIndex (0,2,9),true,(80717/250000)⟩, ⟨areaIndex (0,3,5),true,(26949/250000)⟩,
   ⟨areaIndex (0,3,7),true,(84003/500000)⟩, ⟨areaIndex (0,3,9),true,(336487/1000000)⟩, ⟨areaIndex (0,3,9),false,(156553/200000)⟩,
   ⟨areaIndex (0,5,7),true,(47293/500000)⟩, ⟨areaIndex (0,5,9),true,(1601/15625)⟩, ⟨areaIndex (0,5,9),false,(43823/62500)⟩,
   ⟨areaIndex (0,7,8),true,(25479/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(11731/125000)⟩,
   ⟨areaIndex (0,8,9),false,(220217/500000)⟩, ⟨areaIndex (1,2,3),true,(338849/1000000)⟩, ⟨areaIndex (1,2,5),true,(338849/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(748563/1000000)⟩, ⟨areaIndex (1,2,7),false,(465683/1000000)⟩, ⟨areaIndex (1,3,5),true,(12723/20000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(320713/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(172397/1000000)⟩, ⟨areaIndex (1,7,9),false,(123381/250000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(729999/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),false,(35931/62500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(86041/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),false,(378447/1000000)⟩, ⟨areaIndex (2,7,9),true,(125397/1000000)⟩, ⟨areaIndex (2,8,9),false,(68739/200000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(270001/1000000)⟩, ⟨areaIndex (3,5,7),true,(3736/15625)⟩,
   ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (3,5,8),false,(497851/1000000)⟩, ⟨areaIndex (3,5,9),true,(37313/100000)⟩,
   ⟨areaIndex (3,5,9),false,(159777589/200000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(26031/200000)⟩,
   ⟨areaIndex (5,7,9),true,(15721/125000)⟩, ⟨areaIndex (5,7,9),false,(413519/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage2
