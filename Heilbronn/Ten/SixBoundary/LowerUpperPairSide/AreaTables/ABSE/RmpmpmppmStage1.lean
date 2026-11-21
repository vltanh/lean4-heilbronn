module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((550661/1000000),(7689/10000)), ((20697/100000),(201211/500000)), ((159887/250000),(870041/1000000)), ((683459/1000000),(907/1000)), ((461007/1000000),(743739/1000000)), ((781761/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((268023/1000000),(102637/200000)), ((74651/200000),(149247/250000)), ((72523/100000),(171601/200000)), ((341311/1000000),(627327/1000000)), ((420193/500000),(1)), ((5981/31250),(18979/40000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(657319449691/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(365226051/500000000)⟩, ⟨areaIndex (3,4,5),false,(145675015589/500000000000)⟩,
   ⟨areaIndex (2,8,9),false,(10486121123/50000000000)⟩, ⟨areaIndex (2,5,9),false,(6639015373/10000000000)⟩, ⟨areaIndex (2,4,9),false,(17806609639/40000000000)⟩,
   ⟨areaIndex (2,4,5),false,(385651511089/500000000000)⟩, ⟨areaIndex (2,3,9),false,(8060697963/31250000000)⟩, ⟨areaIndex (2,3,5),false,(235130509/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(3564928363/4000000000)⟩, ⟨areaIndex (1,4,9),false,(23262792203/31250000000)⟩, ⟨areaIndex (1,4,5),false,(743739/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(7093732653/12500000000)⟩, ⟨areaIndex (1,3,5),false,(98075179/100000000)⟩, ⟨areaIndex (1,2,9),false,(12584424509/40000000000)⟩,
   ⟨areaIndex (1,2,3),false,(601405397/1000000000)⟩, ⟨areaIndex (0,4,7),false,(82570734031/200000000000)⟩, ⟨areaIndex (0,3,9),false,(89451/125000)⟩,
   ⟨areaIndex (0,2,9),false,(5806010801/10000000000)⟩, ⟨areaIndex (0,2,4),false,(400245707189/500000000000)⟩, ⟨areaIndex (0,2,3),false,(8890526621/10000000000)⟩,
   ⟨areaIndex (0,1,9),false,(2831851431/4000000000)⟩, ⟨areaIndex (0,1,5),false,(90411949529/500000000000)⟩, ⟨areaIndex (0,1,4),false,(6648606413/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(5098352919/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(171804861711/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(31179445033/250000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(461007/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(348117114809/500000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(104850881507/250000000000)⟩,
   ⟨areaIndex (1,5,8),true,(38970976013/100000000000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(108690630341/1000000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(185550528139/250000000000)⟩, ⟨areaIndex (1,3,4),true,(288003481/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(92687929443/500000000000)⟩, ⟨areaIndex (1,2,4),true,(118563/500000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(232866797011/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1283896441/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(5022678251/10000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(28907310103/50000000000)⟩, ⟨areaIndex (0,1,2),true,(65288020143/500000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (657319449691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (365226051/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (145675015589/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (10486121123/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (6639015373/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (17806609639/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (385651511089/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (8060697963/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (235130509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (3564928363/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (23262792203/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (743739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (7093732653/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (98075179/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (12584424509/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (601405397/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (82570734031/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (89451/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (5806010801/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (400245707189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8890526621/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (2831851431/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (90411949529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (6648606413/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[0, 1]), ((1),[0, 2])] (5098352919/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (171804861711/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (31179445033/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (461007/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (348117114809/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (104850881507/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (38970976013/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (108690630341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (185550528139/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (288003481/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (92687929443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (118563/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (232866797011/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1283896441/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5022678251/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (28907310103/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (65288020143/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 1 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 2 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 2 1 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 0 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 4 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 4 7 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 2 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 2 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 8 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 0 3 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 0 4 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 5 1 4 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 7 0 1 2 3

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 1 2 3 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 8 9 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,3,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,3,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (4,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (4,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(4,7,9),(2,4,9)]), ((-1023/1000),[(4,7,9)]), ((1023/1000),[(2,4,7)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,1,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,3) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,8) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,5,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (3,7,9) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (4,7,9) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,2,4,5,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 8 0 2 3 4

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 3 0 5 8 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 5 1 4 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 7 1 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 4 8 1 2 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 7 9 0 1 3 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,1,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,4,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,5,7,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,4,5,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,4,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,5,8) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (2,4,9) 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 5 0 1 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 5 1 3 4 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,3,8,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,1,9) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,2,8) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (0,2,9) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,4,5) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 0 7 2 4 5 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 9 1 2 5 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 1 3 0 2 7 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 1 3 0 2 7 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 7 9 0 1 4 5

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 8 9 1 2 4 5

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (0,1,3,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (0,3,9) 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 2 5 0 1 7 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,1,4,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,2,4,7)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (2,3,5,9)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 0 9 1 2 4 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 1 4 0 5 7 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 8 9 0 2 3 5

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (0,2,3,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (1,4,5,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def terms103 : SignedPoly := [((1),[(0,1,2),(1,2,7)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,7)])]

def clause103 : Clause := [(terms103.index facts).getD []]

theorem clause103_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause103).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms103 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 7) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms103,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation104 : Relation := .fan (0,2,4) 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 8 9 0 2 4 5

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (0,2,3) 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (1,2,5,7)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (1,3,5,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (2,3,5,7)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .fan (2,3,5) 7

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 3 8 2 5 7 9

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 4 5 0 1 7 9

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (0,1,2,5)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (1,5,7,9)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (4,5,7,9)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .fan (2,3,4) 8

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .fan (2,3,5) 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .fan (2,3,7) 8

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨7,0,1,2,5⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨7,0,1,2,9⟩

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .six 0 1 2 5 7 9

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .six 0 9 1 4 5 7

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .six 1 3 0 2 5 7

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .six 1 3 2 5 8 9

def clause141 : Clause := [(relation141.index facts true).getD []]

def relation142 : Relation := .six 1 5 0 4 7 9

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .six 1 7 2 3 4 5

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .six 1 7 2 4 5 8

def clause144 : Clause := [(relation144.index facts false).getD []]

def relation145 : Relation := .six 1 7 2 4 5 9

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .six 2 5 0 1 3 7

def clause146 : Clause := [(relation146.index facts true).getD []]

def relation147 : Relation := .six 2 5 0 1 4 7

def clause147 : Clause := [(relation147.index facts true).getD []]

def relation148 : Relation := .six 2 5 0 3 7 8

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .six 2 5 1 3 4 8

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .six 2 5 1 3 7 8

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .six 2 5 1 3 7 9

def clause151 : Clause := [(relation151.index facts true).getD []]

def relation152 : Relation := .six 2 5 3 4 7 8

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .six 2 8 3 4 5 7

def clause153 : Clause := [(relation153.index facts false).getD []]

def relation154 : Relation := .six 3 4 2 5 8 9

def clause154 : Clause := [(relation154.index facts false).getD []]

def relation155 : Relation := .six 3 5 2 4 7 8

def clause155 : Clause := [(relation155.index facts false).getD []]

def relation156 : Relation := .six 3 7 4 5 8 9

def clause156 : Clause := [(relation156.index facts true).getD []]

def relation157 : Relation := .six 3 8 1 2 5 7

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .six 3 8 1 4 7 9

def clause158 : Clause := [(relation158.index facts false).getD []]

def relation159 : Relation := .six 4 7 1 2 3 8

def clause159 : Clause := [(relation159.index facts true).getD []]

def relation160 : Relation := .six 4 8 2 3 5 7

def clause160 : Clause := [(relation160.index facts false).getD []]

def relation161 : Relation := .six 4 9 0 1 7 8

def clause161 : Clause := [(relation161.index facts true).getD []]

def relation162 : Relation := .six 4 9 0 3 7 8

def clause162 : Clause := [(relation162.index facts false).getD []]

def relation163 : Relation := .six 4 9 1 3 7 8

def clause163 : Clause := [(relation163.index facts true).getD []]

def relation164 : Relation := .six 4 9 1 5 7 8

def clause164 : Clause := [(relation164.index facts false).getD []]

def relation165 : Relation := .six 5 8 0 1 7 9

def clause165 : Clause := [(relation165.index facts true).getD []]

def relation166 : Relation := .six 5 9 0 2 3 8

def clause166 : Clause := [(relation166.index facts false).getD []]

def relation167 : Relation := .six 5 9 1 2 3 7

def clause167 : Clause := [(relation167.index facts true).getD []]

def relation168 : Relation := .six 5 9 1 2 7 8

def clause168 : Clause := [(relation168.index facts false).getD []]

def relation169 : Relation := .six 7 8 2 3 4 5

def clause169 : Clause := [(relation169.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163, clause164, clause165, clause166, clause167, clause168, clause169]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   clause103_holds S hs,
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation162 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation163 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation164 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation165 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation166 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation167 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation168 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation169 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[68, 63, 28],⟨areaIndex (0,4,9),true,(209433/500000)⟩⟩, .regular ⟨.polynomial 1,[54, 50, 29],⟨areaIndex (1,4,9),true,(29469/100000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 33, 29],⟨areaIndex (3,5,8),false,(544453/1000000)⟩⟩, .regular ⟨.polynomial 3,[33, 31, 30],⟨areaIndex (4,5,9),true,(89451/250000)⟩⟩,
   .regular ⟨.polynomial 4,[84, 75, 82, 81, 28],⟨areaIndex (0,2,5),true,(93011/1000000)⟩⟩, .regular ⟨.polynomial 5,[84, 74, 83, 77, 28],⟨areaIndex (0,3,5),true,(98829/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 70, 81, 76, 24],⟨areaIndex (0,3,7),true,(155853/1000000)⟩⟩, .regular ⟨.polynomial 7,[76, 71, 6, 74, 23],⟨areaIndex (0,5,9),true,(115303/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 60, 65, 62, 19],⟨areaIndex (1,3,7),true,(6441/50000)⟩⟩, .regular ⟨.polynomial 9,[86, 49, 4, 55, 17],⟨areaIndex (0,2,7),true,(48107/500000)⟩⟩,
   .regular ⟨.polynomial 10,[89, 55, 87, 66, 25],⟨areaIndex (0,3,8),true,(196721/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 2, 4, 68, 35],⟨areaIndex (3,5,7),true,(77871/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(77871/500000)⟩, ⟨areaIndex (0,3,8),true,(196721/1000000)⟩, ⟨areaIndex (0,2,7),true,(48107/500000)⟩,
   ⟨areaIndex (1,3,7),true,(6441/50000)⟩, ⟨areaIndex (0,5,9),true,(115303/1000000)⟩, ⟨areaIndex (0,3,7),true,(155853/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(98829/1000000)⟩, ⟨areaIndex (0,2,5),true,(93011/1000000)⟩, ⟨areaIndex (4,5,9),true,(89451/250000)⟩,
   ⟨areaIndex (3,5,8),false,(544453/1000000)⟩, ⟨areaIndex (1,4,9),true,(29469/100000)⟩, ⟨areaIndex (0,4,9),true,(209433/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 57, 68, 59, 27],⟨areaIndex (3,5,8),true,(55609/250000)⟩⟩, .regular ⟨.polynomial 13,[91, 49, 82, 70, 24],⟨areaIndex (0,3,5),true,(26109/250000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 53, 65, 59, 11],⟨areaIndex (1,2,8),true,(7139/62500)⟩⟩, .regular ⟨.polynomial 15,[3, 95, 55, 94, 61, 93, 23],⟨areaIndex (0,1,7),true,(106377/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 6, 51, 96, 70, 93, 35],⟨areaIndex (1,3,7),true,(33897/250000)⟩⟩, .regular ⟨.polynomial 17,[75, 91, 51, 97, 73, 93, 37],⟨areaIndex (1,4,8),true,(156579/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 82, 58, 88, 64, 10, 36],⟨areaIndex (3,5,7),true,(211619/1000000)⟩⟩, .regular ⟨.polynomial 19,[86, 75, 84, 76, 85, 2, 43],⟨areaIndex (5,7,8),true,(1711/15625)⟩⟩,
   .regular ⟨.polynomial 20,[87, 75, 84, 77, 12, 3, 44],⟨areaIndex (5,7,9),true,(16769/125000)⟩⟩, .regular ⟨.polynomial 21,[48, 79, 49, 78, 17, 77, 33],⟨areaIndex (4,5,8),true,(113731/500000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 80, 50, 5, 51, 78, 34],⟨areaIndex (4,7,8),true,(57569/500000)⟩⟩, .regular ⟨.polynomial 23,[13, 5, 88, 84, 97, 77, 46],⟨areaIndex (2,7,8),true,(47427/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(47427/500000)⟩, ⟨areaIndex (4,7,8),true,(57569/500000)⟩, ⟨areaIndex (4,5,8),true,(113731/500000)⟩,
   ⟨areaIndex (5,7,9),true,(16769/125000)⟩, ⟨areaIndex (5,7,8),true,(1711/15625)⟩, ⟨areaIndex (3,5,7),true,(211619/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(156579/1000000)⟩, ⟨areaIndex (1,3,7),true,(33897/250000)⟩, ⟨areaIndex (0,1,7),true,(106377/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(7139/62500)⟩, ⟨areaIndex (0,3,5),true,(26109/250000)⟩, ⟨areaIndex (3,5,8),true,(55609/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 22, 88, 85, 97, 78, 47],⟨areaIndex (2,7,9),true,(2871/25000)⟩⟩, .regular ⟨.polynomial 25,[73, 76, 61, 10, 68, 81, 33],⟨areaIndex (1,4,8),true,(43121/250000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 21, 90, 73, 96, 66, 30],⟨areaIndex (0,3,7),true,(175699/1000000)⟩⟩, .regular ⟨.polynomial 27,[56, 22, 91, 70, 26, 67, 31],⟨areaIndex (0,4,7),true,(8117/50000)⟩⟩,
   .regular ⟨.polynomial 28,[82, 66, 57, 88, 26, 68, 34],⟨areaIndex (1,7,9),true,(136227/1000000)⟩⟩, .regular ⟨.polynomial 29,[109, 10, 91, 96, 108, 69, 49],⟨areaIndex (1,5,7),true,(120743/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 57, 75, 80, 86, 68, 31],⟨areaIndex (1,2,8),true,(124441/1000000)⟩⟩, .regular ⟨.polynomial 31,[93, 58, 88, 68, 91, 62, 39],⟨areaIndex (1,8,9),true,(119307/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 96, 7],⟨areaIndex (0,2,9),true,(152027/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 96, 64],⟨areaIndex (0,3,9),true,(382721/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 90, 79],⟨areaIndex (1,2,3),true,(310441/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 3, 63],⟨areaIndex (1,4,9),true,(384791/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(384791/1000000)⟩, ⟨areaIndex (1,2,3),true,(310441/1000000)⟩, ⟨areaIndex (0,3,9),true,(382721/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(152027/500000)⟩, ⟨areaIndex (1,8,9),true,(119307/1000000)⟩, ⟨areaIndex (1,2,8),true,(124441/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(120743/1000000)⟩, ⟨areaIndex (1,7,9),true,(136227/1000000)⟩, ⟨areaIndex (0,4,7),true,(8117/50000)⟩,
   ⟨areaIndex (0,3,7),true,(175699/1000000)⟩, ⟨areaIndex (1,4,8),true,(43121/250000)⟩, ⟨areaIndex (2,7,9),true,(2871/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[76, 12, 16],⟨areaIndex (2,5,8),true,(148679/500000)⟩⟩, .regular ⟨.polynomial 37,[77, 12, 16],⟨areaIndex (2,5,9),true,(42749/125000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 69, 65],⟨areaIndex (3,5,9),true,(102109/250000)⟩⟩, .regular ⟨.polynomial 39,[17, 67, 66],⟨areaIndex (4,5,9),true,(206731/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 68, 66],⟨areaIndex (4,7,9),true,(150569/500000)⟩⟩, .support 41 ⟨areaIndex (4,7,9), areaIndex (2,4,9), areaIndex (2,4,7), (1023/1000)⟩ [0, 46] ⟨areaIndex (2,4,7),true,(34019/200000)⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (1,2,5),true,(310441/1000000)⟩⟩, .regular ⟨.polynomial 43,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 44,[92],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[68, 99, 17, 29, 122, 10, 93],⟨areaIndex (2,3,7),true,(172363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[69, 100, 18, 30, 13, 105, 87],⟨areaIndex (2,7,9),true,(152281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[68, 18, 111, 31, 113, 98, 74],⟨areaIndex (5,7,8),true,(16497/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(16497/125000)⟩, ⟨areaIndex (2,7,9),true,(152281/1000000)⟩, ⟨areaIndex (2,3,7),true,(172363/500000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(310441/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(34019/200000)⟩, ⟨areaIndex (4,7,9),true,(150569/500000)⟩, ⟨areaIndex (4,5,9),true,(206731/500000)⟩,
   ⟨areaIndex (3,5,9),true,(102109/250000)⟩, ⟨areaIndex (2,5,9),true,(42749/125000)⟩, ⟨areaIndex (2,5,8),true,(148679/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[66, 1, 112, 38, 120, 96, 81],⟨areaIndex (3,4,7),true,(5283/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[67, 2, 113, 39, 35, 96, 10],⟨areaIndex (3,5,7),true,(124803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[68, 3, 114, 40, 67, 57],⟨areaIndex (3,7,9),false,(261857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[69, 4, 115, 41, 120, 94, 11],⟨areaIndex (4,5,7),true,(51263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[69, 83, 115, 41, 132, 17, 111],⟨areaIndex (1,2,8),true,(126141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[65, 84, 21, 109, 107, 4, 12],⟨areaIndex (4,7,8),true,(135323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[65, 2, 24, 108, 1, 96, 17],⟨areaIndex (2,7,8),true,(12769/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[66, 3, 25, 109, 114, 96, 17],⟨areaIndex (2,7,9),true,(154331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[67, 4, 26, 110, 112, 90, 43],⟨areaIndex (3,7,8),true,(21837/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 7, 97, 11, 137, 136, 135],⟨areaIndex (0,1,7),true,(30617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[14, 8, 98, 12, 23, 15],⟨areaIndex (1,2,7),true,(149821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[15, 9, 99, 13, 16, 116],⟨areaIndex (1,5,7),true,(32307/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(32307/200000)⟩, ⟨areaIndex (1,2,7),true,(149821/1000000)⟩, ⟨areaIndex (0,1,7),true,(30617/200000)⟩,
   ⟨areaIndex (3,7,8),true,(21837/200000)⟩, ⟨areaIndex (2,7,9),true,(154331/1000000)⟩, ⟨areaIndex (2,7,8),true,(12769/100000)⟩,
   ⟨areaIndex (4,7,8),true,(135323/1000000)⟩, ⟨areaIndex (1,2,8),true,(126141/1000000)⟩, ⟨areaIndex (4,5,7),true,(51263/250000)⟩,
   ⟨areaIndex (3,7,9),false,(261857/500000)⟩, ⟨areaIndex (3,5,7),true,(124803/500000)⟩, ⟨areaIndex (3,4,7),true,(5283/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[16, 10, 100, 14, 16],⟨areaIndex (3,5,7),false,(234637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[17, 11, 101, 15, 16, 63],⟨areaIndex (4,5,7),false,(201457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[67, 90, 99, 104, 3, 116, 33],⟨areaIndex (1,7,8),true,(113901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, false⟩,[68, 91, 100, 105, 18, 67],⟨areaIndex (2,5,8),false,(558447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[0, 16, 9, 104, 112, 100, 98],⟨areaIndex (3,4,7),true,(34239/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[66, 92, 96, 52, 38, 132, 129],⟨areaIndex (0,7,8),true,(103529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[67, 93, 97, 53, 31, 23, 125],⟨areaIndex (1,2,8),true,(9273/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[16, 93, 98, 10, 53, 134, 59],⟨areaIndex (0,5,8),true,(623/6250)⟩⟩,
   .regular ⟨.polynomial 45,[2, 11],⟨areaIndex (0,2,3),true,(179891/250000)⟩⟩, .regular ⟨.polynomial 46,[12, 21],⟨areaIndex (2,3,5),true,(748011/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 4, 7],⟨areaIndex (0,1,8),true,(74103/200000)⟩⟩, .regular ⟨.polynomial 48,[4, 127, 116],⟨areaIndex (1,2,3),true,(10449/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(10449/31250)⟩, ⟨areaIndex (0,1,8),true,(74103/200000)⟩, ⟨areaIndex (2,3,5),true,(748011/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(179891/250000)⟩, ⟨areaIndex (0,5,8),true,(623/6250)⟩, ⟨areaIndex (1,2,8),true,(9273/62500)⟩,
   ⟨areaIndex (0,7,8),true,(103529/1000000)⟩, ⟨areaIndex (3,4,7),true,(34239/250000)⟩, ⟨areaIndex (2,5,8),false,(558447/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(113901/1000000)⟩, ⟨areaIndex (4,5,7),false,(201457/500000)⟩, ⟨areaIndex (3,5,7),false,(234637/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[30, 112, 20],⟨areaIndex (2,4,5),true,(468147/1000000)⟩⟩, .regular ⟨.polynomial 50,[113, 18, 25],⟨areaIndex (2,5,8),true,(176333/500000)⟩⟩,
   .regular ⟨.polynomial 51,[114, 18, 53],⟨areaIndex (2,5,9),true,(381483/1000000)⟩⟩, .regular ⟨.polynomial 52,[18, 106, 101],⟨areaIndex (3,7,9),true,(59037/200000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 104, 102],⟨areaIndex (4,7,9),true,(321323/1000000)⟩⟩, .regular ⟨.polynomial 4,[157, 63, 155, 8, 101],⟨areaIndex (0,2,5),true,(48853/500000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 118, 0, 32, 34],⟨areaIndex (0,2,7),true,(27729/250000)⟩⟩, .regular ⟨.polynomial 54,[7, 5, 36, 124, 35],⟨areaIndex (1,2,8),true,(80921/500000)⟩⟩,
   .regular ⟨.polynomial 10,[159, 125, 11, 136, 95],⟨areaIndex (0,3,8),true,(8027/40000)⟩⟩, .regular ⟨.polynomial 12,[138, 126, 137, 11, 96],⟨areaIndex (3,5,8),true,(230443/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[160, 12, 68, 39, 95],⟨areaIndex (0,2,5),true,(103987/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 119, 152, 13, 38],⟨areaIndex (0,3,5),true,(109897/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(109897/1000000)⟩, ⟨areaIndex (0,2,5),true,(103987/1000000)⟩, ⟨areaIndex (3,5,8),true,(230443/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(8027/40000)⟩, ⟨areaIndex (1,2,8),true,(80921/500000)⟩, ⟨areaIndex (0,2,7),true,(27729/250000)⟩,
   ⟨areaIndex (0,2,5),true,(48853/500000)⟩, ⟨areaIndex (4,7,9),true,(321323/1000000)⟩, ⟨areaIndex (3,7,9),true,(59037/200000)⟩,
   ⟨areaIndex (2,5,9),true,(381483/1000000)⟩, ⟨areaIndex (2,5,8),true,(176333/500000)⟩, ⟨areaIndex (2,4,5),true,(468147/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[153, 63, 151, 44, 22],⟨areaIndex (0,5,9),true,(126399/1000000)⟩⟩, .regular ⟨.polynomial 58,[39, 64, 125, 9, 24],⟨areaIndex (2,7,9),true,(78523/500000)⟩⟩,
   .regular ⟨.polynomial 59,[127, 113, 11, 114, 86],⟨areaIndex (2,8,9),true,(93447/1000000)⟩⟩, .regular ⟨.polynomial 21,[114, 145, 115, 144, 47, 143, 99],⟨areaIndex (4,5,8),true,(236583/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[136, 17, 160, 8, 164, 144, 108],⟨areaIndex (1,4,8),true,(38437/200000)⟩⟩, .regular ⟨.polynomial 61,[21, 133, 116, 20, 4, 134, 45],⟨areaIndex (0,8,9),true,(48481/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 7, 154, 20, 56, 130, 94],⟨areaIndex (0,3,7),true,(51157/250000)⟩⟩, .regular ⟨.polynomial 27,[14, 8, 155, 18, 90, 131, 95],⟨areaIndex (0,4,7),true,(87291/500000)⟩⟩,
   .regular ⟨.polynomial 62,[146, 18, 38, 49, 3, 132, 47],⟨areaIndex (1,7,8),true,(25709/200000)⟩⟩, .regular ⟨.polynomial 28,[147, 18, 16, 50, 57, 133, 48],⟨areaIndex (1,7,9),true,(237191/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 42, 24, 148, 51, 29, 107],⟨areaIndex (2,4,7),true,(184189/1000000)⟩⟩, .regular ⟨.polynomial 64,[23, 7, 152, 137, 52, 129, 51],⟨areaIndex (1,4,8),true,(3903/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(3903/20000)⟩, ⟨areaIndex (2,4,7),true,(184189/1000000)⟩, ⟨areaIndex (1,7,9),true,(237191/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25709/200000)⟩, ⟨areaIndex (0,4,7),true,(87291/500000)⟩, ⟨areaIndex (0,3,7),true,(51157/250000)⟩,
   ⟨areaIndex (0,8,9),true,(48481/500000)⟩, ⟨areaIndex (1,4,8),true,(38437/200000)⟩, ⟨areaIndex (4,5,8),true,(236583/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(93447/1000000)⟩, ⟨areaIndex (2,7,9),true,(78523/500000)⟩, ⟨areaIndex (0,5,9),true,(126399/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[153, 160, 12, 2, 174, 20, 120],⟨areaIndex (5,7,9),true,(18579/125000)⟩⟩, .regular ⟨.polynomial 31,[25, 124, 154, 10, 54, 128, 53],⟨areaIndex (1,8,9),true,(17823/125000)⟩⟩,
   .regular ⟨.polynomial 66,[40, 162, 4],⟨areaIndex (0,1,9),true,(120819/250000)⟩⟩, .regular ⟨.polynomial 67,[20, 33, 44],⟨areaIndex (0,2,8),true,(68427/200000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 164, 14],⟨areaIndex (0,2,9),true,(180481/500000)⟩⟩, .regular ⟨.polynomial 33,[20, 11, 132],⟨areaIndex (0,3,9),true,(390637/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[170, 12, 130],⟨areaIndex (0,4,9),true,(105707/250000)⟩⟩, .regular ⟨.polynomial 34,[23, 159, 148],⟨areaIndex (1,2,3),true,(173921/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 6, 132],⟨areaIndex (1,4,9),true,(215367/500000)⟩⟩, .regular ⟨.polynomial 69,[45, 12, 57],⟨areaIndex (1,5,8),true,(52757/125000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 146, 54],⟨areaIndex (2,4,5),true,(482241/1000000)⟩⟩, .regular ⟨.polynomial 71,[149, 20, 135],⟨areaIndex (2,4,9),true,(279447/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(279447/1000000)⟩, ⟨areaIndex (2,4,5),true,(482241/1000000)⟩, ⟨areaIndex (1,5,8),true,(52757/125000)⟩,
   ⟨areaIndex (1,4,9),true,(215367/500000)⟩, ⟨areaIndex (1,2,3),true,(173921/500000)⟩, ⟨areaIndex (0,4,9),true,(105707/250000)⟩,
   ⟨areaIndex (0,3,9),true,(390637/1000000)⟩, ⟨areaIndex (0,2,9),true,(180481/500000)⟩, ⟨areaIndex (0,2,8),true,(68427/200000)⟩,
   ⟨areaIndex (0,1,9),true,(120819/250000)⟩, ⟨areaIndex (1,8,9),true,(17823/125000)⟩, ⟨areaIndex (5,7,9),true,(18579/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[148, 22, 11],⟨areaIndex (2,5,9),true,(199339/500000)⟩⟩, .regular ⟨.polynomial 38,[27, 140, 136],⟨areaIndex (3,5,9),true,(416443/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 138, 137],⟨areaIndex (4,5,9),true,(422583/1000000)⟩⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (1,2,5),true,(173921/500000)⟩⟩,
   .regular ⟨.polynomial 43,[42],⟨areaIndex (3,4,5),false,(251989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[136, 167, 21, 55, 44, 9, 161],⟨areaIndex (2,3,7),true,(179351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[137, 168, 22, 56, 14, 34, 156],⟨areaIndex (2,7,8),true,(5837/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[138, 169, 23, 57, 14, 174, 7],⟨areaIndex (2,7,9),true,(173411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[137, 22, 180, 58, 48, 10, 143],⟨areaIndex (5,7,8),true,(138463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[135, 1, 181, 38, 33, 47, 7],⟨areaIndex (3,5,7),true,(27067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[136, 2, 182, 39, 135, 125],⟨areaIndex (3,7,9),false,(505593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[137, 3, 183, 40, 188, 12, 8],⟨areaIndex (4,5,7),true,(21831/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(21831/100000)⟩, ⟨areaIndex (3,7,9),false,(505593/1000000)⟩, ⟨areaIndex (3,5,7),true,(27067/100000)⟩,
   ⟨areaIndex (5,7,8),true,(138463/1000000)⟩, ⟨areaIndex (2,7,9),true,(173411/1000000)⟩, ⟨areaIndex (2,7,8),true,(5837/40000)⟩,
   ⟨areaIndex (2,3,7),true,(179351/500000)⟩, ⟨areaIndex (3,4,5),false,(251989/1000000)⟩, ⟨areaIndex (1,2,5),true,(173921/500000)⟩,
   ⟨areaIndex (4,5,9),true,(422583/1000000)⟩, ⟨areaIndex (3,5,9),true,(416443/1000000)⟩, ⟨areaIndex (2,5,9),true,(199339/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[132, 151, 22, 176, 174, 55, 43],⟨areaIndex (4,7,8),true,(7073/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[132, 1, 61, 175, 177, 155, 39],⟨areaIndex (3,7,8),true,(55093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[78, 4, 162, 8, 18, 10],⟨areaIndex (1,2,7),true,(173231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[79, 5, 163, 9, 11, 180],⟨areaIndex (1,5,7),true,(89953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[80, 6, 164, 10, 80],⟨areaIndex (3,5,7),false,(227649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[81, 7, 165, 11, 80, 12],⟨areaIndex (4,5,7),false,(48471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[82, 44, 52, 171, 22, 14],⟨areaIndex (1,2,8),true,(42729/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[132, 155, 40, 169, 4, 181, 33],⟨areaIndex (1,7,8),true,(34971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[64, 11, 13, 168, 176, 164, 162],⟨areaIndex (3,4,7),true,(139117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[133, 32, 13, 169, 209, 207, 30],⟨areaIndex (0,1,7),true,(78041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[131, 157, 161, 48, 39, 197, 194],⟨areaIndex (0,7,8),true,(26803/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[12, 157, 162, 9, 47, 198, 46],⟨areaIndex (0,5,8),true,(51693/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(51693/500000)⟩, ⟨areaIndex (0,7,8),true,(26803/250000)⟩, ⟨areaIndex (0,1,7),true,(78041/500000)⟩,
   ⟨areaIndex (3,4,7),true,(139117/1000000)⟩, ⟨areaIndex (1,7,8),true,(34971/250000)⟩, ⟨areaIndex (1,2,8),true,(42729/250000)⟩,
   ⟨areaIndex (4,5,7),false,(48471/125000)⟩, ⟨areaIndex (3,5,7),false,(227649/500000)⟩, ⟨areaIndex (1,5,7),true,(89953/500000)⟩,
   ⟨areaIndex (1,2,7),true,(173231/1000000)⟩, ⟨areaIndex (3,7,8),true,(55093/500000)⟩, ⟨areaIndex (4,7,8),true,(7073/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, false⟩,[132, 159, 160, 44, 24, 23],⟨areaIndex (2,8,9),true,(95943/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 11],⟨areaIndex (0,2,3),true,(90531/125000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 17],⟨areaIndex (2,3,5),true,(755499/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 4, 7],⟨areaIndex (0,1,8),true,(201589/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 192, 181],⟨areaIndex (1,2,3),true,(89229/250000)⟩⟩, .regular ⟨.polynomial 72,[13, 9, 20],⟨areaIndex (1,5,8),true,(458253/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[43, 178, 18],⟨areaIndex (2,4,5),true,(495499/1000000)⟩⟩, .regular ⟨.polynomial 73,[181, 6, 167],⟨areaIndex (2,4,9),true,(281943/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[180, 25, 23],⟨areaIndex (2,5,8),true,(94347/250000)⟩⟩, .regular ⟨.polynomial 51,[181, 25, 44],⟨areaIndex (2,5,9),true,(415043/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 173, 168],⟨areaIndex (3,7,9),true,(148093/500000)⟩⟩, .regular ⟨.polynomial 53,[22, 171, 169],⟨areaIndex (4,7,9),true,(16373/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(16373/50000)⟩, ⟨areaIndex (3,7,9),true,(148093/500000)⟩, ⟨areaIndex (2,5,9),true,(415043/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(94347/250000)⟩, ⟨areaIndex (2,4,9),true,(281943/1000000)⟩, ⟨areaIndex (2,4,5),true,(495499/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(458253/1000000)⟩, ⟨areaIndex (1,2,3),true,(89229/250000)⟩, ⟨areaIndex (0,1,8),true,(201589/500000)⟩,
   ⟨areaIndex (2,3,5),true,(755499/1000000)⟩, ⟨areaIndex (0,2,3),true,(90531/125000)⟩, ⟨areaIndex (2,8,9),true,(95943/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[10, 184, 61, 30, 100],⟨areaIndex (0,2,7),true,(57693/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 4, 33, 190, 101],⟨areaIndex (1,2,8),true,(184173/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[225, 191, 12, 202, 161],⟨areaIndex (0,3,8),true,(201399/1000000)⟩⟩, .regular ⟨.polynomial 12,[204, 192, 203, 12, 162],⟨areaIndex (3,5,8),true,(231601/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[226, 13, 64, 36, 161],⟨areaIndex (0,2,5),true,(110617/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 185, 218, 14, 104],⟨areaIndex (0,3,5),true,(55859/500000)⟩⟩,
   .regular ⟨.polynomial 57,[219, 53, 217, 39, 24],⟨areaIndex (0,5,9),true,(34249/250000)⟩⟩, .regular ⟨.polynomial 58,[37, 54, 191, 8, 26],⟨areaIndex (2,7,9),true,(177597/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 179, 10, 180, 152],⟨areaIndex (2,8,9),true,(24653/250000)⟩⟩, .regular ⟨.polynomial 21,[180, 211, 181, 210, 42, 209, 165],⟨areaIndex (4,5,8),true,(119039/500000)⟩⟩,
   .regular ⟨.polynomial 25,[202, 16, 190, 8, 15, 210, 110],⟨areaIndex (1,4,8),true,(52663/250000)⟩⟩, .regular ⟨.polynomial 61,[23, 199, 182, 21, 4, 200, 111],⟨areaIndex (0,8,9),true,(98909/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(98909/1000000)⟩, ⟨areaIndex (1,4,8),true,(52663/250000)⟩, ⟨areaIndex (4,5,8),true,(119039/500000)⟩,
   ⟨areaIndex (2,8,9),true,(24653/250000)⟩, ⟨areaIndex (2,7,9),true,(177597/1000000)⟩, ⟨areaIndex (0,5,9),true,(34249/250000)⟩,
   ⟨areaIndex (0,3,5),true,(55859/500000)⟩, ⟨areaIndex (0,2,5),true,(110617/1000000)⟩, ⟨areaIndex (3,5,8),true,(231601/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(201399/1000000)⟩, ⟨areaIndex (1,2,8),true,(184173/1000000)⟩, ⟨areaIndex (0,2,7),true,(57693/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 74,[28, 7, 25, 44, 20, 196, 92],⟨areaIndex (0,1,7),true,(16163/100000)⟩⟩, .regular ⟨.polynomial 26,[14, 8, 221, 22, 55, 197, 161],⟨areaIndex (0,3,7),true,(209901/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 9, 222, 19, 55, 198, 162],⟨areaIndex (0,4,7),true,(229/1250)⟩⟩, .regular ⟨.polynomial 75,[217, 199, 30, 47, 213, 24, 114],⟨areaIndex (1,3,7),true,(100857/500000)⟩⟩,
   .regular ⟨.polynomial 62,[214, 19, 39, 48, 5, 200, 115],⟨areaIndex (1,7,8),true,(4503/31250)⟩⟩, .regular ⟨.polynomial 28,[215, 19, 17, 49, 56, 201, 116],⟨areaIndex (1,7,9),true,(10683/40000)⟩⟩,
   .regular ⟨.polynomial 63,[25, 42, 27, 216, 50, 33, 175],⟨areaIndex (2,4,7),true,(50107/250000)⟩⟩, .regular ⟨.polynomial 65,[220, 227, 13, 1, 241, 20, 187],⟨areaIndex (5,7,9),true,(76659/500000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 191, 221, 11, 52, 195, 120],⟨areaIndex (1,8,9),true,(152957/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 229, 3],⟨areaIndex (0,1,9),true,(104341/200000)⟩⟩,
   .regular ⟨.polynomial 67,[21, 35, 51],⟨areaIndex (0,2,8),true,(368523/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 231, 15],⟨areaIndex (0,2,9),true,(385983/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(385983/1000000)⟩, ⟨areaIndex (0,2,8),true,(368523/1000000)⟩, ⟨areaIndex (0,1,9),true,(104341/200000)⟩,
   ⟨areaIndex (1,8,9),true,(152957/1000000)⟩, ⟨areaIndex (5,7,9),true,(76659/500000)⟩, ⟨areaIndex (2,4,7),true,(50107/250000)⟩,
   ⟨areaIndex (1,7,9),true,(10683/40000)⟩, ⟨areaIndex (1,7,8),true,(4503/31250)⟩, ⟨areaIndex (1,3,7),true,(100857/500000)⟩,
   ⟨areaIndex (0,4,7),true,(229/1250)⟩, ⟨areaIndex (0,3,7),true,(209901/1000000)⟩, ⟨areaIndex (0,1,7),true,(16163/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[21, 12, 199],⟨areaIndex (0,3,9),true,(98327/250000)⟩⟩, .regular ⟨.polynomial 34,[23, 225, 214],⟨areaIndex (1,2,3),true,(370173/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[226, 5, 201],⟨areaIndex (1,3,9),true,(338957/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 6, 199],⟨areaIndex (1,4,9),true,(456609/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[48, 11, 55],⟨areaIndex (1,5,8),true,(92493/200000)⟩⟩, .regular ⟨.polynomial 70,[10, 213, 53],⟨areaIndex (2,4,5),true,(255869/500000)⟩⟩,
   .regular ⟨.polynomial 71,[216, 21, 202],⟨areaIndex (2,4,9),true,(71153/250000)⟩⟩, .regular ⟨.polynomial 37,[215, 23, 11],⟨areaIndex (2,5,9),true,(84783/200000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 207, 203],⟨areaIndex (3,5,9),true,(417601/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 205, 204],⟨areaIndex (4,5,9),true,(212039/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8],⟨areaIndex (1,2,5),true,(370173/1000000)⟩⟩, .regular ⟨.polynomial 43,[44],⟨areaIndex (3,4,5),false,(244501/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(244501/1000000)⟩, ⟨areaIndex (1,2,5),true,(370173/1000000)⟩, ⟨areaIndex (4,5,9),true,(212039/500000)⟩,
   ⟨areaIndex (3,5,9),true,(417601/1000000)⟩, ⟨areaIndex (2,5,9),true,(84783/200000)⟩, ⟨areaIndex (2,4,9),true,(71153/250000)⟩,
   ⟨areaIndex (2,4,5),true,(255869/500000)⟩, ⟨areaIndex (1,5,8),true,(92493/200000)⟩, ⟨areaIndex (1,4,9),true,(456609/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(338957/1000000)⟩, ⟨areaIndex (1,2,3),true,(370173/1000000)⟩, ⟨areaIndex (0,3,9),true,(98327/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[203, 234, 21, 23, 46, 10, 228],⟨areaIndex (2,3,7),true,(366403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[204, 235, 22, 24, 14, 35, 223],⟨areaIndex (2,7,8),true,(78331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[205, 236, 23, 25, 14, 241, 7],⟨areaIndex (2,7,9),true,(180563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[204, 21, 247, 26, 51, 10, 210],⟨areaIndex (5,7,8),true,(36363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[202, 1, 248, 39, 34, 49, 7],⟨areaIndex (3,5,7),true,(275627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[203, 2, 249, 40, 202, 192],⟨areaIndex (3,7,9),false,(500083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[204, 3, 250, 41, 255, 12, 8],⟨areaIndex (4,5,7),true,(225869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[199, 218, 22, 243, 241, 58, 43],⟨areaIndex (4,7,8),true,(35963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[199, 1, 64, 242, 244, 222, 40],⟨areaIndex (3,7,8),true,(110331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[145, 4, 229, 8, 55, 40],⟨areaIndex (0,2,7),true,(118947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[146, 5, 230, 9, 20, 11],⟨areaIndex (1,2,7),true,(37499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[147, 6, 231, 10, 12, 248],⟨areaIndex (1,5,7),true,(188593/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(188593/1000000)⟩, ⟨areaIndex (1,2,7),true,(37499/200000)⟩, ⟨areaIndex (0,2,7),true,(118947/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(110331/1000000)⟩, ⟨areaIndex (4,7,8),true,(35963/250000)⟩, ⟨areaIndex (4,5,7),true,(225869/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(500083/1000000)⟩, ⟨areaIndex (3,5,7),true,(275627/1000000)⟩, ⟨areaIndex (5,7,8),true,(36363/250000)⟩,
   ⟨areaIndex (2,7,9),true,(180563/1000000)⟩, ⟨areaIndex (2,7,8),true,(78331/500000)⟩, ⟨areaIndex (2,3,7),true,(366403/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[148, 7, 232, 11, 236, 16],⟨areaIndex (2,7,9),true,(36157/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[149, 8, 233, 12, 149],⟨areaIndex (3,5,7),false,(447597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[150, 9, 234, 13, 149, 14],⟨areaIndex (4,5,7),false,(190439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[151, 47, 54, 240, 25, 16],⟨areaIndex (1,2,8),true,(95989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[152, 48, 55, 241, 151, 16],⟨areaIndex (4,5,8),false,(448809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[202, 225, 44, 239, 6, 251, 35],⟨areaIndex (1,7,8),true,(149107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[134, 14, 16, 238, 246, 234, 232],⟨areaIndex (3,4,7),true,(28289/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[203, 35, 6, 239, 279, 277, 33],⟨areaIndex (0,1,7),true,(161731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[201, 227, 231, 52, 42, 267, 264],⟨areaIndex (0,7,8),true,(107883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[15, 227, 232, 12, 51, 268, 50],⟨areaIndex (0,5,8),true,(106187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, false⟩,[202, 229, 230, 48, 27, 26],⟨areaIndex (2,8,9),true,(20049/200000)⟩⟩, .regular ⟨.polynomial 45,[2, 14],⟨areaIndex (0,2,3),true,(90633/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(90633/125000)⟩, ⟨areaIndex (2,8,9),true,(20049/200000)⟩, ⟨areaIndex (0,5,8),true,(106187/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(107883/1000000)⟩, ⟨areaIndex (0,1,7),true,(161731/1000000)⟩, ⟨areaIndex (3,4,7),true,(28289/200000)⟩,
   ⟨areaIndex (1,7,8),true,(149107/1000000)⟩, ⟨areaIndex (4,5,8),false,(448809/1000000)⟩, ⟨areaIndex (1,2,8),true,(95989/500000)⟩,
   ⟨areaIndex (4,5,7),false,(190439/500000)⟩, ⟨areaIndex (3,5,7),false,(447597/1000000)⟩, ⟨areaIndex (2,7,9),true,(36157/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[15, 20],⟨areaIndex (2,3,5),true,(762633/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 4, 7],⟨areaIndex (0,1,8),true,(418721/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[6, 270, 44],⟨areaIndex (0,1,9),true,(260903/500000)⟩⟩, .regular ⟨.polynomial 78,[17, 6, 25],⟨areaIndex (0,2,8),true,(95873/250000)⟩⟩,
   .regular ⟨.polynomial 79,[18, 272, 15],⟨areaIndex (0,2,9),true,(98183/250000)⟩⟩, .regular ⟨.polynomial 48,[13, 265, 254],⟨areaIndex (1,2,3),true,(188989/500000)⟩⟩,
   .regular ⟨.polynomial 80,[264, 18, 23],⟨areaIndex (1,4,5),true,(253731/500000)⟩⟩, .regular ⟨.polynomial 72,[19, 13, 27],⟨areaIndex (1,5,8),true,(30197/62500)⟩⟩,
   .regular ⟨.polynomial 49,[49, 252, 25],⟨areaIndex (2,4,5),true,(519297/1000000)⟩⟩, .regular ⟨.polynomial 73,[255, 10, 241],⟨areaIndex (2,4,9),true,(57249/200000)⟩⟩,
   .regular ⟨.polynomial 50,[254, 32, 30],⟨areaIndex (2,5,8),true,(197557/500000)⟩⟩, .regular ⟨.polynomial 51,[255, 22, 51],⟨areaIndex (2,5,9),true,(427103/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(427103/1000000)⟩, ⟨areaIndex (2,5,8),true,(197557/500000)⟩, ⟨areaIndex (2,4,9),true,(57249/200000)⟩,
   ⟨areaIndex (2,4,5),true,(519297/1000000)⟩, ⟨areaIndex (1,5,8),true,(30197/62500)⟩, ⟨areaIndex (1,4,5),true,(253731/500000)⟩,
   ⟨areaIndex (1,2,3),true,(188989/500000)⟩, ⟨areaIndex (0,2,9),true,(98183/250000)⟩, ⟨areaIndex (0,2,8),true,(95873/250000)⟩,
   ⟨areaIndex (0,1,9),true,(260903/500000)⟩, ⟨areaIndex (0,1,8),true,(418721/1000000)⟩, ⟨areaIndex (2,3,5),true,(762633/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[27, 247, 242],⟨areaIndex (3,7,9),true,(296331/1000000)⟩⟩, .regular ⟨.polynomial 53,[29, 245, 243],⟨areaIndex (4,7,9),true,(82463/250000)⟩⟩,
   .regular ⟨.polynomial 81,[8, 5, 39, 266, 174],⟨areaIndex (1,2,4),true,(82569/250000)⟩⟩, .regular ⟨.polynomial 82,[9, 259, 40, 38, 175],⟨areaIndex (1,2,7),true,(37659/200000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 5, 41, 265, 176],⟨areaIndex (1,2,8),true,(202613/1000000)⟩⟩, .regular ⟨.polynomial 12,[278, 266, 277, 16, 236],⟨areaIndex (3,5,8),true,(3636/15625)⟩⟩,
   .regular ⟨.polynomial 55,[300, 17, 72, 43, 235],⟨areaIndex (0,2,5),true,(114483/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 259, 292, 18, 178],⟨areaIndex (0,3,5),true,(113137/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[293, 60, 291, 46, 29],⟨areaIndex (0,5,9),true,(17623/125000)⟩⟩, .regular ⟨.polynomial 83,[67, 265, 292, 44, 31],⟨areaIndex (0,2,7),true,(59871/500000)⟩⟩,
   .regular ⟨.polynomial 84,[268, 253, 11, 254, 29],⟨areaIndex (2,8,9),true,(12643/125000)⟩⟩, .regular ⟨.polynomial 85,[14, 291, 49, 1, 13, 294, 231],⟨areaIndex (0,4,7),true,(11833/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(11833/62500)⟩, ⟨areaIndex (2,8,9),true,(12643/125000)⟩, ⟨areaIndex (0,2,7),true,(59871/500000)⟩,
   ⟨areaIndex (0,5,9),true,(17623/125000)⟩, ⟨areaIndex (0,3,5),true,(113137/1000000)⟩, ⟨areaIndex (0,2,5),true,(114483/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3636/15625)⟩, ⟨areaIndex (1,2,8),true,(202613/1000000)⟩, ⟨areaIndex (1,2,7),true,(37659/200000)⟩,
   ⟨areaIndex (1,2,4),true,(82569/250000)⟩, ⟨areaIndex (4,7,9),true,(82463/250000)⟩, ⟨areaIndex (3,7,9),true,(296331/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 86,[49, 292, 268, 21, 8, 3, 246],⟨areaIndex (1,5,7),true,(94299/500000)⟩⟩, .regular ⟨.polynomial 87,[3, 285, 28, 19, 21, 69, 253],⟨areaIndex (2,7,8),true,(156789/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[4, 59, 294, 20, 21, 70, 254],⟨areaIndex (2,7,9),true,(46987/250000)⟩⟩, .regular ⟨.polynomial 21,[258, 289, 259, 288, 53, 287, 243],⟨areaIndex (4,5,8),true,(238323/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[280, 20, 268, 11, 19, 288, 188],⟨areaIndex (1,4,8),true,(111321/500000)⟩⟩, .regular ⟨.polynomial 61,[31, 277, 260, 29, 8, 278, 189],⟨areaIndex (0,8,9),true,(12461/125000)⟩⟩,
   .regular ⟨.polynomial 74,[36, 11, 33, 55, 28, 274, 170],⟨areaIndex (0,1,7),true,(171809/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 12, 299, 30, 66, 275, 239],⟨areaIndex (0,3,7),true,(6657/31250)⟩⟩,
   .regular ⟨.polynomial 75,[294, 276, 37, 57, 290, 31, 191],⟨areaIndex (1,3,7),true,(208139/1000000)⟩⟩, .regular ⟨.polynomial 62,[291, 22, 49, 58, 4, 277, 192],⟨areaIndex (1,7,8),true,(76769/500000)⟩⟩,
   .regular ⟨.polynomial 28,[292, 22, 20, 59, 66, 278, 193],⟨areaIndex (1,7,9),true,(283339/1000000)⟩⟩, .regular ⟨.polynomial 63,[29, 52, 34, 293, 60, 40, 252],⟨areaIndex (2,4,7),true,(13297/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(13297/62500)⟩, ⟨areaIndex (1,7,9),true,(283339/1000000)⟩, ⟨areaIndex (1,7,8),true,(76769/500000)⟩,
   ⟨areaIndex (1,3,7),true,(208139/1000000)⟩, ⟨areaIndex (0,3,7),true,(6657/31250)⟩, ⟨areaIndex (0,1,7),true,(171809/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(12461/125000)⟩, ⟨areaIndex (1,4,8),true,(111321/500000)⟩, ⟨areaIndex (4,5,8),true,(238323/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(46987/250000)⟩, ⟨areaIndex (2,7,8),true,(156789/1000000)⟩, ⟨areaIndex (1,5,7),true,(94299/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 89,[29, 304, 309, 1, 318, 22, 263],⟨areaIndex (5,7,9),true,(31351/200000)⟩⟩, .regular ⟨.polynomial 90,[22, 268, 30, 14, 62, 269, 196],⟨areaIndex (1,8,9),true,(161537/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[7, 6, 5],⟨areaIndex (0,1,3),true,(148243/250000)⟩⟩, .regular ⟨.polynomial 66,[8, 307, 4],⟨areaIndex (0,1,9),true,(137037/250000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 43, 14],⟨areaIndex (0,2,8),true,(192207/500000)⟩⟩, .regular ⟨.polynomial 34,[24, 301, 290],⟨areaIndex (1,2,3),true,(388613/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[302, 4, 277],⟨areaIndex (1,3,9),true,(347537/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 5, 275],⟨areaIndex (1,4,9),true,(477179/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[19, 10, 64],⟨areaIndex (1,5,8),true,(121897/250000)⟩⟩, .regular ⟨.polynomial 70,[9, 289, 62],⟨areaIndex (2,4,5),true,(531621/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[292, 23, 278],⟨areaIndex (2,4,9),true,(35893/125000)⟩⟩, .regular ⟨.polynomial 36,[291, 21, 67],⟨areaIndex (2,5,8),true,(395241/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(395241/1000000)⟩, ⟨areaIndex (2,4,9),true,(35893/125000)⟩, ⟨areaIndex (2,4,5),true,(531621/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(121897/250000)⟩, ⟨areaIndex (1,4,9),true,(477179/1000000)⟩, ⟨areaIndex (1,3,9),true,(347537/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(388613/1000000)⟩, ⟨areaIndex (0,2,8),true,(192207/500000)⟩, ⟨areaIndex (0,1,9),true,(137037/250000)⟩,
   ⟨areaIndex (0,1,3),true,(148243/250000)⟩, ⟨areaIndex (1,8,9),true,(161537/1000000)⟩, ⟨areaIndex (5,7,9),true,(31351/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[292, 21, 11],⟨areaIndex (2,5,9),true,(437703/1000000)⟩⟩, .regular ⟨.polynomial 38,[31, 284, 280],⟨areaIndex (3,5,9),true,(26169/62500)⟩⟩,
   .regular ⟨.polynomial 39,[22, 282, 281],⟨areaIndex (4,5,9),true,(424323/1000000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(388613/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[51],⟨areaIndex (3,4,5),false,(237367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[280, 311, 29, 22, 12, 36, 299],⟨areaIndex (2,7,8),true,(10311/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[279, 19, 322, 23, 336, 267],⟨areaIndex (1,5,7),false,(380251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[280, 20, 323, 24, 57, 10, 286],⟨areaIndex (5,7,8),true,(150111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[278, 29, 324, 34, 36, 55, 6],⟨areaIndex (3,5,7),true,(4378/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[279, 30, 325, 35, 330, 11, 6],⟨areaIndex (4,5,7),true,(231589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[277, 307, 318, 41, 19, 58],⟨areaIndex (0,3,8),true,(101909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[275, 294, 21, 319, 317, 64, 45],⟨areaIndex (4,7,8),true,(36401/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(36401/250000)⟩, ⟨areaIndex (0,3,8),true,(101909/500000)⟩, ⟨areaIndex (4,5,7),true,(231589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4378/15625)⟩, ⟨areaIndex (5,7,8),true,(150111/1000000)⟩, ⟨areaIndex (1,5,7),false,(380251/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(10311/62500)⟩, ⟨areaIndex (3,4,5),false,(237367/1000000)⟩, ⟨areaIndex (1,2,5),true,(388613/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(424323/1000000)⟩, ⟨areaIndex (3,5,9),true,(26169/62500)⟩, ⟨areaIndex (2,5,9),true,(437703/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[275, 2, 35, 318, 18, 312, 59],⟨areaIndex (2,3,7),true,(373607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[276, 3, 36, 319, 321, 299, 43],⟨areaIndex (3,7,8),true,(110469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[222, 5, 306, 1, 62, 43],⟨areaIndex (0,2,7),true,(60751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[223, 6, 307, 2, 21, 11],⟨areaIndex (1,2,7),true,(99961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[224, 7, 308, 3, 12, 325],⟨areaIndex (1,5,7),true,(196153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[225, 8, 309, 4, 313, 16],⟨areaIndex (2,7,9),true,(23729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[226, 9, 310, 5, 226],⟨areaIndex (3,5,7),false,(440393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[227, 10, 311, 6, 226, 14],⟨areaIndex (4,5,7),false,(18721/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[228, 50, 20, 317, 26, 16],⟨areaIndex (1,2,8),true,(209191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[229, 51, 21, 318, 228, 16],⟨areaIndex (4,5,8),false,(436321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[279, 302, 47, 316, 51, 343, 49],⟨areaIndex (0,5,8),true,(13439/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[280, 303, 48, 317, 7, 329, 36],⟨areaIndex (1,7,8),true,(155101/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(155101/1000000)⟩, ⟨areaIndex (0,5,8),true,(13439/125000)⟩, ⟨areaIndex (4,5,8),false,(436321/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(209191/1000000)⟩, ⟨areaIndex (4,5,7),false,(18721/50000)⟩, ⟨areaIndex (3,5,7),false,(440393/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23729/125000)⟩, ⟨areaIndex (1,5,7),true,(196153/1000000)⟩, ⟨areaIndex (1,2,7),true,(99961/500000)⟩,
   ⟨areaIndex (0,2,7),true,(60751/500000)⟩, ⟨areaIndex (3,7,8),true,(110469/1000000)⟩, ⟨areaIndex (2,3,7),true,(373607/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[212, 16, 18, 316, 324, 312, 310],⟨areaIndex (3,4,7),true,(35749/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[278, 304, 308, 55, 41, 344, 341],⟨areaIndex (0,7,8),true,(108281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, false⟩,[278, 305, 306, 46, 27, 25],⟨areaIndex (2,8,9),true,(51277/500000)⟩⟩, .regular ⟨.polynomial 45,[1, 13],⟨areaIndex (0,2,3),true,(907/1250)⟩⟩,
   .regular ⟨.polynomial 46,[14, 20],⟨areaIndex (2,3,5),true,(76743/100000)⟩⟩, .regular ⟨.polynomial 78,[14, 3, 23],⟨areaIndex (0,2,8),true,(394759/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 346, 12],⟨areaIndex (0,2,9),true,(202167/500000)⟩⟩, .regular ⟨.polynomial 92,[20, 49, 314],⟨areaIndex (0,3,9),true,(198253/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 340, 329],⟨areaIndex (1,2,3),true,(395191/1000000)⟩⟩, .regular ⟨.polynomial 80,[339, 16, 23],⟨areaIndex (1,4,5),true,(260371/500000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 10, 26],⟨areaIndex (1,5,8),true,(100273/200000)⟩⟩, .regular ⟨.polynomial 49,[47, 327, 25],⟨areaIndex (2,4,5),true,(537341/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(537341/1000000)⟩, ⟨areaIndex (1,5,8),true,(100273/200000)⟩, ⟨areaIndex (1,4,5),true,(260371/500000)⟩,
   ⟨areaIndex (1,2,3),true,(395191/1000000)⟩, ⟨areaIndex (0,3,9),true,(198253/500000)⟩, ⟨areaIndex (0,2,9),true,(202167/500000)⟩,
   ⟨areaIndex (0,2,8),true,(394759/1000000)⟩, ⟨areaIndex (2,3,5),true,(76743/100000)⟩, ⟨areaIndex (0,2,3),true,(907/1250)⟩,
   ⟨areaIndex (2,8,9),true,(51277/500000)⟩, ⟨areaIndex (0,7,8),true,(108281/1000000)⟩, ⟨areaIndex (3,4,7),true,(35749/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 73,[330, 9, 316],⟨areaIndex (2,4,9),true,(144277/500000)⟩⟩, .regular ⟨.polynomial 50,[329, 31, 29],⟨areaIndex (2,5,8),true,(408087/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[330, 20, 49],⟨areaIndex (2,5,9),true,(439587/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 322, 317],⟨areaIndex (3,7,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 320, 318],⟨areaIndex (4,7,9),true,(82901/250000)⟩⟩, .regular ⟨.polynomial 81,[8, 5, 37, 341, 249],⟨areaIndex (1,2,4),true,(176833/500000)⟩⟩,
   .regular ⟨.polynomial 82,[9, 334, 38, 29, 250],⟨areaIndex (1,2,7),true,(50149/250000)⟩⟩, .regular ⟨.polynomial 54,[10, 5, 39, 340, 251],⟨areaIndex (1,2,8),true,(43531/200000)⟩⟩,
   .regular ⟨.polynomial 12,[353, 341, 352, 15, 311],⟨areaIndex (3,5,8),true,(116723/500000)⟩⟩, .regular ⟨.polynomial 93,[375, 337, 364, 41, 38],⟨areaIndex (0,2,5),true,(11779/100000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 334, 367, 17, 253],⟨areaIndex (0,3,5),true,(57091/500000)⟩⟩, .regular ⟨.polynomial 57,[368, 58, 366, 44, 27],⟨areaIndex (0,5,9),true,(14433/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(14433/100000)⟩, ⟨areaIndex (0,3,5),true,(57091/500000)⟩, ⟨areaIndex (0,2,5),true,(11779/100000)⟩,
   ⟨areaIndex (3,5,8),true,(116723/500000)⟩, ⟨areaIndex (1,2,8),true,(43531/200000)⟩, ⟨areaIndex (1,2,7),true,(50149/250000)⟩,
   ⟨areaIndex (1,2,4),true,(176833/500000)⟩, ⟨areaIndex (4,7,9),true,(82901/250000)⟩, ⟨areaIndex (3,7,9),true,(296469/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(439587/1000000)⟩, ⟨areaIndex (2,5,8),true,(408087/1000000)⟩, ⟨areaIndex (2,4,9),true,(144277/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 83,[64, 340, 367, 35, 29],⟨areaIndex (0,2,7),true,(123881/1000000)⟩⟩, .regular ⟨.polynomial 84,[343, 328, 11, 329, 27],⟨areaIndex (2,8,9),true,(26701/250000)⟩⟩,
   .regular ⟨.polynomial 85,[14, 366, 47, 1, 13, 369, 306],⟨areaIndex (0,4,7),true,(48717/250000)⟩⟩, .regular ⟨.polynomial 86,[47, 367, 343, 59, 8, 3, 321],⟨areaIndex (1,5,7),true,(99957/500000)⟩⟩,
   .regular ⟨.polynomial 87,[3, 360, 26, 19, 22, 67, 328],⟨areaIndex (2,7,8),true,(41383/250000)⟩⟩, .regular ⟨.polynomial 88,[4, 58, 369, 20, 22, 68, 329],⟨areaIndex (2,7,9),true,(19887/100000)⟩⟩,
   .regular ⟨.polynomial 21,[333, 364, 334, 363, 51, 362, 318],⟨areaIndex (4,5,8),true,(238363/1000000)⟩⟩, .regular ⟨.polynomial 25,[355, 20, 343, 11, 19, 363, 263],⟨areaIndex (1,4,8),true,(231637/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[33, 352, 335, 28, 8, 353, 264],⟨areaIndex (0,8,9),true,(50111/500000)⟩⟩, .regular ⟨.polynomial 94,[70, 11, 373, 53, 65, 349, 313],⟨areaIndex (0,1,7),true,(45373/250000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 12, 374, 29, 26, 350, 314],⟨areaIndex (0,3,7),true,(43129/200000)⟩⟩, .regular ⟨.polynomial 75,[369, 351, 34, 55, 365, 30, 266],⟨areaIndex (1,3,7),true,(213211/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(213211/1000000)⟩, ⟨areaIndex (0,3,7),true,(43129/200000)⟩, ⟨areaIndex (0,1,7),true,(45373/250000)⟩,
   ⟨areaIndex (0,8,9),true,(50111/500000)⟩, ⟨areaIndex (1,4,8),true,(231637/1000000)⟩, ⟨areaIndex (4,5,8),true,(238363/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19887/100000)⟩, ⟨areaIndex (2,7,8),true,(41383/250000)⟩, ⟨areaIndex (1,5,7),true,(99957/500000)⟩,
   ⟨areaIndex (0,4,7),true,(48717/250000)⟩, ⟨areaIndex (2,8,9),true,(26701/250000)⟩, ⟨areaIndex (0,2,7),true,(123881/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 62,[366, 22, 48, 56, 4, 352, 267],⟨areaIndex (1,7,8),true,(32199/200000)⟩⟩, .regular ⟨.polynomial 28,[367, 22, 20, 57, 65, 353, 268],⟨areaIndex (1,7,9),true,(296983/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 52, 33, 368, 58, 37, 327],⟨areaIndex (2,4,7),true,(891/4000)⟩⟩, .regular ⟨.polynomial 89,[29, 379, 384, 1, 393, 22, 338],⟨areaIndex (5,7,9),true,(80383/500000)⟩⟩,
   .regular ⟨.polynomial 90,[22, 343, 30, 14, 60, 344, 271],⟨areaIndex (1,8,9),true,(172883/1000000)⟩⟩, .regular ⟨.polynomial 91,[7, 6, 5],⟨areaIndex (0,1,3),true,(152587/250000)⟩⟩,
   .regular ⟨.polynomial 95,[8, 15, 372],⟨areaIndex (0,1,4),true,(5867/12500)⟩⟩, .regular ⟨.polynomial 66,[9, 383, 5],⟨areaIndex (0,1,9),true,(22859/40000)⟩⟩,
   .regular ⟨.polynomial 96,[19, 17, 5],⟨areaIndex (0,2,4),true,(541499/1000000)⟩⟩, .regular ⟨.polynomial 67,[20, 43, 16],⟨areaIndex (0,2,8),true,(198847/500000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 378, 367],⟨areaIndex (1,2,3),true,(80731/200000)⟩⟩, .regular ⟨.polynomial 76,[379, 6, 354],⟨areaIndex (1,3,9),true,(358883/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(358883/1000000)⟩, ⟨areaIndex (1,2,3),true,(80731/200000)⟩, ⟨areaIndex (0,2,8),true,(198847/500000)⟩,
   ⟨areaIndex (0,2,4),true,(541499/1000000)⟩, ⟨areaIndex (0,1,9),true,(22859/40000)⟩, ⟨areaIndex (0,1,4),true,(5867/12500)⟩,
   ⟨areaIndex (0,1,3),true,(152587/250000)⟩, ⟨areaIndex (1,8,9),true,(172883/1000000)⟩, ⟨areaIndex (5,7,9),true,(80383/500000)⟩,
   ⟨areaIndex (2,4,7),true,(891/4000)⟩, ⟨areaIndex (1,7,9),true,(296983/1000000)⟩, ⟨areaIndex (1,7,8),true,(32199/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[16, 7, 352],⟨areaIndex (1,4,9),true,(6219/12500)⟩⟩, .regular ⟨.polynomial 69,[21, 12, 65],⟨areaIndex (1,5,8),true,(25551/50000)⟩⟩,
   .regular ⟨.polynomial 97,[282, 333, 35],⟨areaIndex (3,5,9),false,(181339/250000)⟩⟩, .regular ⟨.polynomial 70,[12, 367, 65],⟨areaIndex (2,4,5),true,(547339/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[368, 23, 68],⟨areaIndex (2,5,8),true,(408643/1000000)⟩⟩, .regular ⟨.polynomial 37,[369, 23, 13],⟨areaIndex (2,5,9),true,(113159/250000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 361, 357],⟨areaIndex (3,5,9),true,(209723/500000)⟩⟩, .regular ⟨.polynomial 39,[24, 359, 358],⟨areaIndex (4,5,9),true,(424363/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(80731/200000)⟩⟩, .regular ⟨.polynomial 43,[52],⟨areaIndex (3,4,5),false,(23257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[357, 388, 31, 24, 12, 38, 376],⟨areaIndex (2,7,8),true,(43039/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[356, 21, 399, 25, 413, 344],⟨areaIndex (1,5,7),false,(361283/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(361283/1000000)⟩, ⟨areaIndex (2,7,8),true,(43039/250000)⟩, ⟨areaIndex (3,4,5),false,(23257/100000)⟩,
   ⟨areaIndex (1,2,5),true,(80731/200000)⟩, ⟨areaIndex (4,5,9),true,(424363/1000000)⟩, ⟨areaIndex (3,5,9),true,(209723/500000)⟩,
   ⟨areaIndex (2,5,9),true,(113159/250000)⟩, ⟨areaIndex (2,5,8),true,(408643/1000000)⟩, ⟨areaIndex (2,4,5),true,(547339/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(181339/250000)⟩, ⟨areaIndex (1,5,8),true,(25551/50000)⟩, ⟨areaIndex (1,4,9),true,(6219/12500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[357, 22, 400, 26, 61, 10, 363],⟨areaIndex (5,7,8),true,(153999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,2, true⟩,[355, 31, 401, 36, 362, 351],⟨areaIndex (1,2,7),false,(386517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[356, 32, 402, 37, 39, 57, 7],⟨areaIndex (3,5,7),true,(283951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[357, 33, 403, 38, 408, 11, 7],⟨areaIndex (4,5,7),true,(236477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[355, 385, 396, 44, 22, 60],⟨areaIndex (0,3,8),true,(51647/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[356, 386, 397, 45, 22, 20, 413],⟨areaIndex (0,4,8),true,(122499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[354, 373, 25, 398, 396, 65, 49],⟨areaIndex (4,7,8),true,(36833/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[354, 3, 39, 397, 20, 391, 62],⟨areaIndex (2,3,7),true,(37971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[355, 4, 40, 398, 400, 378, 47],⟨areaIndex (3,7,8),true,(110561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[355, 373, 28, 37, 423, 414, 45],⟨areaIndex (0,5,8),true,(27243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[302, 7, 386, 2, 13, 403],⟨areaIndex (1,5,7),true,(202473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[303, 8, 387, 3, 391, 17],⟨areaIndex (2,7,9),true,(199029/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(199029/1000000)⟩, ⟨areaIndex (1,5,7),true,(202473/1000000)⟩, ⟨areaIndex (0,5,8),true,(27243/250000)⟩,
   ⟨areaIndex (3,7,8),true,(110561/1000000)⟩, ⟨areaIndex (2,3,7),true,(37971/100000)⟩, ⟨areaIndex (4,7,8),true,(36833/250000)⟩,
   ⟨areaIndex (0,4,8),true,(122499/500000)⟩, ⟨areaIndex (0,3,8),true,(51647/250000)⟩, ⟨areaIndex (4,5,7),true,(236477/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(283951/1000000)⟩, ⟨areaIndex (1,2,7),false,(386517/1000000)⟩, ⟨areaIndex (5,7,8),true,(153999/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[304, 9, 388, 4, 304],⟨areaIndex (3,5,7),false,(43429/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[305, 10, 389, 5, 304, 15],⟨areaIndex (4,5,7),false,(369077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[306, 53, 21, 395, 27, 17],⟨areaIndex (1,2,8),true,(223253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[307, 54, 22, 396, 306, 17],⟨areaIndex (4,5,8),false,(427013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[288, 15, 17, 392, 400, 388, 386],⟨areaIndex (3,4,7),true,(144291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[26, 380, 384, 56, 42, 420, 417],⟨areaIndex (0,7,8),true,(27181/250000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 9],⟨areaIndex (0,2,3),true,(145227/200000)⟩⟩, .regular ⟨.polynomial 46,[10, 18],⟨areaIndex (2,3,5),true,(77141/100000)⟩⟩,
   .regular ⟨.polynomial 78,[55, 2, 21],⟨areaIndex (0,2,8),true,(404761/1000000)⟩⟩, .regular ⟨.polynomial 79,[56, 421, 9],⟨areaIndex (0,2,9),true,(41591/100000)⟩⟩,
   .regular ⟨.polynomial 92,[17, 49, 389],⟨areaIndex (0,3,9),true,(39981/100000)⟩⟩, .regular ⟨.polynomial 0,[17, 50, 387],⟨areaIndex (0,4,9),true,(21911/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(21911/50000)⟩, ⟨areaIndex (0,3,9),true,(39981/100000)⟩, ⟨areaIndex (0,2,9),true,(41591/100000)⟩,
   ⟨areaIndex (0,2,8),true,(404761/1000000)⟩, ⟨areaIndex (2,3,5),true,(77141/100000)⟩, ⟨areaIndex (0,2,3),true,(145227/200000)⟩,
   ⟨areaIndex (0,7,8),true,(27181/250000)⟩, ⟨areaIndex (3,4,7),true,(144291/1000000)⟩, ⟨areaIndex (4,5,8),false,(427013/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(223253/1000000)⟩, ⟨areaIndex (4,5,7),false,(369077/1000000)⟩, ⟨areaIndex (3,5,7),false,(43429/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[9, 416, 405],⟨areaIndex (1,2,3),true,(409253/1000000)⟩⟩, .regular ⟨.polynomial 80,[415, 14, 21],⟨areaIndex (1,4,5),true,(10639/20000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 49, 25],⟨areaIndex (1,5,8),true,(517467/1000000)⟩⟩, .regular ⟨.polynomial 49,[48, 403, 23],⟨areaIndex (2,4,5),true,(552227/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[404, 29, 27],⟨areaIndex (2,5,8),true,(83831/200000)⟩⟩, .regular ⟨.polynomial 51,[405, 17, 49],⟨areaIndex (2,5,9),true,(90559/200000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 397, 392],⟨areaIndex (3,7,9),true,(296561/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 395, 393],⟨areaIndex (4,7,9),true,(83333/250000)⟩⟩,
   .regular ⟨.polynomial 81,[7, 4, 35, 416, 324],⟨areaIndex (1,2,4),true,(373341/1000000)⟩⟩, .regular ⟨.polynomial 82,[8, 409, 36, 25, 325],⟨areaIndex (1,2,7),true,(4219/20000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 5, 37, 415, 326],⟨areaIndex (1,2,8),true,(115259/500000)⟩⟩, .regular ⟨.polynomial 12,[428, 416, 427, 15, 386],⟨areaIndex (3,5,8),true,(234061/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(234061/1000000)⟩, ⟨areaIndex (1,2,8),true,(115259/500000)⟩, ⟨areaIndex (1,2,7),true,(4219/20000)⟩,
   ⟨areaIndex (1,2,4),true,(373341/1000000)⟩, ⟨areaIndex (4,7,9),true,(83333/250000)⟩, ⟨areaIndex (3,7,9),true,(296561/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(90559/200000)⟩, ⟨areaIndex (2,5,8),true,(83831/200000)⟩, ⟨areaIndex (2,4,5),true,(552227/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(517467/1000000)⟩, ⟨areaIndex (1,4,5),true,(10639/20000)⟩, ⟨areaIndex (1,2,3),true,(409253/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 93,[450, 412, 439, 39, 36],⟨areaIndex (0,2,5),true,(63923/500000)⟩⟩, .regular ⟨.polynomial 56,[0, 409, 442, 17, 328],⟨areaIndex (0,3,5),true,(14499/125000)⟩⟩,
   .regular ⟨.polynomial 57,[443, 58, 441, 42, 24],⟨areaIndex (0,5,9),true,(1843/12500)⟩⟩, .regular ⟨.polynomial 83,[64, 415, 442, 31, 26],⟨areaIndex (0,2,7),true,(12749/100000)⟩⟩,
   .regular ⟨.polynomial 84,[418, 403, 11, 404, 24],⟨areaIndex (2,8,9),true,(111543/1000000)⟩⟩, .regular ⟨.polynomial 98,[8, 441, 431, 19, 7, 17, 398],⟨areaIndex (2,4,7),true,(234253/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[45, 442, 418, 58, 8, 3, 396],⟨areaIndex (1,5,7),true,(52441/250000)⟩⟩, .regular ⟨.polynomial 87,[3, 435, 25, 18, 22, 67, 403],⟨areaIndex (2,7,8),true,(173021/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[4, 56, 444, 19, 22, 68, 404],⟨areaIndex (2,7,9),true,(209213/1000000)⟩⟩, .regular ⟨.polynomial 21,[408, 439, 409, 438, 49, 437, 393],⟨areaIndex (4,5,8),true,(23837/100000)⟩⟩,
   .regular ⟨.polynomial 99,[449, 57, 446, 20, 7, 436, 405],⟨areaIndex (5,7,9),true,(10289/62500)⟩⟩, .regular ⟨.polynomial 25,[431, 20, 419, 12, 19, 439, 339],⟨areaIndex (1,4,8),true,(59859/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(59859/250000)⟩, ⟨areaIndex (5,7,9),true,(10289/62500)⟩, ⟨areaIndex (4,5,8),true,(23837/100000)⟩,
   ⟨areaIndex (2,7,9),true,(209213/1000000)⟩, ⟨areaIndex (2,7,8),true,(173021/1000000)⟩, ⟨areaIndex (1,5,7),true,(52441/250000)⟩,
   ⟨areaIndex (2,4,7),true,(234253/1000000)⟩, ⟨areaIndex (2,8,9),true,(111543/1000000)⟩, ⟨areaIndex (0,2,7),true,(12749/100000)⟩,
   ⟨areaIndex (0,5,9),true,(1843/12500)⟩, ⟨areaIndex (0,3,5),true,(14499/125000)⟩, ⟨areaIndex (0,2,5),true,(63923/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 94,[70, 11, 448, 51, 64, 424, 388],⟨areaIndex (0,1,7),true,(96893/500000)⟩⟩, .regular ⟨.polynomial 26,[18, 12, 449, 29, 26, 425, 389],⟨areaIndex (0,3,7),true,(221173/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 13, 450, 22, 26, 426, 390],⟨areaIndex (0,4,7),true,(202931/1000000)⟩⟩, .regular ⟨.polynomial 75,[445, 427, 34, 54, 441, 31, 342],⟨areaIndex (1,3,7),true,(217433/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[442, 23, 45, 55, 4, 428, 343],⟨areaIndex (1,7,8),true,(83717/500000)⟩⟩, .regular ⟨.polynomial 28,[443, 23, 21, 56, 64, 429, 344],⟨areaIndex (1,7,9),true,(77299/250000)⟩⟩,
   .regular ⟨.polynomial 100,[35, 417, 16, 13, 17, 421, 346],⟨areaIndex (0,8,9),true,(25457/250000)⟩⟩, .regular ⟨.polynomial 90,[22, 418, 29, 14, 58, 419, 346],⟨areaIndex (1,8,9),true,(91259/500000)⟩⟩,
   .regular ⟨.polynomial 91,[7, 6, 4],⟨areaIndex (0,1,3),true,(79049/125000)⟩⟩, .regular ⟨.polynomial 95,[8, 6, 447],⟨areaIndex (0,1,4),true,(489717/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[415, 458, 4],⟨areaIndex (0,1,7),false,(305767/1000000)⟩⟩, .regular ⟨.polynomial 66,[10, 459, 5],⟨areaIndex (0,1,9),true,(297991/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(297991/500000)⟩, ⟨areaIndex (0,1,7),false,(305767/1000000)⟩, ⟨areaIndex (0,1,4),true,(489717/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(79049/125000)⟩, ⟨areaIndex (1,8,9),true,(91259/500000)⟩, ⟨areaIndex (0,8,9),true,(25457/250000)⟩,
   ⟨areaIndex (1,7,9),true,(77299/250000)⟩, ⟨areaIndex (1,7,8),true,(83717/500000)⟩, ⟨areaIndex (1,3,7),true,(217433/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(202931/1000000)⟩, ⟨areaIndex (0,3,7),true,(221173/1000000)⟩, ⟨areaIndex (0,1,7),true,(96893/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 101,[20, 10, 52],⟨areaIndex (0,2,3),true,(728373/1000000)⟩⟩, .regular ⟨.polynomial 96,[21, 10, 19],⟨areaIndex (0,2,4),true,(282337/500000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 44, 18],⟨areaIndex (0,2,8),true,(81847/200000)⟩⟩, .regular ⟨.polynomial 34,[28, 455, 444],⟨areaIndex (1,2,3),true,(208259/500000)⟩⟩,
   .regular ⟨.polynomial 76,[456, 8, 431],⟨areaIndex (1,3,9),true,(184259/500000)⟩⟩, .regular ⟨.polynomial 102,[455, 22, 61],⟨areaIndex (1,4,5),true,(539241/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 10, 430],⟨areaIndex (1,4,9),true,(257477/500000)⟩⟩, .regular ⟨.polynomial 69,[24, 14, 66],⟨areaIndex (1,5,8),true,(531197/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[360, 411, 38],⟨areaIndex (3,5,9),false,(178037/250000)⟩⟩, .regular ⟨.polynomial 36,[445, 25, 68],⟨areaIndex (2,5,8),true,(21001/50000)⟩⟩,
   .regular ⟨.polynomial 37,[446, 25, 23],⟨areaIndex (2,5,9),true,(466837/1000000)⟩⟩, .regular ⟨.polynomial 38,[35, 438, 434],⟨areaIndex (3,5,9),true,(420061/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(420061/1000000)⟩, ⟨areaIndex (2,5,9),true,(466837/1000000)⟩, ⟨areaIndex (2,5,8),true,(21001/50000)⟩,
   ⟨areaIndex (3,5,9),false,(178037/250000)⟩, ⟨areaIndex (1,5,8),true,(531197/1000000)⟩, ⟨areaIndex (1,4,9),true,(257477/500000)⟩,
   ⟨areaIndex (1,4,5),true,(539241/1000000)⟩, ⟨areaIndex (1,3,9),true,(184259/500000)⟩, ⟨areaIndex (1,2,3),true,(208259/500000)⟩,
   ⟨areaIndex (0,2,8),true,(81847/200000)⟩, ⟨areaIndex (0,2,4),true,(282337/500000)⟩, ⟨areaIndex (0,2,3),true,(728373/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 39,[26, 436, 435],⟨areaIndex (4,5,9),true,(42437/100000)⟩⟩, .support 103 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [14, 71] ⟨areaIndex (0,1,2),false,(491451/1000000)⟩,
   .regular ⟨.polynomial 42,[10],⟨areaIndex (1,2,5),true,(208259/500000)⟩⟩, .regular ⟨.polynomial 43,[55],⟨areaIndex (3,4,5),false,(22859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[435, 466, 25, 27, 13, 41, 454],⟨areaIndex (2,7,8),true,(22401/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[434, 23, 477, 28, 491, 422],⟨areaIndex (1,5,7),false,(21519/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[435, 24, 478, 29, 483, 12, 5],⟨areaIndex (4,5,7),true,(242323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[436, 25, 479, 30, 69, 11, 442],⟨areaIndex (5,7,8),true,(78769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,2, true⟩,[434, 35, 480, 40, 6, 430],⟨areaIndex (1,2,7),false,(3739/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[435, 36, 481, 41, 43, 61, 9],⟨areaIndex (3,5,7),true,(4496/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[433, 463, 474, 47, 25, 21],⟨areaIndex (0,3,8),true,(8417/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[434, 464, 475, 48, 25, 21, 491],⟨areaIndex (0,4,8),true,(25173/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(25173/100000)⟩, ⟨areaIndex (0,3,8),true,(8417/40000)⟩, ⟨areaIndex (3,5,7),true,(4496/15625)⟩,
   ⟨areaIndex (1,2,7),false,(3739/10000)⟩, ⟨areaIndex (5,7,8),true,(78769/500000)⟩, ⟨areaIndex (4,5,7),true,(242323/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(21519/62500)⟩, ⟨areaIndex (2,7,8),true,(22401/125000)⟩, ⟨areaIndex (3,4,5),false,(22859/100000)⟩,
   ⟨areaIndex (1,2,5),true,(208259/500000)⟩, ⟨areaIndex (0,1,2),false,(491451/1000000)⟩, ⟨areaIndex (4,5,9),true,(42437/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[432, 451, 28, 476, 474, 67, 52],⟨areaIndex (4,7,8),true,(148881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[432, 6, 42, 475, 21, 469, 65],⟨areaIndex (2,3,7),true,(192689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[433, 7, 43, 476, 478, 456, 50],⟨areaIndex (3,7,8),true,(55319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[379, 5, 463, 1, 26, 50],⟨areaIndex (0,2,7),true,(25801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[380, 6, 464, 2, 380],⟨areaIndex (3,5,7),false,(214311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[381, 7, 465, 3, 380, 13],⟨areaIndex (4,5,7),false,(364163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[382, 54, 20, 471, 26, 15],⟨areaIndex (1,2,8),true,(29449/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[383, 55, 21, 472, 382, 15],⟨areaIndex (4,5,8),false,(419043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[433, 456, 51, 470, 55, 497, 53],⟨areaIndex (0,5,8),true,(27913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[365, 13, 16, 469, 477, 465, 463],⟨areaIndex (3,4,7),true,(14547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[25, 457, 461, 58, 44, 497, 494],⟨areaIndex (0,7,8),true,(54869/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 15],⟨areaIndex (2,3,5),true,(387513/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(387513/500000)⟩, ⟨areaIndex (0,7,8),true,(54869/500000)⟩, ⟨areaIndex (3,4,7),true,(14547/100000)⟩,
   ⟨areaIndex (0,5,8),true,(27913/250000)⟩, ⟨areaIndex (4,5,8),false,(419043/1000000)⟩, ⟨areaIndex (1,2,8),true,(29449/125000)⟩,
   ⟨areaIndex (4,5,7),false,(364163/1000000)⟩, ⟨areaIndex (3,5,7),false,(214311/500000)⟩, ⟨areaIndex (0,2,7),true,(25801/200000)⟩,
   ⟨areaIndex (3,7,8),true,(55319/500000)⟩, ⟨areaIndex (2,3,7),true,(192689/500000)⟩, ⟨areaIndex (4,7,8),true,(148881/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 104,[8, 45, 54],⟨areaIndex (0,2,4),true,(566189/1000000)⟩⟩, .regular ⟨.polynomial 78,[9, 2, 20],⟨areaIndex (0,2,8),true,(417951/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[10, 498, 53],⟨areaIndex (0,2,9),true,(215609/500000)⟩⟩, .regular ⟨.polynomial 92,[16, 44, 466],⟨areaIndex (0,3,9),true,(405253/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 45, 464],⟨areaIndex (0,4,9),true,(223279/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 493, 482],⟨areaIndex (1,2,3),true,(52699/125000)⟩⟩,
   .regular ⟨.polynomial 80,[492, 59, 23],⟨areaIndex (1,4,5),true,(545087/1000000)⟩⟩, .regular ⟨.polynomial 72,[60, 50, 23],⟨areaIndex (1,5,8),true,(33421/62500)⟩⟩,
   .regular ⟨.polynomial 49,[62, 480, 25],⟨areaIndex (2,4,5),true,(71197/125000)⟩⟩, .regular ⟨.polynomial 50,[481, 28, 25],⟨areaIndex (2,5,8),true,(214873/500000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 473, 468],⟨areaIndex (3,7,9),true,(148319/500000)⟩⟩, .regular ⟨.polynomial 53,[22, 471, 469],⟨areaIndex (4,7,9),true,(334881/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(334881/1000000)⟩, ⟨areaIndex (3,7,9),true,(148319/500000)⟩, ⟨areaIndex (2,5,8),true,(214873/500000)⟩,
   ⟨areaIndex (2,4,5),true,(71197/125000)⟩, ⟨areaIndex (1,5,8),true,(33421/62500)⟩, ⟨areaIndex (1,4,5),true,(545087/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52699/125000)⟩, ⟨areaIndex (0,4,9),true,(223279/500000)⟩, ⟨areaIndex (0,3,9),true,(405253/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(215609/500000)⟩, ⟨areaIndex (0,2,8),true,(417951/1000000)⟩, ⟨areaIndex (0,2,4),true,(566189/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 81,[6, 3, 33, 492, 400],⟨areaIndex (1,2,4),true,(196437/500000)⟩⟩, .regular ⟨.polynomial 82,[7, 485, 34, 23, 401],⟨areaIndex (1,2,7),true,(220203/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 4, 35, 491, 402],⟨areaIndex (1,2,8),true,(121231/500000)⟩⟩, .regular ⟨.polynomial 12,[504, 492, 503, 15, 462],⟨areaIndex (3,5,8),true,(11731/50000)⟩⟩,
   .regular ⟨.polynomial 93,[526, 488, 515, 37, 34],⟨areaIndex (0,2,5),true,(1101/8000)⟩⟩, .regular ⟨.polynomial 56,[0, 485, 518, 17, 404],⟨areaIndex (0,3,5),true,(2943/25000)⟩⟩,
   .regular ⟨.polynomial 57,[519, 67, 517, 41, 24],⟨areaIndex (0,5,9),true,(150417/1000000)⟩⟩, .regular ⟨.polynomial 83,[65, 491, 518, 29, 26],⟨areaIndex (0,2,7),true,(65803/500000)⟩⟩,
   .regular ⟨.polynomial 84,[494, 479, 10, 480, 24],⟨areaIndex (2,8,9),true,(23203/200000)⟩⟩, .regular ⟨.polynomial 98,[8, 517, 507, 18, 7, 16, 474],⟨areaIndex (2,4,7),true,(247151/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[43, 518, 494, 58, 8, 3, 472],⟨areaIndex (1,5,7),true,(219229/1000000)⟩⟩, .regular ⟨.polynomial 87,[3, 511, 24, 17, 21, 67, 479],⟨areaIndex (2,7,8),true,(90591/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(90591/500000)⟩, ⟨areaIndex (1,5,7),true,(219229/1000000)⟩, ⟨areaIndex (2,4,7),true,(247151/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(23203/200000)⟩, ⟨areaIndex (0,2,7),true,(65803/500000)⟩, ⟨areaIndex (0,5,9),true,(150417/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(2943/25000)⟩, ⟨areaIndex (0,2,5),true,(1101/8000)⟩, ⟨areaIndex (3,5,8),true,(11731/50000)⟩,
   ⟨areaIndex (1,2,8),true,(121231/500000)⟩, ⟨areaIndex (1,2,7),true,(220203/1000000)⟩, ⟨areaIndex (1,2,4),true,(196437/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 88,[4, 55, 520, 18, 21, 68, 480],⟨areaIndex (2,7,9),true,(220101/1000000)⟩⟩, .regular ⟨.polynomial 21,[484, 515, 485, 514, 48, 513, 469],⟨areaIndex (4,5,8),true,(238371/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[525, 55, 522, 19, 7, 512, 481],⟨areaIndex (5,7,9),true,(169317/1000000)⟩⟩, .regular ⟨.polynomial 25,[507, 19, 495, 12, 18, 515, 415],⟨areaIndex (1,4,8),true,(247751/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[70, 11, 524, 49, 64, 500, 464],⟨areaIndex (0,1,7),true,(205927/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 12, 525, 29, 25, 501, 465],⟨areaIndex (0,3,7),true,(113413/500000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 13, 526, 21, 25, 502, 466],⟨areaIndex (0,4,7),true,(211761/1000000)⟩⟩, .regular ⟨.polynomial 75,[521, 503, 33, 52, 517, 31, 418],⟨areaIndex (1,3,7),true,(110577/500000)⟩⟩,
   .regular ⟨.polynomial 62,[518, 22, 43, 53, 4, 504, 419],⟨areaIndex (1,7,8),true,(43349/250000)⟩⟩, .regular ⟨.polynomial 28,[519, 58, 21, 54, 62, 505, 420],⟨areaIndex (1,7,9),true,(320097/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[33, 493, 535, 13, 17, 494, 421],⟨areaIndex (0,8,9),true,(105747/1000000)⟩⟩, .regular ⟨.polynomial 90,[22, 494, 28, 14, 56, 495, 422],⟨areaIndex (1,8,9),true,(19211/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(19211/100000)⟩, ⟨areaIndex (0,8,9),true,(105747/1000000)⟩, ⟨areaIndex (1,7,9),true,(320097/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(43349/250000)⟩, ⟨areaIndex (1,3,7),true,(110577/500000)⟩, ⟨areaIndex (0,4,7),true,(211761/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(113413/500000)⟩, ⟨areaIndex (0,1,7),true,(205927/1000000)⟩, ⟨areaIndex (1,4,8),true,(247751/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(169317/1000000)⟩, ⟨areaIndex (4,5,8),true,(238371/1000000)⟩, ⟨areaIndex (2,7,9),true,(220101/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 91,[7, 6, 4],⟨areaIndex (0,1,3),true,(653907/1000000)⟩⟩, .regular ⟨.polynomial 95,[8, 6, 523],⟨areaIndex (0,1,4),true,(15959/31250)⟩⟩,
   .regular ⟨.polynomial 66,[491, 534, 4],⟨areaIndex (0,1,7),false,(147433/500000)⟩⟩, .regular ⟨.polynomial 66,[10, 535, 5],⟨areaIndex (0,1,9),true,(38689/62500)⟩⟩,
   .regular ⟨.polynomial 101,[20, 10, 50],⟨areaIndex (0,2,3),true,(74381/100000)⟩⟩, .regular ⟨.polynomial 96,[21, 10, 19],⟨areaIndex (0,2,4),true,(295259/500000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 43, 18],⟨areaIndex (0,2,8),true,(211263/500000)⟩⟩, .regular ⟨.polynomial 34,[28, 531, 520],⟨areaIndex (1,2,3),true,(214231/500000)⟩⟩,
   .regular ⟨.polynomial 76,[532, 8, 507],⟨areaIndex (1,3,9),true,(37811/100000)⟩⟩, .regular ⟨.polynomial 102,[531, 22, 62],⟨areaIndex (1,4,5),true,(69319/125000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 10, 506],⟨areaIndex (1,4,9),true,(532861/1000000)⟩⟩, .regular ⟨.polynomial 69,[24, 14, 63],⟨areaIndex (1,5,8),true,(550163/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(550163/1000000)⟩, ⟨areaIndex (1,4,9),true,(532861/1000000)⟩, ⟨areaIndex (1,4,5),true,(69319/125000)⟩,
   ⟨areaIndex (1,3,9),true,(37811/100000)⟩, ⟨areaIndex (1,2,3),true,(214231/500000)⟩, ⟨areaIndex (0,2,8),true,(211263/500000)⟩,
   ⟨areaIndex (0,2,4),true,(295259/500000)⟩, ⟨areaIndex (0,2,3),true,(74381/100000)⟩, ⟨areaIndex (0,1,9),true,(38689/62500)⟩,
   ⟨areaIndex (0,1,7),false,(147433/500000)⟩, ⟨areaIndex (0,1,4),true,(15959/31250)⟩, ⟨areaIndex (0,1,3),true,(653907/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 97,[436, 487, 73],⟨areaIndex (3,5,9),false,(349053/500000)⟩⟩, .regular ⟨.polynomial 70,[27, 521, 66],⟨areaIndex (2,4,5),true,(291237/500000)⟩⟩,
   .regular ⟨.polynomial 36,[522, 26, 66],⟨areaIndex (2,5,8),true,(10793/25000)⟩⟩, .regular ⟨.polynomial 38,[35, 514, 510],⟨areaIndex (3,5,9),true,(21031/50000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 512, 511],⟨areaIndex (4,5,9),true,(424371/1000000)⟩⟩, .support 103 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [14, 68] ⟨areaIndex (0,1,2),false,(232359/500000)⟩,
   .regular ⟨.polynomial 42,[10],⟨areaIndex (1,2,5),true,(214231/500000)⟩⟩, .regular ⟨.polynomial 43,[55],⟨areaIndex (3,4,5),false,(112487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[511, 542, 25, 27, 15, 12, 536],⟨areaIndex (2,3,7),true,(391621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[512, 543, 26, 28, 14, 42, 531],⟨areaIndex (2,7,8),true,(93349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[511, 24, 554, 29, 568, 499],⟨areaIndex (1,5,7),false,(329149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[512, 25, 555, 30, 560, 13, 6],⟨areaIndex (4,5,7),true,(250017/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(250017/1000000)⟩, ⟨areaIndex (1,5,7),false,(329149/1000000)⟩, ⟨areaIndex (2,7,8),true,(93349/500000)⟩,
   ⟨areaIndex (2,3,7),true,(391621/1000000)⟩, ⟨areaIndex (3,4,5),false,(112487/500000)⟩, ⟨areaIndex (1,2,5),true,(214231/500000)⟩,
   ⟨areaIndex (0,1,2),false,(232359/500000)⟩, ⟨areaIndex (4,5,9),true,(424371/1000000)⟩, ⟨areaIndex (3,5,9),true,(21031/50000)⟩,
   ⟨areaIndex (2,5,8),true,(10793/25000)⟩, ⟨areaIndex (2,4,5),true,(291237/500000)⟩, ⟨areaIndex (3,5,9),false,(349053/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[513, 26, 556, 31, 63, 12, 519],⟨areaIndex (5,7,8),true,(161487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,2, true⟩,[511, 36, 557, 41, 7, 507],⟨areaIndex (1,2,7),false,(71251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[512, 37, 558, 42, 44, 62, 10],⟨areaIndex (3,5,7),true,(58333/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[510, 540, 551, 48, 26, 22],⟨areaIndex (0,3,8),true,(216139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[511, 541, 552, 49, 26, 22, 568],⟨areaIndex (0,4,8),true,(258969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[512, 542, 553, 50, 19, 15, 533],⟨areaIndex (4,5,8),true,(3751/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[510, 529, 30, 554, 552, 68, 54],⟨areaIndex (4,7,8),true,(94/625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[510, 7, 44, 553, 555, 533, 51],⟨areaIndex (3,7,8),true,(27677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[510, 528, 32, 40, 13, 455, 504],⟨areaIndex (2,5,8),false,(279197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[457, 6, 541, 12, 28, 52],⟨areaIndex (0,2,7),true,(13569/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[458, 7, 542, 13, 457, 14],⟨areaIndex (4,5,7),false,(358829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[459, 55, 20, 548, 27, 16],⟨areaIndex (1,2,8),true,(123937/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(123937/500000)⟩, ⟨areaIndex (4,5,7),false,(358829/1000000)⟩, ⟨areaIndex (0,2,7),true,(13569/100000)⟩,
   ⟨areaIndex (2,5,8),false,(279197/500000)⟩, ⟨areaIndex (3,7,8),true,(27677/250000)⟩, ⟨areaIndex (4,7,8),true,(94/625)⟩,
   ⟨areaIndex (4,5,8),true,(3751/15625)⟩, ⟨areaIndex (0,4,8),true,(258969/1000000)⟩, ⟨areaIndex (0,3,8),true,(216139/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(58333/200000)⟩, ⟨areaIndex (1,2,7),false,(71251/200000)⟩, ⟨areaIndex (5,7,8),true,(161487/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[460, 56, 21, 549, 459, 16],⟨areaIndex (4,5,8),false,(41097/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[460, 13, 545, 51, 18, 27],⟨areaIndex (1,5,7),true,(44021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[511, 534, 53, 548, 57, 575, 55],⟨areaIndex (0,5,8),true,(114317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 14, 17, 547, 555, 543, 541],⟨areaIndex (3,4,7),true,(146791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[27, 535, 539, 60, 46, 575, 572],⟨areaIndex (0,7,8),true,(110827/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 16],⟨areaIndex (2,3,5),true,(155809/200000)⟩⟩,
   .regular ⟨.polynomial 106,[8, 48, 21],⟨areaIndex (0,2,3),true,(754137/1000000)⟩⟩, .regular ⟨.polynomial 104,[9, 48, 57],⟨areaIndex (0,2,4),true,(297301/500000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 3, 22],⟨areaIndex (0,2,8),true,(86643/200000)⟩⟩, .regular ⟨.polynomial 79,[11, 577, 56],⟨areaIndex (0,2,9),true,(448791/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[18, 47, 545],⟨areaIndex (0,3,9),true,(207443/500000)⟩⟩, .regular ⟨.polynomial 0,[18, 48, 543],⟨areaIndex (0,4,9),true,(114429/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(114429/250000)⟩, ⟨areaIndex (0,3,9),true,(207443/500000)⟩, ⟨areaIndex (0,2,9),true,(448791/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(86643/200000)⟩, ⟨areaIndex (0,2,4),true,(297301/500000)⟩, ⟨areaIndex (0,2,3),true,(754137/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(155809/200000)⟩, ⟨areaIndex (0,7,8),true,(110827/1000000)⟩, ⟨areaIndex (3,4,7),true,(146791/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(114317/1000000)⟩, ⟨areaIndex (1,5,7),true,(44021/200000)⟩, ⟨areaIndex (4,5,8),false,(41097/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 48,[12, 572, 561],⟨areaIndex (1,2,3),true,(216937/500000)⟩⟩, .regular ⟨.polynomial 80,[571, 11, 25],⟨areaIndex (1,4,5),true,(281561/500000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 53, 25],⟨areaIndex (1,5,8),true,(138747/250000)⟩⟩, .regular ⟨.polynomial 49,[65, 559, 27],⟨areaIndex (2,4,5),true,(73771/125000)⟩⟩,
   .regular ⟨.polynomial 50,[560, 30, 27],⟨areaIndex (2,5,8),true,(88237/200000)⟩⟩, .regular ⟨.polynomial 52,[21, 552, 547],⟨areaIndex (3,7,9),true,(74177/250000)⟩⟩,
   .regular ⟨.polynomial 3,[24, 550, 549],⟨areaIndex (4,5,9),true,(26629/62500)⟩⟩, .regular ⟨.polynomial 53,[24, 551, 549],⟨areaIndex (4,7,9),true,(841/2500)⟩⟩,
   .regular ⟨.polynomial 9,[13, 564, 75, 35, 480],⟨areaIndex (0,2,7),true,(136749/1000000)⟩⟩, .regular ⟨.polynomial 81,[8, 5, 38, 573, 481],⟨areaIndex (1,2,4),true,(414111/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[9, 566, 39, 37, 482],⟨areaIndex (1,2,7),true,(229487/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 6, 40, 572, 483],⟨areaIndex (1,2,8),true,(127489/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(127489/500000)⟩, ⟨areaIndex (1,2,7),true,(229487/1000000)⟩, ⟨areaIndex (1,2,4),true,(414111/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(136749/1000000)⟩, ⟨areaIndex (4,7,9),true,(841/2500)⟩, ⟨areaIndex (4,5,9),true,(26629/62500)⟩,
   ⟨areaIndex (3,7,9),true,(74177/250000)⟩, ⟨areaIndex (2,5,8),true,(88237/200000)⟩, ⟨areaIndex (2,4,5),true,(73771/125000)⟩,
   ⟨areaIndex (1,5,8),true,(138747/250000)⟩, ⟨areaIndex (1,4,5),true,(281561/500000)⟩, ⟨areaIndex (1,2,3),true,(216937/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 12,[585, 573, 584, 18, 543],⟨areaIndex (3,5,8),true,(117621/500000)⟩⟩, .regular ⟨.polynomial 93,[607, 569, 596, 42, 38],⟨areaIndex (0,2,5),true,(147337/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 566, 599, 20, 485],⟨areaIndex (0,3,5),true,(119491/1000000)⟩⟩, .regular ⟨.polynomial 57,[600, 72, 598, 8, 28],⟨areaIndex (0,5,9),true,(38577/250000)⟩⟩,
   .regular ⟨.polynomial 84,[574, 559, 11, 560, 27],⟨areaIndex (2,8,9),true,(60441/500000)⟩⟩, .regular ⟨.polynomial 98,[7, 597, 587, 19, 6, 17, 554],⟨areaIndex (2,4,7),true,(130861/500000)⟩⟩,
   .regular ⟨.polynomial 86,[47, 598, 574, 62, 7, 2, 552],⟨areaIndex (1,5,7),true,(28597/125000)⟩⟩, .regular ⟨.polynomial 18,[25, 599, 575, 20, 46, 3, 553],⟨areaIndex (3,5,7),true,(73831/250000)⟩⟩,
   .regular ⟨.polynomial 87,[11, 592, 27, 19, 23, 72, 560],⟨areaIndex (2,7,8),true,(189951/1000000)⟩⟩, .regular ⟨.polynomial 88,[12, 60, 601, 20, 23, 73, 561],⟨areaIndex (2,7,9),true,(58009/250000)⟩⟩,
   .regular ⟨.polynomial 99,[605, 59, 602, 20, 6, 592, 561],⟨areaIndex (5,7,9),true,(174889/1000000)⟩⟩, .regular ⟨.polynomial 25,[587, 20, 575, 11, 19, 595, 495],⟨areaIndex (1,4,8),true,(8043/31250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(8043/31250)⟩, ⟨areaIndex (5,7,9),true,(174889/1000000)⟩, ⟨areaIndex (2,7,9),true,(58009/250000)⟩,
   ⟨areaIndex (2,7,8),true,(189951/1000000)⟩, ⟨areaIndex (3,5,7),true,(73831/250000)⟩, ⟨areaIndex (1,5,7),true,(28597/125000)⟩,
   ⟨areaIndex (2,4,7),true,(130861/500000)⟩, ⟨areaIndex (2,8,9),true,(60441/500000)⟩, ⟨areaIndex (0,5,9),true,(38577/250000)⟩,
   ⟨areaIndex (0,3,5),true,(119491/1000000)⟩, ⟨areaIndex (0,2,5),true,(147337/1000000)⟩, ⟨areaIndex (3,5,8),true,(117621/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 94,[74, 10, 604, 53, 68, 580, 544],⟨areaIndex (0,1,7),true,(21777/100000)⟩⟩, .regular ⟨.polynomial 94,[75, 11, 605, 54, 69, 581, 70],⟨areaIndex (2,5,9),true,(245159/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 12, 606, 32, 27, 582, 546],⟨areaIndex (0,3,7),true,(116547/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 13, 607, 23, 27, 583, 547],⟨areaIndex (0,4,7),true,(55361/250000)⟩⟩,
   .regular ⟨.polynomial 75,[602, 584, 36, 57, 598, 34, 499],⟨areaIndex (1,3,7),true,(56217/250000)⟩⟩, .regular ⟨.polynomial 62,[599, 24, 46, 58, 5, 585, 500],⟨areaIndex (1,7,8),true,(89741/500000)⟩⟩,
   .regular ⟨.polynomial 28,[600, 4, 22, 59, 67, 586, 501],⟨areaIndex (1,7,9),true,(165943/500000)⟩⟩, .regular ⟨.polynomial 105,[35, 574, 616, 14, 17, 575, 502],⟨areaIndex (0,8,9),true,(111293/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[22, 575, 30, 15, 61, 576, 503],⟨areaIndex (1,8,9),true,(203093/1000000)⟩⟩, .regular ⟨.polynomial 91,[8, 6, 4],⟨areaIndex (0,1,3),true,(168933/250000)⟩⟩,
   .regular ⟨.polynomial 95,[9, 6, 604],⟨areaIndex (0,1,4),true,(266107/500000)⟩⟩, .regular ⟨.polynomial 66,[572, 615, 4],⟨areaIndex (0,1,7),false,(283077/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(283077/1000000)⟩, ⟨areaIndex (0,1,4),true,(266107/500000)⟩, ⟨areaIndex (0,1,3),true,(168933/250000)⟩,
   ⟨areaIndex (1,8,9),true,(203093/1000000)⟩, ⟨areaIndex (0,8,9),true,(111293/1000000)⟩, ⟨areaIndex (1,7,9),true,(165943/500000)⟩,
   ⟨areaIndex (1,7,8),true,(89741/500000)⟩, ⟨areaIndex (1,3,7),true,(56217/250000)⟩, ⟨areaIndex (0,4,7),true,(55361/250000)⟩,
   ⟨areaIndex (0,3,7),true,(116547/500000)⟩, ⟨areaIndex (2,5,9),true,(245159/500000)⟩, ⟨areaIndex (0,1,7),true,(21777/100000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 66,[11, 616, 5],⟨areaIndex (0,1,9),true,(20083/31250)⟩⟩, .regular ⟨.polynomial 66,[12, 574, 617],⟨areaIndex (1,7,9),false,(397193/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[29, 11, 65],⟨areaIndex (0,2,3),true,(95183/125000)⟩⟩, .regular ⟨.polynomial 96,[30, 11, 21],⟨areaIndex (0,2,4),true,(123983/200000)⟩⟩,
   .regular ⟨.polynomial 67,[31, 47, 19],⟨areaIndex (0,2,8),true,(437527/1000000)⟩⟩, .regular ⟨.polynomial 34,[29, 613, 602],⟨areaIndex (1,2,3),true,(220489/500000)⟩⟩,
   .regular ⟨.polynomial 107,[64, 67, 598],⟨areaIndex (1,2,5),false,(148101/250000)⟩⟩, .regular ⟨.polynomial 108,[14, 24, 23],⟨areaIndex (1,3,5),true,(93621/125000)⟩⟩,
   .regular ⟨.polynomial 102,[614, 25, 68],⟨areaIndex (1,4,5),true,(571793/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 12, 589],⟨areaIndex (1,4,9),true,(553469/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[27, 16, 69],⟨areaIndex (1,5,8),true,(113949/200000)⟩⟩, .regular ⟨.polynomial 109,[74, 603, 27],⟨areaIndex (2,3,5),true,(155989/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(155989/200000)⟩, ⟨areaIndex (1,5,8),true,(113949/200000)⟩, ⟨areaIndex (1,4,9),true,(553469/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(571793/1000000)⟩, ⟨areaIndex (1,3,5),true,(93621/125000)⟩, ⟨areaIndex (1,2,5),false,(148101/250000)⟩,
   ⟨areaIndex (1,2,3),true,(220489/500000)⟩, ⟨areaIndex (0,2,8),true,(437527/1000000)⟩, ⟨areaIndex (0,2,4),true,(123983/200000)⟩,
   ⟨areaIndex (0,2,3),true,(95183/125000)⟩, ⟨areaIndex (1,7,9),false,(397193/1000000)⟩, ⟨areaIndex (0,1,9),true,(20083/31250)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 97,[520, 571, 22],⟨areaIndex (3,5,9),false,(5397/8000)⟩⟩, .regular ⟨.polynomial 70,[31, 605, 73],⟨areaIndex (2,4,5),true,(604739/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[606, 29, 73],⟨areaIndex (2,5,8),true,(222219/500000)⟩⟩, .regular ⟨.polynomial 38,[38, 598, 594],⟨areaIndex (3,5,9),true,(210621/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10],⟨areaIndex (1,2,5),true,(220489/500000)⟩⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (1,2,3),false,(148101/250000)⟩⟩,
   .regular ⟨.polynomial 43,[6],⟨areaIndex (3,4,5),false,(44011/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[594, 625, 27, 30, 16, 13, 619],⟨areaIndex (2,3,7),true,(100109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[595, 626, 28, 31, 15, 44, 614],⟨areaIndex (2,7,8),true,(195141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[594, 26, 637, 32, 651, 582],⟨areaIndex (1,5,7),false,(7819/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[595, 27, 638, 33, 643, 13, 51],⟨areaIndex (4,5,7),true,(129173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[596, 28, 639, 34, 68, 12, 602],⟨areaIndex (5,7,8),true,(165619/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(165619/1000000)⟩, ⟨areaIndex (4,5,7),true,(129173/500000)⟩, ⟨areaIndex (1,5,7),false,(7819/25000)⟩,
   ⟨areaIndex (2,7,8),true,(195141/1000000)⟩, ⟨areaIndex (2,3,7),true,(100109/250000)⟩, ⟨areaIndex (3,4,5),false,(44011/200000)⟩,
   ⟨areaIndex (1,2,3),false,(148101/250000)⟩, ⟨areaIndex (1,2,5),true,(220489/500000)⟩, ⟨areaIndex (3,5,9),true,(210621/500000)⟩,
   ⟨areaIndex (2,5,8),true,(222219/500000)⟩, ⟨areaIndex (2,4,5),true,(604739/1000000)⟩, ⟨areaIndex (3,5,9),false,(5397/8000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[594, 38, 640, 51, 45, 12, 8],⟨areaIndex (3,5,7),true,(296353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[7, 622, 633, 49, 27, 22],⟨areaIndex (0,3,8),true,(225621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[8, 623, 634, 50, 27, 22, 650],⟨areaIndex (0,4,8),true,(67237/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[9, 624, 635, 51, 10, 535],⟨areaIndex (2,5,8),false,(552997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[10, 625, 636, 52, 20, 16],⟨areaIndex (3,5,8),true,(12001/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[11, 626, 637, 53, 20, 15, 617],⟨areaIndex (4,5,8),true,(248501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[594, 613, 33, 638, 636, 74, 58],⟨areaIndex (4,7,8),true,(76069/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[594, 8, 48, 637, 639, 617, 2],⟨areaIndex (3,7,8),true,(111383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[540, 7, 624, 12, 29, 54],⟨areaIndex (0,2,7),true,(229/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[541, 8, 625, 13, 540, 14],⟨areaIndex (4,5,7),false,(175659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[542, 5, 19, 631, 28, 17],⟨areaIndex (1,2,8),true,(261299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[543, 6, 20, 632, 542, 16],⟨areaIndex (4,5,8),false,(80321/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(80321/200000)⟩, ⟨areaIndex (1,2,8),true,(261299/1000000)⟩, ⟨areaIndex (4,5,7),false,(175659/500000)⟩,
   ⟨areaIndex (0,2,7),true,(229/1600)⟩, ⟨areaIndex (3,7,8),true,(111383/1000000)⟩, ⟨areaIndex (4,7,8),true,(76069/500000)⟩,
   ⟨areaIndex (4,5,8),true,(248501/1000000)⟩, ⟨areaIndex (3,5,8),true,(12001/50000)⟩, ⟨areaIndex (2,5,8),false,(552997/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(67237/250000)⟩, ⟨areaIndex (0,3,8),true,(225621/1000000)⟩, ⟨areaIndex (3,5,7),true,(296353/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[543, 13, 628, 54, 19, 27],⟨areaIndex (1,5,7),true,(231763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[594, 617, 56, 631, 59, 658, 57],⟨areaIndex (0,5,8),true,(117159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[10, 14, 17, 630, 638, 626, 624],⟨areaIndex (3,4,7),true,(29741/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[26, 618, 622, 10, 48, 658, 655],⟨areaIndex (0,7,8),true,(14039/125000)⟩⟩,
   .regular ⟨.polynomial 106,[7, 49, 20],⟨areaIndex (0,2,3),true,(155331/200000)⟩⟩, .regular ⟨.polynomial 104,[8, 49, 59],⟨areaIndex (0,2,4),true,(626291/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[9, 2, 21],⟨areaIndex (0,2,8),true,(225289/500000)⟩⟩, .regular ⟨.polynomial 79,[10, 659, 57],⟨areaIndex (0,2,9),true,(468161/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[614, 11, 660],⟨areaIndex (2,7,9),false,(344477/1000000)⟩⟩, .regular ⟨.polynomial 92,[19, 49, 628],⟨areaIndex (0,3,9),true,(214957/500000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 50, 626],⟨areaIndex (0,4,9),true,(473241/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 655, 644],⟨areaIndex (1,2,3),true,(447299/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(447299/1000000)⟩, ⟨areaIndex (0,4,9),true,(473241/1000000)⟩, ⟨areaIndex (0,3,9),true,(214957/500000)⟩,
   ⟨areaIndex (2,7,9),false,(344477/1000000)⟩, ⟨areaIndex (0,2,9),true,(468161/1000000)⟩, ⟨areaIndex (0,2,8),true,(225289/500000)⟩,
   ⟨areaIndex (0,2,4),true,(626291/1000000)⟩, ⟨areaIndex (0,2,3),true,(155331/200000)⟩, ⟨areaIndex (0,7,8),true,(14039/125000)⟩,
   ⟨areaIndex (3,4,7),true,(29741/200000)⟩, ⟨areaIndex (0,5,8),true,(117159/1000000)⟩, ⟨areaIndex (1,5,7),true,(231763/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 80,[654, 11, 25],⟨areaIndex (1,4,5),true,(583109/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 55, 25],⟨areaIndex (1,5,8),true,(18027/31250)⟩⟩,
   .regular ⟨.polynomial 110,[30, 642, 25],⟨areaIndex (2,3,5),true,(789789/1000000)⟩⟩, .regular ⟨.polynomial 49,[69, 643, 28],⟨areaIndex (2,4,5),true,(153267/250000)⟩⟩,
   .regular ⟨.polynomial 50,[644, 31, 28],⟨areaIndex (2,5,8),true,(1418/3125)⟩⟩, .regular ⟨.polynomial 52,[21, 636, 631],⟨areaIndex (3,7,9),true,(297383/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[24, 634, 633],⟨areaIndex (4,5,9),true,(434501/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 635, 633],⟨areaIndex (4,7,9),true,(169069/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 648, 78, 36, 564],⟨areaIndex (0,2,7),true,(144683/1000000)⟩⟩, .regular ⟨.polynomial 81,[9, 5, 40, 657, 565],⟨areaIndex (1,2,4),true,(43799/100000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 650, 41, 38, 566],⟨areaIndex (1,2,7),true,(240553/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 6, 42, 656, 567],⟨areaIndex (1,2,8),true,(268993/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(268993/1000000)⟩, ⟨areaIndex (1,2,7),true,(240553/1000000)⟩, ⟨areaIndex (1,2,4),true,(43799/100000)⟩,
   ⟨areaIndex (0,2,7),true,(144683/1000000)⟩, ⟨areaIndex (4,7,9),true,(169069/500000)⟩, ⟨areaIndex (4,5,9),true,(434501/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(297383/1000000)⟩, ⟨areaIndex (2,5,8),true,(1418/3125)⟩, ⟨areaIndex (2,4,5),true,(153267/250000)⟩,
   ⟨areaIndex (2,3,5),true,(789789/1000000)⟩, ⟨areaIndex (1,5,8),true,(18027/31250)⟩, ⟨areaIndex (1,4,5),true,(583109/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 93,[690, 652, 679, 43, 38],⟨areaIndex (0,2,5),true,(158779/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 649, 682, 10, 568],⟨areaIndex (0,3,5),true,(122353/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[683, 75, 681, 7, 28],⟨areaIndex (0,5,9),true,(40329/250000)⟩⟩, .regular ⟨.polynomial 111,[46, 40, 14, 655, 570],⟨areaIndex (1,5,7),true,(233223/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[683, 69, 680, 0, 64],⟨areaIndex (5,7,9),true,(23207/125000)⟩⟩, .regular ⟨.polynomial 84,[659, 644, 12, 645, 29],⟨areaIndex (2,8,9),true,(126613/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[8, 682, 672, 22, 7, 19, 639],⟨areaIndex (2,4,7),true,(279833/1000000)⟩⟩, .regular ⟨.polynomial 86,[50, 683, 659, 66, 8, 4, 637],⟨areaIndex (1,5,7),true,(240411/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 684, 660, 22, 48, 5, 638],⟨areaIndex (3,5,7),true,(76657/250000)⟩⟩, .regular ⟨.polynomial 87,[12, 677, 29, 21, 26, 76, 645],⟨areaIndex (2,7,8),true,(200143/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[670, 20, 658, 10, 18, 678, 578],⟨areaIndex (1,4,8),true,(26789/100000)⟩⟩, .regular ⟨.polynomial 94,[76, 10, 687, 54, 70, 663, 627],⟨areaIndex (0,1,7),true,(23117/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(23117/100000)⟩, ⟨areaIndex (1,4,8),true,(26789/100000)⟩, ⟨areaIndex (2,7,8),true,(200143/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(76657/250000)⟩, ⟨areaIndex (1,5,7),true,(240411/1000000)⟩, ⟨areaIndex (2,4,7),true,(279833/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(126613/1000000)⟩, ⟨areaIndex (5,7,9),true,(23207/125000)⟩, ⟨areaIndex (1,5,7),true,(233223/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(40329/250000)⟩, ⟨areaIndex (0,3,5),true,(122353/1000000)⟩, ⟨areaIndex (0,2,5),true,(158779/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 94,[77, 11, 688, 55, 71, 664, 72],⟨areaIndex (2,5,9),true,(108433/200000)⟩⟩, .regular ⟨.polynomial 94,[73, 629, 689, 56, 72, 665, 78],⟨areaIndex (0,2,5),false,(262613/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 13, 690, 23, 28, 666, 630],⟨areaIndex (0,3,7),true,(241979/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 14, 691, 23, 28, 667, 631],⟨areaIndex (0,4,7),true,(2913/12500)⟩⟩,
   .regular ⟨.polynomial 75,[686, 668, 37, 59, 682, 25, 583],⟨areaIndex (1,3,7),true,(57493/250000)⟩⟩, .regular ⟨.polynomial 62,[683, 24, 46, 60, 6, 669, 584],⟨areaIndex (1,7,8),true,(93067/500000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 585, 684, 5, 68, 670, 61],⟨areaIndex (4,7,9),false,(104587/250000)⟩⟩, .regular ⟨.polynomial 28,[77, 586, 685, 6, 69, 671, 23],⟨areaIndex (1,2,5),false,(545583/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[686, 7, 24, 63, 70, 672, 587],⟨areaIndex (1,7,9),true,(69627/200000)⟩⟩, .regular ⟨.polynomial 113,[673, 664, 16, 678, 8, 49, 36],⟨areaIndex (3,5,8),true,(250533/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[10, 27, 1, 703, 698, 33, 655],⟨areaIndex (4,5,7),true,(264207/1000000)⟩⟩, .regular ⟨.polynomial 105,[41, 662, 704, 17, 22, 663, 590],⟨areaIndex (0,8,9),true,(23519/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(23519/200000)⟩, ⟨areaIndex (4,5,7),true,(264207/1000000)⟩, ⟨areaIndex (3,5,8),true,(250533/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(69627/200000)⟩, ⟨areaIndex (1,2,5),false,(545583/1000000)⟩, ⟨areaIndex (4,7,9),false,(104587/250000)⟩,
   ⟨areaIndex (1,7,8),true,(93067/500000)⟩, ⟨areaIndex (1,3,7),true,(57493/250000)⟩, ⟨areaIndex (0,4,7),true,(2913/12500)⟩,
   ⟨areaIndex (0,3,7),true,(241979/1000000)⟩, ⟨areaIndex (0,2,5),false,(262613/1000000)⟩, ⟨areaIndex (2,5,9),true,(108433/200000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 90,[26, 663, 35, 18, 67, 664, 591],⟨areaIndex (1,8,9),true,(107887/500000)⟩⟩, .regular ⟨.polynomial 115,[715, 11, 68],⟨areaIndex (0,1,2),true,(54273/200000)⟩⟩,
   .regular ⟨.polynomial 91,[14, 11, 9],⟨areaIndex (0,1,3),true,(703121/1000000)⟩⟩, .regular ⟨.polynomial 95,[15, 11, 693],⟨areaIndex (0,1,4),true,(55721/100000)⟩⟩,
   .regular ⟨.polynomial 66,[661, 704, 7],⟨areaIndex (0,1,7),false,(66707/250000)⟩⟩, .regular ⟨.polynomial 66,[17, 705, 8],⟨areaIndex (0,1,9),true,(134461/200000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 663, 706],⟨areaIndex (1,7,9),false,(383793/1000000)⟩⟩, .regular ⟨.polynomial 101,[34, 16, 71],⟨areaIndex (0,2,3),true,(393549/500000)⟩⟩,
   .regular ⟨.polynomial 96,[35, 16, 25],⟨areaIndex (0,2,4),true,(164389/250000)⟩⟩, .regular ⟨.polynomial 67,[36, 53, 23],⟨areaIndex (0,2,8),true,(228569/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 702, 691],⟨areaIndex (1,2,3),true,(454993/1000000)⟩⟩, .regular ⟨.polynomial 108,[18, 27, 26],⟨areaIndex (1,3,5),true,(777011/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(777011/1000000)⟩, ⟨areaIndex (1,2,3),true,(454993/1000000)⟩, ⟨areaIndex (0,2,8),true,(228569/500000)⟩,
   ⟨areaIndex (0,2,4),true,(164389/250000)⟩, ⟨areaIndex (0,2,3),true,(393549/500000)⟩, ⟨areaIndex (1,7,9),false,(383793/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(134461/200000)⟩, ⟨areaIndex (0,1,7),false,(66707/250000)⟩, ⟨areaIndex (0,1,4),true,(55721/100000)⟩,
   ⟨areaIndex (0,1,3),true,(703121/1000000)⟩, ⟨areaIndex (0,1,2),true,(54273/200000)⟩, ⟨areaIndex (1,8,9),true,(107887/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 102,[702, 28, 13],⟨areaIndex (1,4,5),true,(298809/500000)⟩⟩, .regular ⟨.polynomial 35,[26, 12, 677],⟨areaIndex (1,4,9),true,(72083/125000)⟩⟩,
   .regular ⟨.polynomial 69,[30, 20, 74],⟨areaIndex (1,5,8),true,(148041/250000)⟩⟩, .regular ⟨.polynomial 116,[31, 18, 34],⟨areaIndex (1,5,9),true,(387101/500000)⟩⟩,
   .regular ⟨.polynomial 109,[80, 692, 31],⟨areaIndex (2,3,5),true,(12501/15625)⟩⟩, .regular ⟨.polynomial 70,[34, 693, 18],⟨areaIndex (2,4,5),true,(7963/12500)⟩⟩,
   .regular ⟨.polynomial 70,[609, 35, 694],⟨areaIndex (4,5,7),false,(348167/1000000)⟩⟩, .regular ⟨.polynomial 71,[697, 37, 683],⟨areaIndex (2,4,9),true,(312613/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[696, 34, 80],⟨areaIndex (2,5,8),true,(229381/500000)⟩⟩, .regular ⟨.polynomial 38,[23, 688, 684],⟨areaIndex (3,5,9),true,(436533/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[3, 27, 41],⟨areaIndex (4,5,9),false,(580859/1000000)⟩⟩, .regular ⟨.polynomial 42,[12],⟨areaIndex (1,2,5),true,(454993/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(454993/1000000)⟩, ⟨areaIndex (4,5,9),false,(580859/1000000)⟩, ⟨areaIndex (3,5,9),true,(436533/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(229381/500000)⟩, ⟨areaIndex (2,4,9),true,(312613/1000000)⟩, ⟨areaIndex (4,5,7),false,(348167/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(7963/12500)⟩, ⟨areaIndex (2,3,5),true,(12501/15625)⟩, ⟨areaIndex (1,5,9),true,(387101/500000)⟩,
   ⟨areaIndex (1,5,8),true,(148041/250000)⟩, ⟨areaIndex (1,4,9),true,(72083/125000)⟩, ⟨areaIndex (1,4,5),true,(298809/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 42,[28],⟨areaIndex (1,2,3),false,(545583/1000000)⟩⟩, .regular ⟨.polynomial 43,[8],⟨areaIndex (3,4,5),false,(3124/15625)⟩⟩,
   .regular ⟨.polynomial 44,[8],⟨areaIndex (2,3,4),false,(4537/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[686, 717, 35, 39, 19, 16, 711],⟨areaIndex (2,3,7),true,(411759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[687, 718, 36, 40, 18, 52, 706],⟨areaIndex (2,7,8),true,(102811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[686, 32, 729, 41, 27, 683],⟨areaIndex (0,2,7),false,(183179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[687, 33, 730, 42, 744, 675],⟨areaIndex (1,5,7),false,(29017/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[688, 34, 731, 43, 53, 19, 9],⟨areaIndex (3,5,7),true,(310939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[689, 35, 732, 44, 737, 19, 61],⟨areaIndex (4,5,7),true,(270797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[690, 36, 733, 45, 79, 18, 696],⟨areaIndex (5,7,8),true,(170451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,2, true⟩,[9, 715, 726, 58, 32, 690],⟨areaIndex (0,2,8),false,(539701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[10, 716, 727, 59, 31, 26, 743],⟨areaIndex (0,4,8),true,(291687/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(291687/1000000)⟩, ⟨areaIndex (0,2,8),false,(539701/1000000)⟩, ⟨areaIndex (5,7,8),true,(170451/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(270797/1000000)⟩, ⟨areaIndex (3,5,7),true,(310939/1000000)⟩, ⟨areaIndex (1,5,7),false,(29017/100000)⟩,
   ⟨areaIndex (0,2,7),false,(183179/1000000)⟩, ⟨areaIndex (2,7,8),true,(102811/500000)⟩, ⟨areaIndex (2,3,7),true,(411759/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(4537/12500)⟩, ⟨areaIndex (3,4,5),false,(3124/15625)⟩, ⟨areaIndex (1,2,3),false,(545583/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,1,2, true⟩,[11, 717, 728, 60, 11],⟨areaIndex (1,2,8),false,(359583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[12, 718, 729, 61, 13, 629],⟨areaIndex (2,5,8),false,(130057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[13, 719, 730, 62, 732, 722],⟨areaIndex (3,4,8),true,(96651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[14, 720, 731, 63, 27, 22],⟨areaIndex (3,5,8),true,(268827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[15, 721, 732, 64, 27, 22, 712],⟨areaIndex (4,5,8),true,(135877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[689, 708, 40, 733, 731, 86, 69],⟨areaIndex (4,7,8),true,(9647/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[689, 9, 58, 732, 734, 3, 2],⟨areaIndex (3,7,8),true,(58083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 4, 721, 724, 16],⟨areaIndex (2,3,8),false,(173309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[636, 12, 720, 16, 36, 67],⟨areaIndex (0,2,7),true,(38197/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[637, 13, 721, 17, 725, 56],⟨areaIndex (2,7,9),true,(255667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[638, 6, 25, 727, 35, 22],⟨areaIndex (1,2,8),true,(276789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[639, 7, 26, 728, 20, 21],⟨areaIndex (3,4,8),false,(162659/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(162659/1000000)⟩, ⟨areaIndex (1,2,8),true,(276789/1000000)⟩, ⟨areaIndex (2,7,9),true,(255667/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(38197/250000)⟩, ⟨areaIndex (2,3,8),false,(173309/1000000)⟩, ⟨areaIndex (3,7,8),true,(58083/500000)⟩,
   ⟨areaIndex (4,7,8),true,(9647/62500)⟩, ⟨areaIndex (4,5,8),true,(135877/500000)⟩, ⟨areaIndex (3,5,8),true,(268827/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(96651/1000000)⟩, ⟨areaIndex (2,5,8),false,(130057/250000)⟩, ⟨areaIndex (1,2,8),false,(359583/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,5, true⟩,[10, 14, 19, 724, 24, 33],⟨areaIndex (1,5,7),true,(31867/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, true⟩,[11, 15, 20, 725, 641, 5],⟨areaIndex (2,3,7),false,(95733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[12, 16, 21, 726, 641, 728],⟨areaIndex (2,4,7),false,(1357/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,8, true⟩,[13, 17, 22, 727, 13],⟨areaIndex (2,7,8),false,(256777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[14, 18, 23, 728, 736, 724, 13],⟨areaIndex (3,4,7),true,(77297/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[30, 716, 717, 12, 61, 756, 753],⟨areaIndex (0,7,8),true,(115421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, false⟩,[31, 717, 718, 13, 40, 38],⟨areaIndex (1,8,9),true,(54071/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, false⟩,[32, 718, 719, 14, 35, 66],⟨areaIndex (2,8,9),true,(17107/125000)⟩⟩,
   .regular ⟨.polynomial 47,[68, 2, 62],⟨areaIndex (0,1,8),true,(21309/40000)⟩⟩, .regular ⟨.polynomial 106,[12, 66, 29],⟨areaIndex (0,2,3),true,(403263/500000)⟩⟩,
   .regular ⟨.polynomial 78,[13, 4, 29],⟨areaIndex (0,2,8),true,(473831/1000000)⟩⟩, .regular ⟨.polynomial 79,[14, 759, 13],⟨areaIndex (0,2,9),true,(100291/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(100291/200000)⟩, ⟨areaIndex (0,2,8),true,(473831/1000000)⟩, ⟨areaIndex (0,2,3),true,(403263/500000)⟩,
   ⟨areaIndex (0,1,8),true,(21309/40000)⟩, ⟨areaIndex (2,8,9),true,(17107/125000)⟩, ⟨areaIndex (1,8,9),true,(54071/250000)⟩,
   ⟨areaIndex (0,7,8),true,(115421/1000000)⟩, ⟨areaIndex (3,4,7),true,(77297/500000)⟩, ⟨areaIndex (2,7,8),false,(256777/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(1357/4000)⟩, ⟨areaIndex (2,3,7),false,(95733/200000)⟩, ⟨areaIndex (1,5,7),true,(31867/125000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 79,[714, 15, 760],⟨areaIndex (2,7,9),false,(167407/500000)⟩⟩, .regular ⟨.polynomial 0,[25, 61, 725],⟨areaIndex (0,4,9),true,(251141/500000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 754, 743],⟨areaIndex (1,2,3),true,(462789/1000000)⟩⟩, .regular ⟨.polynomial 80,[753, 14, 30],⟨areaIndex (1,4,5),true,(618733/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[77, 9, 728],⟨areaIndex (1,4,9),true,(288587/500000)⟩⟩, .regular ⟨.polynomial 72,[16, 71, 31],⟨areaIndex (1,5,8),true,(611521/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[747, 744, 27],⟨areaIndex (2,3,4),true,(282651/1000000)⟩⟩, .regular ⟨.polynomial 119,[748, 46, 27],⟨areaIndex (2,3,5),true,(820589/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[749, 39, 25],⟨areaIndex (2,3,7),true,(103697/250000)⟩⟩, .regular ⟨.polynomial 49,[86, 745, 36],⟨areaIndex (2,4,5),true,(64363/100000)⟩⟩,
   .regular ⟨.polynomial 73,[748, 14, 734],⟨areaIndex (2,4,9),true,(40357/125000)⟩⟩, .regular ⟨.polynomial 50,[747, 42, 37],⟨areaIndex (2,5,8),true,(469073/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(469073/1000000)⟩, ⟨areaIndex (2,4,9),true,(40357/125000)⟩, ⟨areaIndex (2,4,5),true,(64363/100000)⟩,
   ⟨areaIndex (2,3,7),true,(103697/250000)⟩, ⟨areaIndex (2,3,5),true,(820589/1000000)⟩, ⟨areaIndex (2,3,4),true,(282651/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(611521/1000000)⟩, ⟨areaIndex (1,4,9),true,(288587/500000)⟩, ⟨areaIndex (1,4,5),true,(618733/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(462789/1000000)⟩, ⟨areaIndex (0,4,9),true,(251141/500000)⟩, ⟨areaIndex (2,7,9),false,(167407/500000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 52,[29, 739, 734],⟨areaIndex (3,7,9),true,(151083/500000)⟩⟩, .regular ⟨.polynomial 3,[32, 737, 736],⟨areaIndex (4,5,9),true,(228877/500000)⟩⟩,
   .regular ⟨.polynomial 53,[32, 738, 736],⟨areaIndex (4,7,9),true,(5318/15625)⟩⟩, .regular ⟨.polynomial 121,[69, 51, 733, 725, 720],⟨areaIndex (0,1,2),true,(139697/500000)⟩⟩,
   .regular ⟨.polynomial 81,[13, 6, 52, 9, 668],⟨areaIndex (1,2,4),true,(470197/1000000)⟩⟩, .regular ⟨.polynomial 82,[14, 753, 53, 8, 669],⟨areaIndex (1,2,7),true,(255529/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 6, 54, 759, 670],⟨areaIndex (1,2,8),true,(285993/1000000)⟩⟩, .regular ⟨.polynomial 122,[12, 36, 760, 26, 29],⟨areaIndex (3,4,8),true,(98631/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[3, 752, 16, 13, 671],⟨areaIndex (1,3,4),true,(303209/1000000)⟩⟩, .regular ⟨.polynomial 93,[795, 757, 784, 57, 50],⟨areaIndex (0,2,5),true,(10977/62500)⟩⟩,
   .regular ⟨.polynomial 124,[0, 41, 787, 10, 673],⟨areaIndex (0,5,8),true,(63351/500000)⟩⟩, .regular ⟨.polynomial 125,[1, 9, 788, 94, 674],⟨areaIndex (0,5,9),true,(181439/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(181439/1000000)⟩, ⟨areaIndex (0,5,8),true,(63351/500000)⟩, ⟨areaIndex (0,2,5),true,(10977/62500)⟩,
   ⟨areaIndex (1,3,4),true,(303209/1000000)⟩, ⟨areaIndex (3,4,8),true,(98631/1000000)⟩, ⟨areaIndex (1,2,8),true,(285993/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(255529/1000000)⟩, ⟨areaIndex (1,2,4),true,(470197/1000000)⟩, ⟨areaIndex (0,1,2),true,(139697/500000)⟩,
   ⟨areaIndex (4,7,9),true,(5318/15625)⟩, ⟨areaIndex (4,5,9),true,(228877/500000)⟩, ⟨areaIndex (3,7,9),true,(151083/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 126,[60, 50, 18, 760, 46],⟨areaIndex (1,5,7),true,(258397/1000000)⟩⟩, .regular ⟨.polynomial 127,[97, 761, 788, 7, 54],⟨areaIndex (0,2,7),true,(155987/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[0, 92, 32, 8, 81],⟨areaIndex (2,7,8),true,(109673/500000)⟩⟩, .regular ⟨.polynomial 129,[1, 90, 787, 9, 82],⟨areaIndex (2,7,9),true,(14629/50000)⟩⟩,
   .regular ⟨.polynomial 130,[791, 94, 34, 3, 83],⟨areaIndex (5,7,8),true,(176649/1000000)⟩⟩, .regular ⟨.polynomial 112,[792, 92, 789, 4, 84],⟨areaIndex (5,7,9),true,(1057/5000)⟩⟩,
   .regular ⟨.polynomial 131,[4, 47, 36, 21, 38],⟨areaIndex (0,3,7),true,(51403/200000)⟩⟩, .regular ⟨.polynomial 132,[13, 38, 781, 22, 40],⟨areaIndex (1,3,7),true,(4603/20000)⟩⟩,
   .regular ⟨.polynomial 133,[85, 41, 782, 4, 14],⟨areaIndex (4,7,9),false,(201527/500000)⟩⟩, .regular ⟨.polynomial 134,[15, 3, 96, 769, 62],⟨areaIndex (2,7,9),true,(14887/50000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 4, 770, 21, 33],⟨areaIndex (3,5,7),true,(172913/500000)⟩⟩, .regular ⟨.polynomial 135,[38, 776, 36, 787, 58],⟨areaIndex (0,3,8),true,(32541/125000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(32541/125000)⟩, ⟨areaIndex (3,5,7),true,(172913/500000)⟩, ⟨areaIndex (2,7,9),true,(14887/50000)⟩,
   ⟨areaIndex (4,7,9),false,(201527/500000)⟩, ⟨areaIndex (1,3,7),true,(4603/20000)⟩, ⟨areaIndex (0,3,7),true,(51403/200000)⟩,
   ⟨areaIndex (5,7,9),true,(1057/5000)⟩, ⟨areaIndex (5,7,8),true,(176649/1000000)⟩, ⟨areaIndex (2,7,9),true,(14629/50000)⟩,
   ⟨areaIndex (2,7,8),true,(109673/500000)⟩, ⟨areaIndex (0,2,7),true,(155987/1000000)⟩, ⟨areaIndex (1,5,7),true,(258397/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 136,[777, 758, 40, 53, 44],⟨areaIndex (3,8,9),true,(23899/250000)⟩⟩, .regular ⟨.polynomial 137,[26, 759, 3, 761, 4],⟨areaIndex (2,8,9),true,(28639/200000)⟩⟩,
   .regular ⟨.polynomial 138,[774, 92, 8, 22, 4, 812, 93],⟨areaIndex (2,5,9),true,(279727/500000)⟩⟩, .regular ⟨.polynomial 98,[22, 799, 789, 39, 21, 37, 756],⟨areaIndex (2,4,7),true,(30893/100000)⟩⟩,
   .regular ⟨.polynomial 86,[76, 800, 776, 94, 22, 16, 754],⟨areaIndex (1,5,7),true,(130211/500000)⟩⟩, .regular ⟨.polynomial 139,[37, 801, 0, 39, 791, 17, 758],⟨areaIndex (4,5,7),true,(2319/8000)⟩⟩,
   .regular ⟨.polynomial 140,[20, 10, 778, 99, 805, 39, 72],⟨areaIndex (1,3,5),true,(4063/5000)⟩⟩, .regular ⟨.polynomial 141,[766, 40, 5, 0, 4, 795, 65],⟨areaIndex (1,3,9),true,(81283/200000)⟩⟩,
   .regular ⟨.polynomial 142,[29, 818, 804, 40, 42, 3, 749],⟨areaIndex (0,4,7),true,(246849/1000000)⟩⟩, .regular ⟨.polynomial 143,[38, 4, 777, 27, 37, 795, 696],⟨areaIndex (1,3,7),true,(120449/500000)⟩⟩,
   .regular ⟨.polynomial 144,[65, 28, 34, 796, 784, 5, 697],⟨areaIndex (1,7,8),true,(190407/1000000)⟩⟩, .regular ⟨.polynomial 145,[33, 29, 8, 797, 36, 6, 698],⟨areaIndex (1,7,9),true,(10969/31250)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(10969/31250)⟩, ⟨areaIndex (1,7,8),true,(190407/1000000)⟩, ⟨areaIndex (1,3,7),true,(120449/500000)⟩,
   ⟨areaIndex (0,4,7),true,(246849/1000000)⟩, ⟨areaIndex (1,3,9),true,(81283/200000)⟩, ⟨areaIndex (1,3,5),true,(4063/5000)⟩,
   ⟨areaIndex (4,5,7),true,(2319/8000)⟩, ⟨areaIndex (1,5,7),true,(130211/500000)⟩, ⟨areaIndex (2,4,7),true,(30893/100000)⟩,
   ⟨areaIndex (2,5,9),true,(279727/500000)⟩, ⟨areaIndex (2,8,9),true,(28639/200000)⟩, ⟨areaIndex (3,8,9),true,(23899/250000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 146,[105, 784, 2, 26, 17, 84, 103],⟨areaIndex (2,3,5),true,(841889/1000000)⟩⟩, .regular ⟨.polynomial 147,[105, 785, 799, 27, 4, 85, 104],⟨areaIndex (2,4,5),true,(676349/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[3, 28, 56, 86, 53, 786, 72],⟨areaIndex (0,1,7),true,(16279/62500)⟩⟩, .regular ⟨.polynomial 74,[4, 29, 57, 87, 54, 787, 106],⟨areaIndex (2,5,8),true,(25391/50000)⟩⟩,
   .regular ⟨.polynomial 74,[107, 74, 58, 88, 55, 788, 30],⟨areaIndex (1,7,8),false,(209257/1000000)⟩⟩, .regular ⟨.polynomial 74,[108, 75, 6, 31, 59, 89, 789],⟨areaIndex (0,1,8),false,(142081/250000)⟩⟩,
   .regular ⟨.polynomial 74,[109, 76, 7, 32, 60, 90, 57],⟨areaIndex (2,5,7),false,(19843/200000)⟩⟩, .regular ⟨.polynomial 94,[7, 33, 815, 91, 109, 791, 110],⟨areaIndex (2,5,9),true,(155987/250000)⟩⟩,
   .regular ⟨.polynomial 148,[73, 34, 62, 7, 20, 792, 78],⟨areaIndex (0,3,7),true,(272543/1000000)⟩⟩, .regular ⟨.polynomial 75,[36, 793, 64, 93, 807, 8, 708],⟨areaIndex (1,3,7),true,(245261/1000000)⟩⟩,
   .regular ⟨.polynomial 149,[37, 6, 38, 94, 810, 8, 710],⟨areaIndex (1,4,8),true,(288591/1000000)⟩⟩, .regular ⟨.polynomial 150,[6, 711, 1, 7, 811, 795, 95],⟨areaIndex (3,7,8),false,(24879/200000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(24879/200000)⟩, ⟨areaIndex (1,4,8),true,(288591/1000000)⟩, ⟨areaIndex (1,3,7),true,(245261/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(272543/1000000)⟩, ⟨areaIndex (2,5,9),true,(155987/250000)⟩, ⟨areaIndex (2,5,7),false,(19843/200000)⟩,
   ⟨areaIndex (0,1,8),false,(142081/250000)⟩, ⟨areaIndex (1,7,8),false,(209257/1000000)⟩, ⟨areaIndex (2,5,8),true,(25391/50000)⟩,
   ⟨areaIndex (0,1,7),true,(16279/62500)⟩, ⟨areaIndex (2,4,5),true,(676349/1000000)⟩, ⟨areaIndex (2,3,5),true,(841889/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 150,[2, 8, 77, 96, 812, 796, 712],⟨areaIndex (1,7,8),true,(205129/1000000)⟩⟩, .regular ⟨.polynomial 151,[114, 713, 3, 5, 17, 797, 97],⟨areaIndex (3,7,9),false,(172831/500000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 713, 812, 10, 3, 798, 98],⟨areaIndex (4,7,8),false,(42203/250000)⟩⟩, .regular ⟨.polynomial 28,[116, 714, 813, 7, 58, 799, 99],⟨areaIndex (4,7,9),false,(181333/500000)⟩⟩,
   .regular ⟨.polynomial 28,[814, 8, 49, 100, 59, 800, 715],⟨areaIndex (1,7,9),true,(369711/1000000)⟩⟩, .regular ⟨.polynomial 28,[815, 9, 50, 101, 60, 801, 118],⟨areaIndex (2,4,5),true,(347273/500000)⟩⟩,
   .regular ⟨.polynomial 28,[119, 717, 816, 10, 51, 102, 802],⟨areaIndex (1,4,9),false,(686343/1000000)⟩⟩, .regular ⟨.polynomial 152,[4, 719, 79, 12, 84, 1, 15],⟨areaIndex (3,4,7),false,(174409/1000000)⟩⟩,
   .regular ⟨.polynomial 153,[0, 90, 26, 809, 33, 806, 41],⟨areaIndex (3,4,5),false,(144121/1000000)⟩⟩, .regular ⟨.polynomial 154,[792, 62, 13, 49, 768, 0, 91],⟨areaIndex (3,4,9),true,(27681/250000)⟩⟩,
   .regular ⟨.polynomial 155,[7, 722, 43, 802, 808, 35, 30],⟨areaIndex (3,5,8),false,(81371/250000)⟩⟩, .regular ⟨.polynomial 156,[794, 78, 795, 36, 57, 88, 9],⟨areaIndex (4,5,8),true,(144237/500000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(144237/500000)⟩, ⟨areaIndex (3,5,8),false,(81371/250000)⟩, ⟨areaIndex (3,4,9),true,(27681/250000)⟩,
   ⟨areaIndex (3,4,5),false,(144121/1000000)⟩, ⟨areaIndex (3,4,7),false,(174409/1000000)⟩, ⟨areaIndex (1,4,9),false,(686343/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(347273/500000)⟩, ⟨areaIndex (1,7,9),true,(369711/1000000)⟩, ⟨areaIndex (4,7,9),false,(181333/500000)⟩,
   ⟨areaIndex (4,7,8),false,(42203/250000)⟩, ⟨areaIndex (3,7,9),false,(172831/500000)⟩, ⟨areaIndex (1,7,8),true,(205129/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 157,[108, 89, 808, 824, 31, 813, 1],⟨areaIndex (1,2,7),true,(26337/100000)⟩⟩, .regular ⟨.polynomial 158,[6, 13, 823, 36, 58, 825, 8],⟨areaIndex (3,4,8),false,(121269/1000000)⟩⟩,
   .regular ⟨.polynomial 158,[824, 37, 59, 826, 9, 54, 14],⟨areaIndex (1,4,9),true,(619061/1000000)⟩⟩, .regular ⟨.polynomial 159,[816, 825, 827, 35, 56, 82, 12],⟨areaIndex (1,2,3),true,(120833/250000)⟩⟩,
   .regular ⟨.polynomial 160,[728, 13, 21, 2, 41, 814, 4],⟨areaIndex (2,3,7),false,(230493/500000)⟩⟩, .regular ⟨.polynomial 161,[26, 801, 16, 75, 83, 2, 23],⟨areaIndex (4,7,9),true,(349639/1000000)⟩⟩,
   .regular ⟨.polynomial 162,[21, 802, 95, 76, 84, 8, 14],⟨areaIndex (0,3,8),true,(133007/500000)⟩⟩, .regular ⟨.polynomial 163,[21, 803, 18, 9, 831, 1, 19],⟨areaIndex (1,4,9),true,(627343/1000000)⟩⟩,
   .regular ⟨.polynomial 164,[39, 804, 51, 0, 19, 66, 16],⟨areaIndex (1,5,8),true,(315631/500000)⟩⟩, .regular ⟨.polynomial 165,[30, 804, 16, 58, 841, 0, 798],⟨areaIndex (5,7,8),true,(36661/200000)⟩⟩,
   .regular ⟨.polynomial 166,[84, 805, 823, 58, 3, 26, 107],⟨areaIndex (3,5,9),true,(238891/500000)⟩⟩, .regular ⟨.polynomial 167,[7, 53, 25, 27, 10, 0, 6],⟨areaIndex (1,5,9),true,(33063/40000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(33063/40000)⟩, ⟨areaIndex (3,5,9),true,(238891/500000)⟩, ⟨areaIndex (5,7,8),true,(36661/200000)⟩,
   ⟨areaIndex (1,5,8),true,(315631/500000)⟩, ⟨areaIndex (1,4,9),true,(627343/1000000)⟩, ⟨areaIndex (0,3,8),true,(133007/500000)⟩,
   ⟨areaIndex (4,7,9),true,(349639/1000000)⟩, ⟨areaIndex (2,3,7),false,(230493/500000)⟩, ⟨areaIndex (1,2,3),true,(120833/250000)⟩,
   ⟨areaIndex (1,4,9),true,(619061/1000000)⟩, ⟨areaIndex (3,4,8),false,(121269/1000000)⟩, ⟨areaIndex (1,2,7),true,(26337/100000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 167,[7, 789, 8, 54, 26, 28, 11],⟨areaIndex (3,5,9),false,(73869/125000)⟩⟩, .regular ⟨.polynomial 30,[9, 808, 826, 1, 837, 29, 0],⟨areaIndex (1,2,8),true,(19021/62500)⟩⟩,
   .regular ⟨.polynomial 168,[13, 809, 25, 30, 0, 56, 791],⟨areaIndex (2,7,8),true,(243281/1000000)⟩⟩, .regular ⟨.polynomial 169,[739, 24, 819, 0, 21, 104, 5],⟨areaIndex (2,3,4),false,(54341/200000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(54341/200000)⟩, ⟨areaIndex (2,7,8),true,(243281/1000000)⟩, ⟨areaIndex (1,2,8),true,(19021/62500)⟩,
   ⟨areaIndex (3,5,9),false,(73869/125000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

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
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  exact false_of_endpoints (l := 81) (u := 0)
    (index := areaIndex (2,3,4)) (low := (282651/1000000))
    (high := (54341/200000)) hb66
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmppmStage1
