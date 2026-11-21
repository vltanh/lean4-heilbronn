module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((257769/1000000),(7689/10000)), ((125297/1000000),(201211/500000)), ((476781/1000000),(440689/500000)), ((619643/1000000),(907/1000)), ((125297/1000000),(435611/500000)), ((619153/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8957/50000),(322067/500000)), ((172933/1000000),(319891/500000)), ((421501/1000000),(440689/500000)), ((187669/1000000),(677677/1000000)), ((65027/100000),(1)), ((61499/500000),(567279/1000000))]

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
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(385932665383/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(793686848899/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(180652123009/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(218772470533/250000000000)⟩, ⟨areaIndex (2,3,9),false,(205102371219/500000000000)⟩, ⟨areaIndex (2,3,5),false,(955659367/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(945781356863/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(435611/500000)⟩, ⟨areaIndex (1,3,9),false,(342884450703/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(988347379/1000000000)⟩, ⟨areaIndex (0,5,9),false,(742231/1000000)⟩, ⟨areaIndex (0,2,9),false,(672770937999/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(219690024509/250000000000)⟩, ⟨areaIndex (0,2,3),false,(4453091509/5000000000)⟩, ⟨areaIndex (0,1,4),false,(9536029/12500000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(61921439553/100000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(553921209/5000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (385932665383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (793686848899/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (180652123009/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (218772470533/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (205102371219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955659367/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (945781356863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (435611/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (342884450703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988347379/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (742231/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (672770937999/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219690024509/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453091509/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9536029/12500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61921439553/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (553921209/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 2 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 2 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 5 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 0 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 4 2 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 8 2 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 1 3 5 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 8 9 2 3 5 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,5,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (5,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[(3,7,9),(5,7,9)]), ((-1023/1000),[(3,7,9)]), ((1023/1000),[(3,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (1,2,3) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,5,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,7,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,7,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 3 2 5 7 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 9 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 1 4 7 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 7 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 1 2 3 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 8 9 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 8 9 2 4 5 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,5,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,3,4,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,3,5,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 16],⟨areaIndex (2,7,8),false,(193837/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 53, 35],⟨areaIndex (0,3,8),false,(518619/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 37, 32],⟨areaIndex (3,5,7),false,(29183/50000)⟩⟩, .regular ⟨.polynomial 3,[4, 33, 21],⟨areaIndex (2,7,9),false,(421687/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 34, 31],⟨areaIndex (5,7,9),false,(607687/1000000)⟩⟩, .regular ⟨.polynomial 4,[64, 42, 59, 49, 18],⟨areaIndex (1,2,4),true,(58267/500000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 35, 59, 48, 17],⟨areaIndex (1,2,5),true,(10879/100000)⟩⟩, .regular ⟨.polynomial 6,[62, 37, 60, 42, 12],⟨areaIndex (0,2,7),true,(94687/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 37, 41, 38, 13],⟨areaIndex (2,7,9),true,(10583/50000)⟩⟩, .regular ⟨.polynomial 8,[53, 35, 50, 46, 14],⟨areaIndex (1,3,4),true,(207927/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[68, 39, 58, 3, 16],⟨areaIndex (0,2,5),true,(50167/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 29, 49, 41, 12],⟨areaIndex (1,5,7),true,(119561/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(119561/1000000)⟩, ⟨areaIndex (0,2,5),true,(50167/500000)⟩, ⟨areaIndex (1,3,4),true,(207927/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(10583/50000)⟩, ⟨areaIndex (0,2,7),true,(94687/1000000)⟩, ⟨areaIndex (1,2,5),true,(10879/100000)⟩,
   ⟨areaIndex (1,2,4),true,(58267/500000)⟩, ⟨areaIndex (5,7,9),false,(607687/1000000)⟩, ⟨areaIndex (2,7,9),false,(421687/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(29183/50000)⟩, ⟨areaIndex (0,3,8),false,(518619/1000000)⟩, ⟨areaIndex (2,7,8),false,(193837/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[4, 35, 59, 47, 11],⟨areaIndex (0,3,7),true,(179289/1000000)⟩⟩, .regular ⟨.polynomial 12,[69, 47, 65, 53, 11],⟨areaIndex (1,2,8),true,(100061/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 30, 5, 31, 9],⟨areaIndex (2,8,9),true,(138601/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 7, 40, 74, 54, 70, 27],⟨areaIndex (1,3,7),true,(105693/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 3, 55, 71, 59, 67, 31],⟨areaIndex (2,4,7),true,(2903/25000)⟩⟩, .regular ⟨.polynomial 16,[49, 63, 47, 66, 0, 65, 28],⟨areaIndex (4,5,7),true,(12529/100000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 58, 65, 62, 70, 2, 17],⟨areaIndex (0,1,3),true,(165709/500000)⟩⟩, .regular ⟨.polynomial 18,[36, 0, 64, 60, 67, 59, 27],⟨areaIndex (0,5,8),true,(33351/200000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 64, 5, 4, 11, 60, 19],⟨areaIndex (1,3,9),true,(62197/200000)⟩⟩, .regular ⟨.polynomial 20,[37, 62, 38, 5, 39, 61, 29],⟨areaIndex (5,7,8),true,(8509/62500)⟩⟩,
   .regular ⟨.polynomial 21,[59, 10, 48, 65, 58, 61, 25],⟨areaIndex (1,3,7),true,(121757/1000000)⟩⟩, .regular ⟨.polynomial 22,[43, 12, 69, 55, 72, 53, 24],⟨areaIndex (0,4,7),true,(100653/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(100653/1000000)⟩, ⟨areaIndex (1,3,7),true,(121757/1000000)⟩, ⟨areaIndex (5,7,8),true,(8509/62500)⟩,
   ⟨areaIndex (1,3,9),true,(62197/200000)⟩, ⟨areaIndex (0,5,8),true,(33351/200000)⟩, ⟨areaIndex (0,1,3),true,(165709/500000)⟩,
   ⟨areaIndex (4,5,7),true,(12529/100000)⟩, ⟨areaIndex (2,4,7),true,(2903/25000)⟩, ⟨areaIndex (1,3,7),true,(105693/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(138601/1000000)⟩, ⟨areaIndex (1,2,8),true,(100061/1000000)⟩, ⟨areaIndex (0,3,7),true,(179289/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[1, 53, 46, 17, 3, 54, 29],⟨areaIndex (1,7,9),true,(37611/250000)⟩⟩, .regular ⟨.polynomial 24,[55, 49, 43, 62, 16, 51, 26],⟨areaIndex (3,4,7),true,(133773/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[56, 47, 44, 60, 55, 49, 22],⟨areaIndex (3,5,8),true,(117549/500000)⟩⟩, .regular ⟨.polynomial 26,[68, 43, 15, 48, 4, 44, 24],⟨areaIndex (1,8,9),true,(34279/250000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 44, 58, 49, 63, 45, 28],⟨areaIndex (3,5,7),true,(256879/1000000)⟩⟩, .regular ⟨.polynomial 27,[65, 45, 59, 50, 64, 46, 26],⟨areaIndex (2,8,9),true,(33971/200000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 70, 64],⟨areaIndex (1,2,3),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 29,[70, 19, 13],⟨areaIndex (1,4,5),true,(337851/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 36, 61],⟨areaIndex (3,5,9),false,(134373/200000)⟩⟩, .regular ⟨.polynomial 31,[64, 3, 52],⟨areaIndex (2,4,9),true,(71171/200000)⟩⟩,
   .regular ⟨.polynomial 32,[64, 62, 12],⟨areaIndex (2,5,8),true,(10067/31250)⟩⟩, .regular ⟨.polynomial 33,[65, 36, 26],⟨areaIndex (5,7,9),false,(489027/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(489027/1000000)⟩, ⟨areaIndex (2,5,8),true,(10067/31250)⟩, ⟨areaIndex (2,4,9),true,(71171/200000)⟩,
   ⟨areaIndex (3,5,9),false,(134373/200000)⟩, ⟨areaIndex (1,4,5),true,(337851/1000000)⟩, ⟨areaIndex (1,2,3),true,(286061/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(33971/200000)⟩, ⟨areaIndex (3,5,7),true,(256879/1000000)⟩, ⟨areaIndex (1,8,9),true,(34279/250000)⟩,
   ⟨areaIndex (3,5,8),true,(117549/500000)⟩, ⟨areaIndex (3,4,7),true,(133773/1000000)⟩, ⟨areaIndex (1,7,9),true,(37611/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[14, 53, 52],⟨areaIndex (5,7,9),true,(10067/31250)⟩⟩, .support 35 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [59, 1] ⟨areaIndex (3,5,9),true,(145629/1000000)⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 37,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[77],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[56, 18, 28, 98, 91, 9, 67],⟨areaIndex (4,5,7),true,(36561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[56, 81, 18, 99, 97, 11, 79],⟨areaIndex (2,3,7),true,(165261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[53, 60, 88, 23, 94, 69, 67],⟨areaIndex (3,4,8),true,(23807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[52, 65, 16, 84, 83, 18, 64],⟨areaIndex (4,7,8),true,(15797/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[52, 3, 33, 84, 85, 1, 18],⟨areaIndex (3,7,8),true,(54237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[6, 17, 76, 3, 15, 7],⟨areaIndex (1,2,7),true,(5343/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[7, 18, 77, 4, 80, 76],⟨areaIndex (2,7,9),true,(131219/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(131219/500000)⟩, ⟨areaIndex (1,2,7),true,(5343/40000)⟩, ⟨areaIndex (3,7,8),true,(54237/500000)⟩,
   ⟨areaIndex (4,7,8),true,(15797/125000)⟩, ⟨areaIndex (3,4,8),true,(23807/250000)⟩, ⟨areaIndex (2,3,7),true,(165261/500000)⟩,
   ⟨areaIndex (4,5,7),true,(36561/250000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(286061/1000000)⟩, ⟨areaIndex (3,5,9),true,(145629/1000000)⟩, ⟨areaIndex (5,7,9),true,(10067/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 19, 78, 5, 8],⟨areaIndex (3,5,7),false,(241739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[9, 20, 79, 6, 50, 11],⟨areaIndex (5,7,9),false,(81629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[52, 69, 20, 81, 3, 89, 25],⟨areaIndex (1,7,8),true,(21123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[52, 14, 3, 81, 12, 89],⟨areaIndex (1,5,7),true,(98713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[53, 15, 4, 82, 94, 58],⟨areaIndex (1,7,9),false,(413337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,4, true⟩,[54, 16, 5, 83, 12, 19],⟨areaIndex (2,4,7),false,(302179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[55, 17, 6, 84, 55],⟨areaIndex (2,7,9),false,(378543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[56, 18, 7, 85, 92, 81, 79],⟨areaIndex (3,4,7),true,(84247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[57, 19, 8, 86, 60, 23],⟨areaIndex (3,7,9),false,(60867/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[58, 74, 27, 22, 94, 83, 81],⟨areaIndex (3,4,8),true,(57397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,7, true⟩,[1, 74, 79, 12, 15, 10],⟨areaIndex (2,7,8),true,(121589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[2, 75, 80, 13, 63, 4],⟨areaIndex (2,8,9),false,(312777/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(312777/1000000)⟩, ⟨areaIndex (2,7,8),true,(121589/1000000)⟩, ⟨areaIndex (3,4,8),true,(57397/500000)⟩,
   ⟨areaIndex (3,7,9),false,(60867/125000)⟩, ⟨areaIndex (3,4,7),true,(84247/500000)⟩, ⟨areaIndex (2,7,9),false,(378543/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(302179/1000000)⟩, ⟨areaIndex (1,7,9),false,(413337/1000000)⟩, ⟨areaIndex (1,5,7),true,(98713/500000)⟩,
   ⟨areaIndex (1,7,8),true,(21123/200000)⟩, ⟨areaIndex (5,7,9),false,(81629/200000)⟩, ⟨areaIndex (3,5,7),false,(241739/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[10, 76, 77, 38, 21, 13, 102],⟨areaIndex (1,2,8),true,(36559/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, false⟩,[11, 77, 78, 39, 99, 36],⟨areaIndex (1,8,9),true,(38483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[12, 78, 79, 40, 92, 7],⟨areaIndex (2,7,8),false,(184843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[13, 79, 80, 41, 92, 15],⟨areaIndex (2,8,9),true,(108967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, true⟩,[14, 80, 81, 42, 26, 86],⟨areaIndex (3,8,9),true,(24189/250000)⟩⟩, .regular ⟨.polynomial 39,[19, 43],⟨areaIndex (2,3,5),true,(187867/250000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 82],⟨areaIndex (2,5,9),true,(721439/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 107, 101],⟨areaIndex (1,2,3),true,(83059/250000)⟩⟩,
   .regular ⟨.polynomial 41,[108, 6, 3],⟨areaIndex (1,3,9),true,(382171/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 18, 47],⟨areaIndex (1,5,8),true,(87837/200000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 8, 87],⟨areaIndex (1,5,9),true,(3623/5000)⟩⟩, .regular ⟨.polynomial 44,[105, 102, 13],⟨areaIndex (2,3,4),true,(150397/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(150397/500000)⟩, ⟨areaIndex (1,5,9),true,(3623/5000)⟩, ⟨areaIndex (1,5,8),true,(87837/200000)⟩,
   ⟨areaIndex (1,3,9),true,(382171/1000000)⟩, ⟨areaIndex (1,2,3),true,(83059/250000)⟩, ⟨areaIndex (2,5,9),true,(721439/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(187867/250000)⟩, ⟨areaIndex (3,8,9),true,(24189/250000)⟩, ⟨areaIndex (2,8,9),true,(108967/500000)⟩,
   ⟨areaIndex (2,7,8),false,(184843/1000000)⟩, ⟨areaIndex (1,8,9),true,(38483/200000)⟩, ⟨areaIndex (1,2,8),true,(36559/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[26, 7, 88],⟨areaIndex (3,7,9),true,(29823/100000)⟩⟩, .regular ⟨.polynomial 46,[28, 92, 89],⟨areaIndex (4,7,9),true,(39047/125000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 104, 35, 31, 34],⟨areaIndex (1,2,7),true,(13831/100000)⟩⟩, .regular ⟨.polynomial 10,[36, 38, 4, 105, 76],⟨areaIndex (1,5,7),true,(50253/250000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 20, 115, 33, 22],⟨areaIndex (1,3,7),true,(44711/250000)⟩⟩, .regular ⟨.polynomial 49,[116, 40, 1, 3, 24],⟨areaIndex (4,5,7),true,(112197/500000)⟩⟩,
   .regular ⟨.polynomial 50,[35, 41, 108, 5, 29],⟨areaIndex (2,7,9),true,(138797/500000)⟩⟩, .regular ⟨.polynomial 51,[36, 95, 0, 33, 16],⟨areaIndex (3,7,9),true,(329199/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[114, 35, 111, 34, 17],⟨areaIndex (3,4,8),true,(1477/12500)⟩⟩, .regular ⟨.polynomial 53,[115, 97, 17, 35, 18],⟨areaIndex (3,8,9),true,(43671/250000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 98, 3, 99, 32],⟨areaIndex (2,8,9),true,(227639/1000000)⟩⟩, .regular ⟨.polynomial 54,[113, 14, 46, 15, 16, 6, 28],⟨areaIndex (1,3,5),true,(358737/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(358737/500000)⟩, ⟨areaIndex (2,8,9),true,(227639/1000000)⟩, ⟨areaIndex (3,8,9),true,(43671/250000)⟩,
   ⟨areaIndex (3,4,8),true,(1477/12500)⟩, ⟨areaIndex (3,7,9),true,(329199/1000000)⟩, ⟨areaIndex (2,7,9),true,(138797/500000)⟩,
   ⟨areaIndex (4,5,7),true,(112197/500000)⟩, ⟨areaIndex (1,3,7),true,(44711/250000)⟩, ⟨areaIndex (1,5,7),true,(50253/250000)⟩,
   ⟨areaIndex (1,2,7),true,(13831/100000)⟩, ⟨areaIndex (4,7,9),true,(39047/125000)⟩, ⟨areaIndex (3,7,9),true,(29823/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[100, 16, 1, 7, 5, 124, 21],⟨areaIndex (1,3,9),true,(263537/500000)⟩⟩, .regular ⟨.polynomial 19,[22, 93, 101, 17, 6, 125, 2],⟨areaIndex (1,3,7),false,(38463/125000)⟩⟩,
   .regular ⟨.polynomial 20,[102, 2, 103, 9, 49, 126, 94],⟨areaIndex (5,7,8),true,(4131/25000)⟩⟩, .regular ⟨.polynomial 21,[15, 11, 113, 12, 21, 126, 1],⟨areaIndex (2,4,5),true,(465423/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 12, 114, 13, 22, 127, 47],⟨areaIndex (1,3,7),true,(19863/100000)⟩⟩, .regular ⟨.polynomial 55,[17, 18, 115, 131, 1, 4, 49],⟨areaIndex (1,4,9),true,(104061/200000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 23, 10, 51, 5, 120, 50],⟨areaIndex (1,7,9),true,(315863/1000000)⟩⟩, .regular ⟨.polynomial 56,[130, 24, 17, 52, 1, 121, 38],⟨areaIndex (2,4,5),true,(247789/500000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 14, 26, 131, 53, 36, 101],⟨areaIndex (2,4,7),true,(194909/1000000)⟩⟩, .regular ⟨.polynomial 58,[25, 109, 127, 2, 133, 14, 36],⟨areaIndex (1,2,8),true,(88399/500000)⟩⟩,
   .regular ⟨.polynomial 59,[22, 111, 120, 11, 2, 12, 54],⟨areaIndex (4,8,9),true,(149629/1000000)⟩⟩, .regular ⟨.polynomial 27,[29, 111, 125, 13, 52, 112, 35],⟨areaIndex (3,5,7),true,(186827/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(186827/500000)⟩, ⟨areaIndex (4,8,9),true,(149629/1000000)⟩, ⟨areaIndex (1,2,8),true,(88399/500000)⟩,
   ⟨areaIndex (2,4,7),true,(194909/1000000)⟩, ⟨areaIndex (2,4,5),true,(247789/500000)⟩, ⟨areaIndex (1,7,9),true,(315863/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(104061/200000)⟩, ⟨areaIndex (1,3,7),true,(19863/100000)⟩, ⟨areaIndex (2,4,5),true,(465423/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(4131/25000)⟩, ⟨areaIndex (1,3,7),false,(38463/125000)⟩, ⟨areaIndex (1,3,9),true,(263537/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[4, 112, 126, 1, 3, 113, 36],⟨areaIndex (4,5,7),true,(249797/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 137, 131],⟨areaIndex (1,2,3),true,(181399/500000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 22, 2],⟨areaIndex (1,3,5),true,(48331/62500)⟩⟩, .regular ⟨.polynomial 62,[0, 14, 105],⟨areaIndex (3,5,9),true,(88647/250000)⟩⟩,
   .regular ⟨.polynomial 63,[134, 131, 19],⟨areaIndex (2,3,4),true,(1901/6250)⟩⟩, .regular ⟨.polynomial 64,[58, 131, 5],⟨areaIndex (2,3,5),true,(99647/125000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 119, 118],⟨areaIndex (5,7,9),true,(8781/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[110, 6, 27, 142, 5, 2, 1],⟨areaIndex (2,3,7),true,(467/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[64, 8, 134, 0, 105, 4],⟨areaIndex (5,7,9),false,(349023/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(349023/1000000)⟩, ⟨areaIndex (2,3,7),true,(467/1250)⟩, ⟨areaIndex (5,7,9),true,(8781/25000)⟩,
   ⟨areaIndex (2,3,5),true,(99647/125000)⟩, ⟨areaIndex (2,3,4),true,(1901/6250)⟩, ⟨areaIndex (3,5,9),true,(88647/250000)⟩,
   ⟨areaIndex (1,3,5),true,(48331/62500)⟩, ⟨areaIndex (1,2,3),true,(181399/500000)⟩, ⟨areaIndex (4,5,7),true,(249797/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (5,7,9)) (low := (8781/25000))
    (high := (349023/1000000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmpppStage0
