module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmppmStage0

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
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(81652689/100000000)⟩, ⟨areaIndex (2,5,9),false,(793686848899/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(180652123009/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(955659367/1000000000)⟩, ⟨areaIndex (1,5,9),false,(945781356863/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(435611/500000)⟩,
   ⟨areaIndex (1,3,9),false,(342884450703/500000000000)⟩, ⟨areaIndex (1,3,5),false,(988347379/1000000000)⟩, ⟨areaIndex (1,2,3),false,(685765467/1000000000)⟩,
   ⟨areaIndex (0,3,9),false,(392001/500000)⟩, ⟨areaIndex (0,2,9),false,(672770937999/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(634198151037/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(219690024509/250000000000)⟩, ⟨areaIndex (0,2,3),false,(4453091509/5000000000)⟩, ⟨areaIndex (0,1,9),false,(743637493563/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(9536029/12500000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(61921439553/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(553921209/5000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(151555363289/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (81652689/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (685765467/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (392001/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (634198151037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (743637493563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (553921209/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (151555363289/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 2 1 3 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 2 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 4 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 8 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 0 1 2 3

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 8 9 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,2,3) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,5,8) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,5,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,7,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 8 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 1 3 4 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 4 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 1 4 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 7 1 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 0 1 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 8 9 0 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,1,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,2,9) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,4,9) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 3 0 2 7 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 5 0 4 7 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 8 9 1 2 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,5,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,1,8) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,2,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 3 0 2 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 5 0 1 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,5,7,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 0 7 1 4 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,1,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,3,8,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,4,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 61, 37],⟨areaIndex (0,3,7),false,(518619/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 61, 37],⟨areaIndex (0,3,8),false,(518619/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 40, 64, 51, 15],⟨areaIndex (1,2,5),true,(50801/500000)⟩⟩, .regular ⟨.polynomial 3,[67, 34, 65, 40, 6],⟨areaIndex (0,2,7),true,(94687/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 40, 68, 49, 12],⟨areaIndex (0,3,8),true,(135223/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 32, 51, 44, 8],⟨areaIndex (1,3,4),true,(207927/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 42, 51, 44, 14],⟨areaIndex (3,5,8),true,(178091/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 31, 58, 44, 6],⟨areaIndex (2,7,9),true,(100969/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 44, 68, 53, 6],⟨areaIndex (1,2,8),true,(100061/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 5, 35, 78, 51, 73, 21],⟨areaIndex (1,3,7),true,(105693/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 61, 31, 6, 42, 65, 11],⟨areaIndex (0,4,7),true,(24667/250000)⟩⟩, .regular ⟨.polynomial 11,[66, 55, 62, 57, 64, 1, 27],⟨areaIndex (5,7,9),true,(113239/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(113239/1000000)⟩, ⟨areaIndex (0,4,7),true,(24667/250000)⟩, ⟨areaIndex (1,3,7),true,(105693/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(100061/1000000)⟩, ⟨areaIndex (2,7,9),true,(100969/1000000)⟩, ⟨areaIndex (3,5,8),true,(178091/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(207927/1000000)⟩, ⟨areaIndex (0,3,8),true,(135223/1000000)⟩, ⟨areaIndex (0,2,7),true,(94687/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(50801/500000)⟩, ⟨areaIndex (0,3,8),false,(518619/1000000)⟩, ⟨areaIndex (0,3,7),false,(518619/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[30, 6, 31, 58, 33, 57, 18],⟨areaIndex (4,5,8),true,(18751/125000)⟩⟩, .regular ⟨.polynomial 13,[77, 55, 52, 79, 72, 61, 25],⟨areaIndex (1,3,7),true,(114697/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 79, 73, 5, 77, 59, 27],⟨areaIndex (1,4,8),true,(128981/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 77, 66, 53, 72, 46, 16],⟨areaIndex (0,3,7),true,(73351/500000)⟩⟩,
   .regular ⟨.polynomial 16,[85, 42, 65, 5, 80, 58, 32],⟨areaIndex (2,4,7),true,(122161/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 35, 63, 45, 14, 40, 20],⟨areaIndex (1,8,9),true,(97297/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 2, 4],⟨areaIndex (0,1,3),true,(354399/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 71, 48],⟨areaIndex (0,2,8),true,(280687/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 71, 12],⟨areaIndex (0,2,9),true,(18041/62500)⟩⟩, .regular ⟨.polynomial 21,[12, 66, 57],⟨areaIndex (1,2,3),true,(286061/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 4, 41],⟨areaIndex (1,4,9),true,(159639/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 54, 45],⟨areaIndex (2,4,5),true,(308161/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(308161/1000000)⟩, ⟨areaIndex (1,4,9),true,(159639/500000)⟩, ⟨areaIndex (1,2,3),true,(286061/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(18041/62500)⟩, ⟨areaIndex (0,2,8),true,(280687/1000000)⟩, ⟨areaIndex (0,1,3),true,(354399/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(97297/1000000)⟩, ⟨areaIndex (2,4,7),true,(122161/1000000)⟩, ⟨areaIndex (0,3,7),true,(73351/500000)⟩,
   ⟨areaIndex (1,4,8),true,(128981/1000000)⟩, ⟨areaIndex (1,3,7),true,(114697/1000000)⟩, ⟨areaIndex (4,5,8),true,(18751/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 47, 42],⟨areaIndex (3,5,9),true,(364091/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 44, 43],⟨areaIndex (4,5,9),true,(42001/125000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 27,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 27,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 28,[68],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[45, 72, 19, 96, 94, 8, 69],⟨areaIndex (2,3,7),true,(41313/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[46, 73, 20, 97, 11, 22, 64],⟨areaIndex (2,7,8),true,(116793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[47, 74, 21, 98, 11, 79, 64],⟨areaIndex (2,7,9),true,(69763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[44, 1, 85, 29, 92, 72, 58],⟨areaIndex (3,4,7),true,(2471/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[44, 1, 85, 30, 92, 72, 9],⟨areaIndex (3,5,7),true,(26779/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[45, 2, 86, 31, 91, 11, 9],⟨areaIndex (4,5,7),true,(9809/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9809/62500)⟩, ⟨areaIndex (3,5,7),true,(26779/125000)⟩, ⟨areaIndex (3,4,7),true,(2471/20000)⟩,
   ⟨areaIndex (2,7,9),true,(69763/500000)⟩, ⟨areaIndex (2,7,8),true,(116793/1000000)⟩, ⟨areaIndex (2,3,7),true,(41313/125000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(286061/1000000)⟩, ⟨areaIndex (4,5,9),true,(42001/125000)⟩, ⟨areaIndex (3,5,9),true,(364091/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[46, 3, 87, 32, 90, 66, 54],⟨areaIndex (5,7,8),true,(118711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[46, 60, 87, 32, 106, 15, 84],⟨areaIndex (1,2,8),true,(115901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[46, 74, 83, 0, 19, 102],⟨areaIndex (0,3,8),true,(71089/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[47, 75, 84, 1, 12, 11],⟨areaIndex (2,5,8),false,(622201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,5, false⟩,[46, 63, 22, 85, 83, 67, 14],⟨areaIndex (4,5,8),true,(151179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[47, 64, 23, 86, 83, 7, 61],⟨areaIndex (4,7,8),true,(61279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[47, 6, 83, 84, 4, 75, 72],⟨areaIndex (2,7,8),true,(5849/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[48, 7, 84, 85, 88, 68, 36],⟨areaIndex (3,7,8),true,(102083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 9, 75, 13, 22, 17],⟨areaIndex (1,2,7),true,(133569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[17, 10, 76, 14, 18, 91],⟨areaIndex (1,5,7),true,(65529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[18, 11, 77, 15, 16, 17],⟨areaIndex (4,5,7),false,(415721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[49, 66, 75, 80, 2, 89, 87],⟨areaIndex (1,7,8),true,(98221/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(98221/1000000)⟩, ⟨areaIndex (4,5,7),false,(415721/1000000)⟩, ⟨areaIndex (1,5,7),true,(65529/500000)⟩,
   ⟨areaIndex (1,2,7),true,(133569/1000000)⟩, ⟨areaIndex (3,7,8),true,(102083/1000000)⟩, ⟨areaIndex (2,7,8),true,(5849/50000)⟩,
   ⟨areaIndex (4,7,8),true,(61279/500000)⟩, ⟨areaIndex (4,5,8),true,(151179/1000000)⟩, ⟨areaIndex (2,5,8),false,(622201/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(71089/500000)⟩, ⟨areaIndex (1,2,8),true,(115901/1000000)⟩, ⟨areaIndex (5,7,8),true,(118711/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 5, 79, 117, 115, 113],⟨areaIndex (0,1,7),true,(120801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 12, 6, 80, 88, 76, 74],⟨areaIndex (3,4,7),true,(128487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[50, 68, 73, 43, 34, 105, 101],⟨areaIndex (0,7,8),true,(24779/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[51, 69, 74, 44, 29, 24, 98],⟨areaIndex (1,2,8),true,(68489/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 8],⟨areaIndex (0,2,3),true,(708049/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 16],⟨areaIndex (2,3,5),true,(181911/250000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 104, 77],⟨areaIndex (0,3,9),true,(164089/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 100, 91],⟨areaIndex (1,2,3),true,(161489/500000)⟩⟩,
   .regular ⟨.polynomial 33,[98, 10, 20],⟨areaIndex (1,4,5),true,(190501/500000)⟩⟩, .regular ⟨.polynomial 34,[11, 9, 20],⟨areaIndex (1,5,8),true,(34799/100000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 89, 22],⟨areaIndex (2,4,5),true,(74421/200000)⟩⟩, .regular ⟨.polynomial 36,[90, 16, 22],⟨areaIndex (2,5,8),true,(328691/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(328691/1000000)⟩, ⟨areaIndex (2,4,5),true,(74421/200000)⟩, ⟨areaIndex (1,5,8),true,(34799/100000)⟩,
   ⟨areaIndex (1,4,5),true,(190501/500000)⟩, ⟨areaIndex (1,2,3),true,(161489/500000)⟩, ⟨areaIndex (0,3,9),true,(164089/500000)⟩,
   ⟨areaIndex (2,3,5),true,(181911/250000)⟩, ⟨areaIndex (0,2,3),true,(708049/1000000)⟩, ⟨areaIndex (1,2,8),true,(68489/500000)⟩,
   ⟨areaIndex (0,7,8),true,(24779/250000)⟩, ⟨areaIndex (3,4,7),true,(128487/1000000)⟩, ⟨areaIndex (0,1,7),true,(120801/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[91, 27, 48],⟨areaIndex (2,5,9),true,(69153/200000)⟩⟩, .regular ⟨.polynomial 38,[17, 84, 78],⟨areaIndex (3,7,9),true,(288083/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 81, 80],⟨areaIndex (4,5,9),true,(337179/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 82, 80],⟨areaIndex (4,7,9),true,(154279/500000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 95, 126, 33, 36],⟨areaIndex (0,2,7),true,(13311/125000)⟩⟩, .regular ⟨.polynomial 41,[9, 5, 38, 101, 37],⟨areaIndex (1,2,8),true,(18297/125000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 93, 112, 105, 38],⟨areaIndex (1,3,4),true,(223591/1000000)⟩⟩, .regular ⟨.polynomial 6,[113, 103, 112, 13, 75],⟨areaIndex (3,5,8),true,(91327/500000)⟩⟩,
   .regular ⟨.polynomial 42,[135, 14, 126, 41, 75],⟨areaIndex (0,2,5),true,(47693/500000)⟩⟩, .regular ⟨.polynomial 43,[0, 96, 125, 15, 39],⟨areaIndex (0,3,5),true,(1327/12500)⟩⟩,
   .regular ⟨.polynomial 44,[126, 58, 125, 7, 23],⟨areaIndex (0,5,9),true,(100761/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 122, 8, 6, 103, 126, 72],⟨areaIndex (0,4,7),true,(121531/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(121531/1000000)⟩, ⟨areaIndex (0,5,9),true,(100761/1000000)⟩, ⟨areaIndex (0,3,5),true,(1327/12500)⟩,
   ⟨areaIndex (0,2,5),true,(47693/500000)⟩, ⟨areaIndex (3,5,8),true,(91327/500000)⟩, ⟨areaIndex (1,3,4),true,(223591/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(18297/125000)⟩, ⟨areaIndex (0,2,7),true,(13311/125000)⟩, ⟨areaIndex (4,7,9),true,(154279/500000)⟩,
   ⟨areaIndex (4,5,9),true,(337179/1000000)⟩, ⟨areaIndex (3,7,9),true,(288083/1000000)⟩, ⟨areaIndex (2,5,9),true,(69153/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[90, 5, 91, 118, 9, 117, 78],⟨areaIndex (4,5,8),true,(80011/500000)⟩⟩, .regular ⟨.polynomial 45,[112, 15, 100, 7, 14, 118, 45],⟨areaIndex (1,4,8),true,(160207/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 5, 125, 20, 19, 105, 75],⟨areaIndex (0,3,7),true,(158337/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 106, 25, 48, 117, 21, 45],⟨areaIndex (1,3,7),true,(6947/40000)⟩⟩,
   .regular ⟨.polynomial 47,[118, 16, 34, 49, 2, 107, 46],⟨areaIndex (1,7,8),true,(111687/1000000)⟩⟩, .regular ⟨.polynomial 48,[119, 16, 13, 50, 54, 108, 47],⟨areaIndex (1,7,9),true,(52051/250000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 42, 24, 120, 51, 28, 85],⟨areaIndex (2,4,7),true,(9809/62500)⟩⟩, .regular ⟨.polynomial 50,[125, 130, 9, 1, 146, 17, 95],⟨areaIndex (5,7,9),true,(2583/20000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 98, 10, 108, 11, 103, 52],⟨areaIndex (0,8,9),true,(46633/500000)⟩⟩, .regular ⟨.polynomial 17,[25, 99, 127, 109, 54, 104, 53],⟨areaIndex (1,8,9),true,(125939/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 7, 6],⟨areaIndex (0,1,3),true,(452813/1000000)⟩⟩, .regular ⟨.polynomial 52,[34, 11, 125],⟨areaIndex (0,1,4),true,(83833/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(83833/250000)⟩, ⟨areaIndex (0,1,3),true,(452813/1000000)⟩, ⟨areaIndex (1,8,9),true,(125939/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(46633/500000)⟩, ⟨areaIndex (5,7,9),true,(2583/20000)⟩, ⟨areaIndex (2,4,7),true,(9809/62500)⟩,
   ⟨areaIndex (1,7,9),true,(52051/250000)⟩, ⟨areaIndex (1,7,8),true,(111687/1000000)⟩, ⟨areaIndex (1,3,7),true,(6947/40000)⟩,
   ⟨areaIndex (0,3,7),true,(158337/1000000)⟩, ⟨areaIndex (1,4,8),true,(160207/1000000)⟩, ⟨areaIndex (4,5,8),true,(80011/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[35, 135, 6],⟨areaIndex (0,1,9),true,(84401/200000)⟩⟩, .regular ⟨.polynomial 54,[20, 13, 6],⟨areaIndex (0,2,4),true,(384963/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 35, 43],⟨areaIndex (0,2,8),true,(40323/125000)⟩⟩, .regular ⟨.polynomial 20,[22, 138, 54],⟨areaIndex (0,2,9),true,(169507/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 133, 124],⟨areaIndex (1,2,3),true,(41547/125000)⟩⟩, .regular ⟨.polynomial 55,[134, 7, 112],⟨areaIndex (1,3,9),true,(311939/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 8, 109],⟨areaIndex (1,4,9),true,(189573/500000)⟩⟩, .regular ⟨.polynomial 56,[45, 14, 54],⟨areaIndex (1,5,8),true,(22591/62500)⟩⟩,
   .regular ⟨.polynomial 23,[13, 123, 56],⟨areaIndex (2,4,5),true,(50861/125000)⟩⟩, .regular ⟨.polynomial 24,[25, 116, 111],⟨areaIndex (3,5,9),true,(184327/500000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 113, 112],⟨areaIndex (4,5,9),true,(173011/500000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (1,2,5),true,(41547/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(41547/125000)⟩, ⟨areaIndex (4,5,9),true,(173011/500000)⟩, ⟨areaIndex (3,5,9),true,(184327/500000)⟩,
   ⟨areaIndex (2,4,5),true,(50861/125000)⟩, ⟨areaIndex (1,5,8),true,(22591/62500)⟩, ⟨areaIndex (1,4,9),true,(189573/500000)⟩,
   ⟨areaIndex (1,3,9),true,(311939/1000000)⟩, ⟨areaIndex (1,2,3),true,(41547/125000)⟩, ⟨areaIndex (0,2,9),true,(169507/500000)⟩,
   ⟨areaIndex (0,2,8),true,(40323/125000)⟩, ⟨areaIndex (0,2,4),true,(384963/1000000)⟩, ⟨areaIndex (0,1,9),true,(84401/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[111, 138, 24, 47, 43, 7, 135],⟨areaIndex (2,3,7),true,(169903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[112, 139, 25, 48, 10, 31, 130],⟨areaIndex (2,7,8),true,(12949/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[113, 140, 26, 49, 10, 145, 130],⟨areaIndex (2,7,9),true,(152443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[113, 21, 150, 50, 153, 7, 117],⟨areaIndex (5,7,8),true,(126573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[110, 1, 151, 35, 30, 46, 6],⟨areaIndex (3,5,7),true,(116809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[111, 2, 152, 36, 157, 8, 6],⟨areaIndex (4,5,7),true,(176439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[110, 138, 147, 36, 19, 49],⟨areaIndex (0,3,8),true,(15743/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[111, 139, 148, 37, 19, 17, 162],⟨areaIndex (0,4,8),true,(89209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[112, 140, 149, 38, 8, 76],⟨areaIndex (2,5,8),false,(7699/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[113, 141, 150, 39, 48, 12, 132],⟨areaIndex (4,5,8),true,(1397/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,0,5, true⟩,[112, 129, 24, 151, 173, 36, 35],⟨areaIndex (0,5,8),true,(96469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[113, 130, 25, 152, 149, 57, 43],⟨areaIndex (4,7,8),true,(128749/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(128749/1000000)⟩, ⟨areaIndex (0,5,8),true,(96469/1000000)⟩, ⟨areaIndex (4,5,8),true,(1397/8000)⟩,
   ⟨areaIndex (2,5,8),false,(7699/12500)⟩, ⟨areaIndex (0,4,8),true,(89209/500000)⟩, ⟨areaIndex (0,3,8),true,(15743/100000)⟩,
   ⟨areaIndex (4,5,7),true,(176439/1000000)⟩, ⟨areaIndex (3,5,7),true,(116809/500000)⟩, ⟨areaIndex (5,7,8),true,(126573/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(152443/1000000)⟩, ⟨areaIndex (2,7,8),true,(12949/100000)⟩, ⟨areaIndex (2,3,7),true,(169903/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[113, 6, 62, 150, 153, 133, 40],⟨areaIndex (3,7,8),true,(10257/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[81, 8, 140, 12, 56, 40],⟨areaIndex (0,2,7),true,(6771/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[82, 9, 141, 13, 21, 14],⟨areaIndex (1,2,7),true,(39651/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[83, 10, 142, 14, 15, 157],⟨areaIndex (1,5,7),true,(74551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[84, 44, 52, 148, 23, 16],⟨areaIndex (1,2,8),true,(154531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[115, 132, 141, 146, 2, 155, 35],⟨areaIndex (1,7,8),true,(11627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 14, 16, 145, 153, 141, 139],⟨areaIndex (3,4,7),true,(131223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[116, 35, 16, 146, 184, 182, 30],⟨areaIndex (0,1,7),true,(131551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[116, 134, 139, 48, 41, 171, 167],⟨areaIndex (0,7,8),true,(100441/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 8],⟨areaIndex (0,2,3),true,(709861/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 18],⟨areaIndex (2,3,5),true,(735993/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 170, 20],⟨areaIndex (0,2,9),true,(353779/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(353779/1000000)⟩, ⟨areaIndex (2,3,5),true,(735993/1000000)⟩, ⟨areaIndex (0,2,3),true,(709861/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(100441/1000000)⟩, ⟨areaIndex (0,1,7),true,(131551/1000000)⟩, ⟨areaIndex (3,4,7),true,(131223/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(11627/100000)⟩, ⟨areaIndex (1,2,8),true,(154531/1000000)⟩, ⟨areaIndex (1,5,7),true,(74551/500000)⟩,
   ⟨areaIndex (1,2,7),true,(39651/250000)⟩, ⟨areaIndex (0,2,7),true,(6771/62500)⟩, ⟨areaIndex (3,7,8),true,(10257/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[17, 39, 143],⟨areaIndex (0,3,9),true,(21481/62500)⟩⟩, .regular ⟨.polynomial 58,[17, 40, 140],⟨areaIndex (0,4,9),true,(91171/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 167, 158],⟨areaIndex (1,2,3),true,(340531/1000000)⟩⟩, .regular ⟨.polynomial 33,[165, 11, 21],⟨areaIndex (1,4,5),true,(418541/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 10, 24],⟨areaIndex (1,5,8),true,(78389/200000)⟩⟩, .regular ⟨.polynomial 35,[46, 156, 23],⟨areaIndex (2,4,5),true,(426383/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[157, 28, 26],⟨areaIndex (2,5,8),true,(349063/1000000)⟩⟩, .regular ⟨.polynomial 37,[158, 28, 47],⟨areaIndex (2,5,9),true,(374593/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 151, 145],⟨areaIndex (3,7,9),true,(28857/100000)⟩⟩, .regular ⟨.polynomial 39,[23, 148, 147],⟨areaIndex (4,5,9),true,(577/1600)⟩⟩,
   .regular ⟨.polynomial 40,[22, 149, 147],⟨areaIndex (4,7,9),true,(314749/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 162, 62, 34, 103],⟨areaIndex (0,2,7),true,(54261/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(54261/500000)⟩, ⟨areaIndex (4,7,9),true,(314749/1000000)⟩, ⟨areaIndex (4,5,9),true,(577/1600)⟩,
   ⟨areaIndex (3,7,9),true,(28857/100000)⟩, ⟨areaIndex (2,5,9),true,(374593/1000000)⟩, ⟨areaIndex (2,5,8),true,(349063/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(426383/1000000)⟩, ⟨areaIndex (1,5,8),true,(78389/200000)⟩, ⟨areaIndex (1,4,5),true,(418541/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(340531/1000000)⟩, ⟨areaIndex (0,4,9),true,(91171/250000)⟩, ⟨areaIndex (0,3,9),true,(21481/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[9, 5, 36, 168, 104],⟨areaIndex (1,2,8),true,(33027/200000)⟩⟩, .regular ⟨.polynomial 5,[10, 160, 179, 172, 105],⟨areaIndex (1,3,4),true,(225391/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[180, 170, 179, 15, 142],⟨areaIndex (3,5,8),true,(91893/500000)⟩⟩, .regular ⟨.polynomial 42,[202, 16, 65, 39, 142],⟨areaIndex (0,2,5),true,(20991/200000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 163, 192, 17, 106],⟨areaIndex (0,3,5),true,(108471/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 47, 188, 14, 17, 61, 153],⟨areaIndex (2,7,9),true,(76997/500000)⟩⟩,
   .regular ⟨.polynomial 45,[177, 13, 165, 5, 12, 183, 110],⟨areaIndex (1,4,8),true,(181217/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 3, 190, 20, 18, 170, 140],⟨areaIndex (0,3,7),true,(164671/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 4, 191, 14, 18, 171, 141],⟨areaIndex (0,4,7),true,(67157/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 172, 26, 45, 183, 22, 111],⟨areaIndex (1,3,7),true,(184499/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[184, 15, 34, 46, 3, 173, 112],⟨areaIndex (1,7,8),true,(127751/1000000)⟩⟩, .regular ⟨.polynomial 48,[185, 15, 12, 47, 52, 174, 113],⟨areaIndex (1,7,9),true,(3029/12500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3029/12500)⟩, ⟨areaIndex (1,7,8),true,(127751/1000000)⟩, ⟨areaIndex (1,3,7),true,(184499/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(67157/500000)⟩, ⟨areaIndex (0,3,7),true,(164671/1000000)⟩, ⟨areaIndex (1,4,8),true,(181217/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(76997/500000)⟩, ⟨areaIndex (0,3,5),true,(108471/1000000)⟩, ⟨areaIndex (0,2,5),true,(20991/200000)⟩,
   ⟨areaIndex (3,5,8),true,(91893/500000)⟩, ⟨areaIndex (1,3,4),true,(225391/1000000)⟩, ⟨areaIndex (1,2,8),true,(33027/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[21, 42, 25, 186, 48, 29, 151],⟨areaIndex (2,4,7),true,(6967/40000)⟩⟩, .regular ⟨.polynomial 50,[191, 196, 8, 1, 212, 16, 161],⟨areaIndex (5,7,9),true,(134277/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[28, 164, 9, 174, 10, 169, 118],⟨areaIndex (0,8,9),true,(9467/100000)⟩⟩, .regular ⟨.polynomial 17,[24, 165, 193, 175, 51, 170, 119],⟨areaIndex (1,8,9),true,(16561/125000)⟩⟩,
   .regular ⟨.polynomial 18,[32, 8, 6],⟨areaIndex (0,1,3),true,(480721/1000000)⟩⟩, .regular ⟨.polynomial 52,[33, 8, 191],⟨areaIndex (0,1,4),true,(71773/200000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 201, 6],⟨areaIndex (0,1,9),true,(466871/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 10, 6],⟨areaIndex (0,2,4),true,(417011/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 35, 54],⟨areaIndex (0,2,8),true,(338453/1000000)⟩⟩, .regular ⟨.polynomial 20,[21, 204, 15],⟨areaIndex (0,2,9),true,(88879/250000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 199, 190],⟨areaIndex (1,2,3),true,(70227/200000)⟩⟩, .regular ⟨.polynomial 55,[200, 7, 178],⟨areaIndex (1,3,9),true,(39811/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(39811/125000)⟩, ⟨areaIndex (1,2,3),true,(70227/200000)⟩, ⟨areaIndex (0,2,9),true,(88879/250000)⟩,
   ⟨areaIndex (0,2,8),true,(338453/1000000)⟩, ⟨areaIndex (0,2,4),true,(417011/1000000)⟩, ⟨areaIndex (0,1,9),true,(466871/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(71773/200000)⟩, ⟨areaIndex (0,1,3),true,(480721/1000000)⟩, ⟨areaIndex (1,8,9),true,(16561/125000)⟩,
   ⟨areaIndex (0,8,9),true,(9467/100000)⟩, ⟨areaIndex (5,7,9),true,(134277/1000000)⟩, ⟨areaIndex (2,4,7),true,(6967/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[17, 8, 175],⟨areaIndex (1,4,9),true,(81341/200000)⟩⟩, .regular ⟨.polynomial 56,[45, 14, 57],⟨areaIndex (1,5,8),true,(201713/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 189, 56],⟨areaIndex (2,4,5),true,(221807/500000)⟩⟩, .regular ⟨.polynomial 24,[24, 182, 177],⟨areaIndex (3,5,9),true,(184893/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(70227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[176, 203, 20, 45, 43, 6, 200],⟨areaIndex (2,3,7),true,(10757/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[177, 204, 21, 46, 9, 29, 195],⟨areaIndex (2,7,8),true,(67811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[178, 205, 22, 47, 9, 210, 195],⟨areaIndex (2,7,9),true,(39269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[178, 20, 215, 48, 57, 6, 182],⟨areaIndex (5,7,8),true,(16619/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[175, 1, 216, 33, 28, 46, 5],⟨areaIndex (3,5,7),true,(237367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[176, 2, 217, 34, 222, 7, 36],⟨areaIndex (4,5,7),true,(46159/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[175, 203, 212, 34, 18, 49],⟨areaIndex (0,3,8),true,(8073/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(8073/50000)⟩, ⟨areaIndex (4,5,7),true,(46159/250000)⟩, ⟨areaIndex (3,5,7),true,(237367/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(16619/125000)⟩, ⟨areaIndex (2,7,9),true,(39269/250000)⟩, ⟨areaIndex (2,7,8),true,(67811/500000)⟩,
   ⟨areaIndex (2,3,7),true,(10757/31250)⟩, ⟨areaIndex (1,2,5),true,(70227/200000)⟩, ⟨areaIndex (3,5,9),true,(184893/500000)⟩,
   ⟨areaIndex (2,4,5),true,(221807/500000)⟩, ⟨areaIndex (1,5,8),true,(201713/500000)⟩, ⟨areaIndex (1,4,9),true,(81341/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[176, 204, 213, 35, 18, 16, 227],⟨areaIndex (0,4,8),true,(46489/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[177, 205, 214, 36, 8, 141],⟨areaIndex (2,5,8),false,(9584/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[178, 206, 215, 37, 46, 11, 197],⟨areaIndex (4,5,8),true,(23087/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[177, 194, 23, 216, 213, 56, 40],⟨areaIndex (4,7,8),true,(16307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[177, 5, 60, 214, 217, 197, 37],⟨areaIndex (3,7,8),true,(102691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[145, 7, 204, 11, 55, 37],⟨areaIndex (0,2,7),true,(56309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[146, 8, 205, 12, 13, 220],⟨areaIndex (1,5,7),true,(31077/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[147, 9, 206, 13, 147],⟨areaIndex (2,3,7),false,(576633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[148, 41, 49, 212, 21, 15],⟨areaIndex (1,2,8),true,(171139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 4, 14, 213, 41, 40, 232],⟨areaIndex (0,5,8),true,(98767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 13, 15, 209, 217, 205, 203],⟨areaIndex (3,4,7),true,(33329/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[180, 33, 15, 210, 248, 246, 28],⟨areaIndex (0,1,7),true,(17101/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(17101/125000)⟩, ⟨areaIndex (3,4,7),true,(33329/250000)⟩, ⟨areaIndex (0,5,8),true,(98767/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(171139/1000000)⟩, ⟨areaIndex (2,3,7),false,(576633/1000000)⟩, ⟨areaIndex (1,5,7),true,(31077/200000)⟩,
   ⟨areaIndex (0,2,7),true,(56309/500000)⟩, ⟨areaIndex (3,7,8),true,(102691/1000000)⟩, ⟨areaIndex (4,7,8),true,(16307/125000)⟩,
   ⟨areaIndex (4,5,8),true,(23087/125000)⟩, ⟨areaIndex (2,5,8),false,(9584/15625)⟩, ⟨areaIndex (0,4,8),true,(46489/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[180, 198, 203, 45, 40, 235, 231],⟨areaIndex (0,7,8),true,(101163/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 8],⟨areaIndex (0,2,3),true,(44419/62500)⟩⟩,
   .regular ⟨.polynomial 30,[9, 17],⟨areaIndex (2,3,5),true,(742493/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 234, 19],⟨areaIndex (0,2,9),true,(181347/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 37, 207],⟨areaIndex (0,3,9),true,(34913/100000)⟩⟩, .regular ⟨.polynomial 58,[16, 38, 204],⟨areaIndex (0,4,9),true,(186813/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 231, 222],⟨areaIndex (1,2,3),true,(357139/1000000)⟩⟩, .regular ⟨.polynomial 33,[229, 12, 20],⟨areaIndex (1,4,5),true,(433021/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 45, 23],⟨areaIndex (1,5,8),true,(52011/125000)⟩⟩, .regular ⟨.polynomial 35,[44, 220, 22],⟨areaIndex (2,4,5),true,(451811/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[221, 27, 25],⟨areaIndex (2,5,8),true,(180787/500000)⟩⟩, .regular ⟨.polynomial 37,[222, 27, 45],⟨areaIndex (2,5,9),true,(384353/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(384353/1000000)⟩, ⟨areaIndex (2,5,8),true,(180787/500000)⟩, ⟨areaIndex (2,4,5),true,(451811/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(52011/125000)⟩, ⟨areaIndex (1,4,5),true,(433021/1000000)⟩, ⟨areaIndex (1,2,3),true,(357139/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(186813/500000)⟩, ⟨areaIndex (0,3,9),true,(34913/100000)⟩, ⟨areaIndex (0,2,9),true,(181347/500000)⟩,
   ⟨areaIndex (2,3,5),true,(742493/1000000)⟩, ⟨areaIndex (0,2,3),true,(44419/62500)⟩, ⟨areaIndex (0,7,8),true,(101163/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[19, 215, 209],⟨areaIndex (3,7,9),true,(288691/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 212, 211],⟨areaIndex (4,5,9),true,(46337/125000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 213, 211],⟨areaIndex (4,7,9),true,(39557/125000)⟩⟩, .regular ⟨.polynomial 3,[13, 226, 59, 33, 167],⟨areaIndex (0,2,7),true,(22541/200000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 6, 35, 235, 168],⟨areaIndex (1,2,4),true,(71479/250000)⟩⟩, .regular ⟨.polynomial 41,[10, 6, 36, 233, 169],⟨areaIndex (1,2,8),true,(22297/125000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 225, 244, 237, 170],⟨areaIndex (1,3,4),true,(113547/500000)⟩⟩, .regular ⟨.polynomial 6,[245, 235, 244, 16, 207],⟨areaIndex (3,5,8),true,(184667/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[267, 17, 63, 39, 207],⟨areaIndex (0,2,5),true,(54201/500000)⟩⟩, .regular ⟨.polynomial 43,[0, 228, 257, 18, 171],⟨areaIndex (0,3,5),true,(54877/500000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 46, 253, 15, 18, 60, 218],⟨areaIndex (2,7,9),true,(20623/125000)⟩⟩, .regular ⟨.polynomial 45,[242, 14, 230, 5, 13, 248, 175],⟨areaIndex (1,4,8),true,(6019/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(6019/31250)⟩, ⟨areaIndex (2,7,9),true,(20623/125000)⟩, ⟨areaIndex (0,3,5),true,(54877/500000)⟩,
   ⟨areaIndex (0,2,5),true,(54201/500000)⟩, ⟨areaIndex (3,5,8),true,(184667/1000000)⟩, ⟨areaIndex (1,3,4),true,(113547/500000)⟩,
   ⟨areaIndex (1,2,8),true,(22297/125000)⟩, ⟨areaIndex (1,2,4),true,(71479/250000)⟩, ⟨areaIndex (0,2,7),true,(22541/200000)⟩,
   ⟨areaIndex (4,7,9),true,(39557/125000)⟩, ⟨areaIndex (4,5,9),true,(46337/125000)⟩, ⟨areaIndex (3,7,9),true,(288691/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[11, 3, 255, 21, 19, 235, 205],⟨areaIndex (0,3,7),true,(8367/50000)⟩⟩, .regular ⟨.polynomial 60,[10, 4, 256, 15, 19, 236, 206],⟨areaIndex (0,4,7),true,(139941/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 237, 27, 45, 248, 23, 176],⟨areaIndex (1,3,7),true,(18999/100000)⟩⟩, .regular ⟨.polynomial 47,[249, 16, 35, 46, 3, 238, 177],⟨areaIndex (1,7,8),true,(16877/125000)⟩⟩,
   .regular ⟨.polynomial 48,[250, 16, 13, 47, 51, 239, 178],⟨areaIndex (1,7,9),true,(128077/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 42, 26, 251, 48, 30, 216],⟨areaIndex (2,4,7),true,(183947/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[256, 261, 8, 1, 277, 17, 226],⟨areaIndex (5,7,9),true,(13651/100000)⟩⟩, .regular ⟨.polynomial 51,[29, 229, 9, 239, 10, 234, 183],⟨areaIndex (0,8,9),true,(95241/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 230, 24, 240, 51, 231, 182],⟨areaIndex (1,8,9),true,(5521/40000)⟩⟩, .regular ⟨.polynomial 18,[33, 8, 6],⟨areaIndex (0,1,3),true,(247069/500000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 265, 5],⟨areaIndex (0,1,9),true,(242981/500000)⟩⟩, .regular ⟨.polynomial 21,[17, 260, 251],⟨areaIndex (1,2,3),true,(45547/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(45547/125000)⟩, ⟨areaIndex (0,1,9),true,(242981/500000)⟩, ⟨areaIndex (0,1,3),true,(247069/500000)⟩,
   ⟨areaIndex (1,8,9),true,(5521/40000)⟩, ⟨areaIndex (0,8,9),true,(95241/1000000)⟩, ⟨areaIndex (5,7,9),true,(13651/100000)⟩,
   ⟨areaIndex (2,4,7),true,(183947/1000000)⟩, ⟨areaIndex (1,7,9),true,(128077/500000)⟩, ⟨areaIndex (1,7,8),true,(16877/125000)⟩,
   ⟨areaIndex (1,3,7),true,(18999/100000)⟩, ⟨areaIndex (0,4,7),true,(139941/1000000)⟩, ⟨areaIndex (0,3,7),true,(8367/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[261, 3, 239],⟨areaIndex (1,3,9),true,(12961/40000)⟩⟩, .regular ⟨.polynomial 22,[13, 4, 236],⟨areaIndex (1,4,9),true,(423633/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[43, 10, 53],⟨areaIndex (1,5,8),true,(423353/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 250, 52],⟨areaIndex (2,4,5),true,(461583/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[251, 17, 9],⟨areaIndex (2,5,9),true,(197247/500000)⟩⟩, .regular ⟨.polynomial 24,[21, 244, 239],⟨areaIndex (3,5,9),true,(370667/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (1,2,5),true,(45547/125000)⟩⟩, .regular ⟨.polynomial 27,[40],⟨areaIndex (3,4,5),false,(257507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[239, 266, 18, 44, 42, 8, 263],⟨areaIndex (2,3,7),true,(43411/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[239, 16, 276, 45, 47, 6, 243],⟨areaIndex (5,7,8),true,(1363/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[236, 23, 277, 30, 24, 43, 4],⟨areaIndex (3,5,7),true,(240929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[237, 24, 278, 31, 283, 7, 33],⟨areaIndex (4,5,7),true,(190471/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(190471/1000000)⟩, ⟨areaIndex (3,5,7),true,(240929/1000000)⟩, ⟨areaIndex (5,7,8),true,(1363/10000)⟩,
   ⟨areaIndex (2,3,7),true,(43411/125000)⟩, ⟨areaIndex (3,4,5),false,(257507/1000000)⟩, ⟨areaIndex (1,2,5),true,(45547/125000)⟩,
   ⟨areaIndex (3,5,9),true,(370667/1000000)⟩, ⟨areaIndex (2,5,9),true,(197247/500000)⟩, ⟨areaIndex (2,4,5),true,(461583/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(423353/1000000)⟩, ⟨areaIndex (1,4,9),true,(423633/1000000)⟩, ⟨areaIndex (1,3,9),true,(12961/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[236, 264, 273, 30, 14, 46],⟨areaIndex (0,3,8),true,(81697/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[237, 265, 274, 31, 6, 201],⟨areaIndex (2,5,8),false,(30579/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[238, 266, 275, 32, 42, 10, 257],⟨areaIndex (4,5,8),true,(189097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[237, 254, 18, 276, 273, 52, 36],⟨areaIndex (4,7,8),true,(65709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[237, 4, 57, 274, 34, 265, 41],⟨areaIndex (2,7,8),true,(70167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[238, 5, 58, 275, 278, 258, 33],⟨areaIndex (3,7,8),true,(20557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[206, 7, 265, 9, 52, 33],⟨areaIndex (0,2,7),true,(114379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[207, 8, 266, 10, 12, 281],⟨areaIndex (1,5,7),true,(160281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[208, 9, 267, 11, 208],⟨areaIndex (2,3,7),false,(573071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[209, 37, 46, 273, 21, 14],⟨areaIndex (1,2,8),true,(182619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[210, 38, 47, 274, 208, 14],⟨areaIndex (4,5,8),false,(462301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[2, 5, 6, 275, 38, 37, 294],⟨areaIndex (0,5,8),true,(19973/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19973/200000)⟩, ⟨areaIndex (4,5,8),false,(462301/1000000)⟩, ⟨areaIndex (1,2,8),true,(182619/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(573071/1000000)⟩, ⟨areaIndex (1,5,7),true,(160281/1000000)⟩, ⟨areaIndex (0,2,7),true,(114379/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20557/200000)⟩, ⟨areaIndex (2,7,8),true,(70167/500000)⟩, ⟨areaIndex (4,7,8),true,(65709/500000)⟩,
   ⟨areaIndex (4,5,8),true,(189097/1000000)⟩, ⟨areaIndex (2,5,8),false,(30579/50000)⟩, ⟨areaIndex (0,3,8),true,(81697/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[10, 14, 7, 271, 279, 267, 265],⟨areaIndex (3,4,7),true,(33613/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[242, 30, 38, 272, 310, 308, 26],⟨areaIndex (0,1,7),true,(27809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[242, 260, 265, 42, 37, 297, 293],⟨areaIndex (0,7,8),true,(101467/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 9],⟨areaIndex (0,2,3),true,(355551/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 18],⟨areaIndex (2,3,5),true,(149187/200000)⟩⟩, .regular ⟨.polynomial 64,[3, 2, 37],⟨areaIndex (0,1,8),true,(46941/125000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 3, 13],⟨areaIndex (0,2,8),true,(17809/50000)⟩⟩, .regular ⟨.polynomial 57,[12, 298, 44],⟨areaIndex (0,2,9),true,(372363/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 36, 271],⟨areaIndex (0,3,9),true,(70327/200000)⟩⟩, .regular ⟨.polynomial 32,[11, 294, 285],⟨areaIndex (1,2,3),true,(368619/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[292, 14, 22],⟨areaIndex (1,4,5),true,(55469/125000)⟩⟩, .regular ⟨.polynomial 34,[15, 43, 25],⟨areaIndex (1,5,8),true,(431597/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(431597/1000000)⟩, ⟨areaIndex (1,4,5),true,(55469/125000)⟩, ⟨areaIndex (1,2,3),true,(368619/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(70327/200000)⟩, ⟨areaIndex (0,2,9),true,(372363/1000000)⟩, ⟨areaIndex (0,2,8),true,(17809/50000)⟩,
   ⟨areaIndex (0,1,8),true,(46941/125000)⟩, ⟨areaIndex (2,3,5),true,(149187/200000)⟩, ⟨areaIndex (0,2,3),true,(355551/500000)⟩,
   ⟨areaIndex (0,7,8),true,(101467/1000000)⟩, ⟨areaIndex (0,1,7),true,(27809/200000)⟩, ⟨areaIndex (3,4,7),true,(33613/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[42, 283, 24],⟨areaIndex (2,4,5),true,(233709/500000)⟩⟩, .regular ⟨.polynomial 36,[284, 20, 27],⟨areaIndex (2,5,8),true,(184817/500000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 277, 271],⟨areaIndex (3,7,9),true,(57757/200000)⟩⟩, .regular ⟨.polynomial 39,[24, 274, 273],⟨areaIndex (4,5,9),true,(375097/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 275, 273],⟨areaIndex (4,7,9),true,(158709/500000)⟩⟩, .regular ⟨.polynomial 3,[13, 288, 56, 32, 229],⟨areaIndex (0,2,7),true,(5721/50000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 5, 35, 297, 230],⟨areaIndex (1,2,4),true,(6041/20000)⟩⟩, .regular ⟨.polynomial 41,[9, 5, 36, 295, 231],⟨areaIndex (1,2,8),true,(93793/500000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 287, 306, 299, 232],⟨areaIndex (1,3,4),true,(228271/1000000)⟩⟩, .regular ⟨.polynomial 6,[307, 297, 306, 16, 269],⟨areaIndex (3,5,8),true,(92567/500000)⟩⟩,
   .regular ⟨.polynomial 42,[329, 17, 60, 39, 269],⟨areaIndex (0,2,5),true,(110653/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 290, 319, 18, 233],⟨areaIndex (0,3,5),true,(110489/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(110489/1000000)⟩, ⟨areaIndex (0,2,5),true,(110653/1000000)⟩, ⟨areaIndex (3,5,8),true,(92567/500000)⟩,
   ⟨areaIndex (1,3,4),true,(228271/1000000)⟩, ⟨areaIndex (1,2,8),true,(93793/500000)⟩, ⟨areaIndex (1,2,4),true,(6041/20000)⟩,
   ⟨areaIndex (0,2,7),true,(5721/50000)⟩, ⟨areaIndex (4,7,9),true,(158709/500000)⟩, ⟨areaIndex (4,5,9),true,(375097/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(57757/200000)⟩, ⟨areaIndex (2,5,8),true,(184817/500000)⟩, ⟨areaIndex (2,4,5),true,(233709/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 66,[297, 282, 10, 283, 25],⟨areaIndex (2,8,9),true,(46533/500000)⟩⟩, .regular ⟨.polynomial 67,[7, 310, 22, 15, 18, 58, 281],⟨areaIndex (2,7,8),true,(140349/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 49, 317, 16, 18, 59, 282],⟨areaIndex (2,7,9),true,(86177/500000)⟩⟩, .regular ⟨.polynomial 45,[306, 15, 294, 7, 14, 312, 239],⟨areaIndex (1,4,8),true,(199923/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[60, 5, 25, 45, 22, 299, 38],⟨areaIndex (0,1,7),true,(70993/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 6, 320, 24, 20, 300, 270],⟨areaIndex (0,3,7),true,(42217/250000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 301, 29, 47, 312, 25, 240],⟨areaIndex (1,3,7),true,(193609/1000000)⟩⟩, .regular ⟨.polynomial 47,[313, 17, 39, 48, 3, 302, 241],⟨areaIndex (1,7,8),true,(139881/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[314, 51, 15, 49, 54, 303, 242],⟨areaIndex (1,7,9),true,(265943/1000000)⟩⟩, .regular ⟨.polynomial 49,[23, 45, 28, 315, 50, 32, 280],⟨areaIndex (2,4,7),true,(190797/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[320, 325, 10, 1, 341, 19, 290],⟨areaIndex (5,7,9),true,(6903/50000)⟩⟩, .regular ⟨.polynomial 51,[31, 293, 11, 10, 12, 298, 247],⟨areaIndex (0,8,9),true,(23899/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(23899/250000)⟩, ⟨areaIndex (5,7,9),true,(6903/50000)⟩, ⟨areaIndex (2,4,7),true,(190797/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(265943/1000000)⟩, ⟨areaIndex (1,7,8),true,(139881/1000000)⟩, ⟨areaIndex (1,3,7),true,(193609/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(42217/250000)⟩, ⟨areaIndex (0,1,7),true,(70993/500000)⟩, ⟨areaIndex (1,4,8),true,(199923/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(86177/500000)⟩, ⟨areaIndex (2,7,8),true,(140349/1000000)⟩, ⟨areaIndex (2,8,9),true,(46533/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 62,[17, 294, 25, 11, 53, 295, 246],⟨areaIndex (1,8,9),true,(143239/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 7, 6],⟨areaIndex (0,1,3),true,(504463/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 323, 314],⟨areaIndex (1,2,3),true,(186793/500000)⟩⟩, .regular ⟨.polynomial 55,[324, 2, 302],⟨areaIndex (1,3,9),true,(329239/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 3, 299],⟨areaIndex (1,4,9),true,(218081/500000)⟩⟩, .regular ⟨.polynomial 56,[45, 9, 55],⟨areaIndex (1,5,8),true,(218231/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 313, 54],⟨areaIndex (2,4,5),true,(118567/250000)⟩⟩, .regular ⟨.polynomial 69,[314, 17, 57],⟨areaIndex (2,5,8),true,(369649/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[315, 17, 9],⟨areaIndex (2,5,9),true,(201707/500000)⟩⟩, .regular ⟨.polynomial 24,[23, 308, 303],⟨areaIndex (3,5,9),true,(185567/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(186793/500000)⟩⟩, .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(50813/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(50813/200000)⟩, ⟨areaIndex (1,2,5),true,(186793/500000)⟩, ⟨areaIndex (3,5,9),true,(185567/500000)⟩,
   ⟨areaIndex (2,5,9),true,(201707/500000)⟩, ⟨areaIndex (2,5,8),true,(369649/1000000)⟩, ⟨areaIndex (2,4,5),true,(118567/250000)⟩,
   ⟨areaIndex (1,5,8),true,(218231/500000)⟩, ⟨areaIndex (1,4,9),true,(218081/500000)⟩, ⟨areaIndex (1,3,9),true,(329239/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(186793/500000)⟩, ⟨areaIndex (0,1,3),true,(504463/1000000)⟩, ⟨areaIndex (1,8,9),true,(143239/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[302, 15, 339, 19, 48, 6, 306],⟨areaIndex (5,7,8),true,(17301/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[299, 22, 340, 31, 25, 44, 3],⟨areaIndex (3,5,7),true,(121329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[300, 23, 341, 32, 346, 7, 34],⟨areaIndex (4,5,7),true,(193681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[299, 327, 336, 31, 13, 47],⟨areaIndex (0,3,8),true,(10303/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[300, 328, 337, 32, 5, 264],⟨areaIndex (2,5,8),false,(610331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[301, 329, 338, 33, 42, 10, 320],⟨areaIndex (4,5,8),true,(12017/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[300, 317, 17, 339, 336, 53, 37],⟨areaIndex (4,7,8),true,(33023/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[300, 4, 59, 337, 16, 334, 50],⟨areaIndex (2,3,7),true,(349871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[301, 5, 60, 338, 36, 329, 12],⟨areaIndex (2,7,8),true,(71779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[302, 6, 61, 339, 342, 322, 35],⟨areaIndex (3,7,8),true,(51417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[270, 8, 329, 2, 54, 35],⟨areaIndex (0,2,7),true,(115597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[271, 9, 330, 3, 12, 345],⟨areaIndex (1,5,7),true,(2043/12500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(2043/12500)⟩, ⟨areaIndex (0,2,7),true,(115597/1000000)⟩, ⟨areaIndex (3,7,8),true,(51417/500000)⟩,
   ⟨areaIndex (2,7,8),true,(71779/500000)⟩, ⟨areaIndex (2,3,7),true,(349871/1000000)⟩, ⟨areaIndex (4,7,8),true,(33023/250000)⟩,
   ⟨areaIndex (4,5,8),true,(12017/62500)⟩, ⟨areaIndex (2,5,8),false,(610331/1000000)⟩, ⟨areaIndex (0,3,8),true,(10303/62500)⟩,
   ⟨areaIndex (4,5,7),true,(193681/1000000)⟩, ⟨areaIndex (3,5,7),true,(121329/500000)⟩, ⟨areaIndex (5,7,8),true,(17301/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[272, 10, 331, 4, 272],⟨areaIndex (2,3,7),false,(285671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[273, 39, 17, 337, 22, 14],⟨areaIndex (1,2,8),true,(190561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[274, 40, 18, 338, 272, 14],⟨areaIndex (4,5,8),false,(114193/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[2, 5, 6, 339, 40, 39, 358],⟨areaIndex (0,5,8),true,(100571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 15, 7, 335, 343, 331, 329],⟨areaIndex (3,4,7),true,(6759/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[305, 323, 328, 43, 35, 360, 356],⟨areaIndex (0,7,8),true,(101641/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 8],⟨areaIndex (0,2,3),true,(28453/40000)⟩⟩, .regular ⟨.polynomial 30,[9, 18],⟨areaIndex (2,3,5),true,(187023/250000)⟩⟩,
   .regular ⟨.polynomial 64,[39, 2, 36],⟨areaIndex (0,1,8),true,(95877/250000)⟩⟩, .regular ⟨.polynomial 65,[10, 3, 12],⟨areaIndex (0,2,8),true,(90199/250000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 361, 43],⟨areaIndex (0,2,9),true,(380951/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 35, 334],⟨areaIndex (0,3,9),true,(88361/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(88361/250000)⟩, ⟨areaIndex (0,2,9),true,(380951/1000000)⟩, ⟨areaIndex (0,2,8),true,(90199/250000)⟩,
   ⟨areaIndex (0,1,8),true,(95877/250000)⟩, ⟨areaIndex (2,3,5),true,(187023/250000)⟩, ⟨areaIndex (0,2,3),true,(28453/40000)⟩,
   ⟨areaIndex (0,7,8),true,(101641/1000000)⟩, ⟨areaIndex (3,4,7),true,(6759/50000)⟩, ⟨areaIndex (0,5,8),true,(100571/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(114193/250000)⟩, ⟨areaIndex (1,2,8),true,(190561/1000000)⟩, ⟨areaIndex (2,3,7),false,(285671/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[10, 357, 348],⟨areaIndex (1,2,3),true,(376561/1000000)⟩⟩, .regular ⟨.polynomial 33,[355, 13, 22],⟨areaIndex (1,4,5),true,(450121/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 42, 25],⟨areaIndex (1,5,8),true,(441729/1000000)⟩⟩, .regular ⟨.polynomial 35,[41, 346, 24],⟨areaIndex (2,4,5),true,(238739/500000)⟩⟩,
   .regular ⟨.polynomial 36,[347, 19, 27],⟨areaIndex (2,5,8),true,(187483/500000)⟩⟩, .regular ⟨.polynomial 38,[19, 340, 334],⟨areaIndex (3,7,9),true,(144417/500000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 337, 336],⟨areaIndex (4,5,9),true,(11821/31250)⟩⟩, .regular ⟨.polynomial 40,[24, 338, 336],⟨areaIndex (4,7,9),true,(79523/250000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 351, 57, 24, 292],⟨areaIndex (0,2,7),true,(5781/50000)⟩⟩, .regular ⟨.polynomial 61,[8, 5, 34, 360, 293],⟨areaIndex (1,2,4),true,(313153/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 5, 35, 358, 294],⟨areaIndex (1,2,8),true,(193981/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 350, 369, 362, 295],⟨areaIndex (1,3,4),true,(45817/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(45817/200000)⟩, ⟨areaIndex (1,2,8),true,(193981/1000000)⟩, ⟨areaIndex (1,2,4),true,(313153/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5781/50000)⟩, ⟨areaIndex (4,7,9),true,(79523/250000)⟩, ⟨areaIndex (4,5,9),true,(11821/31250)⟩,
   ⟨areaIndex (3,7,9),true,(144417/500000)⟩, ⟨areaIndex (2,5,8),true,(187483/500000)⟩, ⟨areaIndex (2,4,5),true,(238739/500000)⟩,
   ⟨areaIndex (1,5,8),true,(441729/1000000)⟩, ⟨areaIndex (1,4,5),true,(450121/1000000)⟩, ⟨areaIndex (1,2,3),true,(376561/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[370, 360, 369, 16, 332],⟨areaIndex (3,5,8),true,(185427/1000000)⟩⟩, .regular ⟨.polynomial 42,[392, 17, 61, 38, 332],⟨areaIndex (0,2,5),true,(28039/250000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 353, 382, 18, 296],⟨areaIndex (0,3,5),true,(110961/1000000)⟩⟩, .regular ⟨.polynomial 66,[360, 345, 10, 346, 24],⟨areaIndex (2,8,9),true,(95279/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 373, 22, 15, 18, 57, 344],⟨areaIndex (2,7,8),true,(36047/250000)⟩⟩, .regular ⟨.polynomial 59,[8, 49, 380, 16, 18, 58, 345],⟨areaIndex (2,7,9),true,(22263/125000)⟩⟩,
   .regular ⟨.polynomial 45,[369, 15, 357, 7, 14, 375, 302],⟨areaIndex (1,4,8),true,(204727/1000000)⟩⟩, .regular ⟨.polynomial 68,[59, 5, 25, 44, 22, 362, 38],⟨areaIndex (0,1,7),true,(146357/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 6, 383, 24, 20, 363, 333],⟨areaIndex (0,3,7),true,(169887/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 364, 28, 46, 375, 25, 303],⟨areaIndex (1,3,7),true,(196087/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[376, 17, 39, 47, 3, 365, 304],⟨areaIndex (1,7,8),true,(8951/62500)⟩⟩, .regular ⟨.polynomial 48,[377, 50, 15, 48, 54, 366, 305],⟨areaIndex (1,7,9),true,(136557/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(136557/500000)⟩, ⟨areaIndex (1,7,8),true,(8951/62500)⟩, ⟨areaIndex (1,3,7),true,(196087/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(169887/1000000)⟩, ⟨areaIndex (0,1,7),true,(146357/1000000)⟩, ⟨areaIndex (1,4,8),true,(204727/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(22263/125000)⟩, ⟨areaIndex (2,7,8),true,(36047/250000)⟩, ⟨areaIndex (2,8,9),true,(95279/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(110961/1000000)⟩, ⟨areaIndex (0,2,5),true,(28039/250000)⟩, ⟨areaIndex (3,5,8),true,(185427/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 49,[23, 45, 28, 378, 49, 31, 343],⟨areaIndex (2,4,7),true,(97641/500000)⟩⟩, .regular ⟨.polynomial 50,[383, 388, 10, 1, 404, 19, 353],⟨areaIndex (5,7,9),true,(139183/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 356, 11, 10, 12, 361, 310],⟨areaIndex (0,8,9),true,(24023/250000)⟩⟩, .regular ⟨.polynomial 62,[17, 357, 25, 11, 52, 358, 309],⟨areaIndex (1,8,9),true,(148063/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 7, 6],⟨areaIndex (0,1,3),true,(512331/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 386, 377],⟨areaIndex (1,2,3),true,(379981/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[387, 2, 365],⟨areaIndex (1,3,9),true,(334063/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 3, 362],⟨areaIndex (1,4,9),true,(44579/100000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 9, 55],⟨areaIndex (1,5,8),true,(55633/125000)⟩⟩, .regular ⟨.polynomial 23,[8, 376, 54],⟨areaIndex (2,4,5),true,(481963/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[377, 17, 57],⟨areaIndex (2,5,8),true,(93899/250000)⟩⟩, .regular ⟨.polynomial 63,[378, 17, 9],⟨areaIndex (2,5,9),true,(410287/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(410287/1000000)⟩, ⟨areaIndex (2,5,8),true,(93899/250000)⟩, ⟨areaIndex (2,4,5),true,(481963/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(55633/125000)⟩, ⟨areaIndex (1,4,9),true,(44579/100000)⟩, ⟨areaIndex (1,3,9),true,(334063/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(379981/1000000)⟩, ⟨areaIndex (0,1,3),true,(512331/1000000)⟩, ⟨areaIndex (1,8,9),true,(148063/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(24023/250000)⟩, ⟨areaIndex (5,7,9),true,(139183/1000000)⟩, ⟨areaIndex (2,4,7),true,(97641/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 24,[23, 371, 366],⟨areaIndex (3,5,9),true,(371427/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(379981/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(62977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[365, 15, 402, 19, 47, 6, 369],⟨areaIndex (5,7,8),true,(13981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[362, 22, 403, 31, 25, 44, 3],⟨areaIndex (3,5,7),true,(243797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[363, 23, 404, 32, 409, 7, 34],⟨areaIndex (4,5,7),true,(195793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[362, 390, 399, 31, 13, 47],⟨areaIndex (0,3,8),true,(33189/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[363, 391, 400, 32, 5, 327],⟨areaIndex (2,5,8),false,(76183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[364, 392, 401, 33, 42, 10, 383],⟨areaIndex (4,5,8),true,(9709/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[363, 380, 17, 402, 399, 52, 37],⟨areaIndex (4,7,8),true,(16579/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[363, 4, 58, 400, 16, 397, 50],⟨areaIndex (2,3,7),true,(351767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[364, 5, 59, 401, 36, 392, 12],⟨areaIndex (2,7,8),true,(7293/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(7293/50000)⟩, ⟨areaIndex (2,3,7),true,(351767/1000000)⟩, ⟨areaIndex (4,7,8),true,(16579/125000)⟩,
   ⟨areaIndex (4,5,8),true,(9709/50000)⟩, ⟨areaIndex (2,5,8),false,(76183/125000)⟩, ⟨areaIndex (0,3,8),true,(33189/200000)⟩,
   ⟨areaIndex (4,5,7),true,(195793/1000000)⟩, ⟨areaIndex (3,5,7),true,(243797/1000000)⟩, ⟨areaIndex (5,7,8),true,(13981/100000)⟩,
   ⟨areaIndex (3,4,5),false,(62977/250000)⟩, ⟨areaIndex (1,2,5),true,(379981/1000000)⟩, ⟨areaIndex (3,5,9),true,(371427/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[365, 6, 60, 402, 405, 385, 35],⟨areaIndex (3,7,8),true,(51433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[333, 8, 392, 2, 54, 35],⟨areaIndex (0,2,7),true,(58217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[334, 9, 393, 3, 12, 408],⟨areaIndex (1,5,7),true,(41407/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[335, 10, 394, 4, 335],⟨areaIndex (2,3,7),false,(570203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[336, 39, 17, 400, 22, 14],⟨areaIndex (1,2,8),true,(98157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[337, 40, 18, 401, 335, 14],⟨areaIndex (4,5,8),false,(452817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[2, 5, 6, 402, 40, 39, 421],⟨areaIndex (0,5,8),true,(2021/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 15, 7, 398, 406, 394, 392],⟨areaIndex (3,4,7),true,(33917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[368, 386, 391, 43, 35, 423, 419],⟨areaIndex (0,7,8),true,(101757/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 8],⟨areaIndex (0,2,3),true,(711473/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 18],⟨areaIndex (2,3,5),true,(374763/500000)⟩⟩, .regular ⟨.polynomial 64,[39, 2, 36],⟨areaIndex (0,1,8),true,(39133/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(39133/100000)⟩, ⟨areaIndex (2,3,5),true,(374763/500000)⟩, ⟨areaIndex (0,2,3),true,(711473/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101757/1000000)⟩, ⟨areaIndex (3,4,7),true,(33917/250000)⟩, ⟨areaIndex (0,5,8),true,(2021/20000)⟩,
   ⟨areaIndex (4,5,8),false,(452817/1000000)⟩, ⟨areaIndex (1,2,8),true,(98157/500000)⟩, ⟨areaIndex (2,3,7),false,(570203/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(41407/250000)⟩, ⟨areaIndex (0,2,7),true,(58217/500000)⟩, ⟨areaIndex (3,7,8),true,(51433/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 65,[10, 3, 12],⟨areaIndex (0,2,8),true,(364051/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 424, 43],⟨areaIndex (0,2,9),true,(193769/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 35, 397],⟨areaIndex (0,3,9),true,(355037/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 420, 411],⟨areaIndex (1,2,3),true,(191157/500000)⟩⟩,
   .regular ⟨.polynomial 33,[418, 13, 22],⟨areaIndex (1,4,5),true,(454421/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 42, 25],⟨areaIndex (1,5,8),true,(224327/500000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 409, 24],⟨areaIndex (2,4,5),true,(19363/40000)⟩⟩, .regular ⟨.polynomial 36,[410, 19, 27],⟨areaIndex (2,5,8),true,(37867/100000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 403, 397],⟨areaIndex (3,7,9),true,(144433/500000)⟩⟩, .regular ⟨.polynomial 39,[24, 400, 399],⟨areaIndex (4,5,9),true,(19009/50000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 401, 399],⟨areaIndex (4,7,9),true,(39829/125000)⟩⟩, .regular ⟨.polynomial 3,[13, 414, 57, 24, 355],⟨areaIndex (0,2,7),true,(116449/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(116449/1000000)⟩, ⟨areaIndex (4,7,9),true,(39829/125000)⟩, ⟨areaIndex (4,5,9),true,(19009/50000)⟩,
   ⟨areaIndex (3,7,9),true,(144433/500000)⟩, ⟨areaIndex (2,5,8),true,(37867/100000)⟩, ⟨areaIndex (2,4,5),true,(19363/40000)⟩,
   ⟨areaIndex (1,5,8),true,(224327/500000)⟩, ⟨areaIndex (1,4,5),true,(454421/1000000)⟩, ⟨areaIndex (1,2,3),true,(191157/500000)⟩,
   ⟨areaIndex (0,3,9),true,(355037/1000000)⟩, ⟨areaIndex (0,2,9),true,(193769/500000)⟩, ⟨areaIndex (0,2,8),true,(364051/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 61,[8, 5, 34, 423, 356],⟨areaIndex (1,2,4),true,(320929/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 5, 35, 421, 357],⟨areaIndex (1,2,8),true,(12411/62500)⟩⟩,
   .regular ⟨.polynomial 5,[10, 413, 432, 425, 358],⟨areaIndex (1,3,4),true,(9187/40000)⟩⟩, .regular ⟨.polynomial 6,[433, 423, 432, 16, 395],⟨areaIndex (3,5,8),true,(185621/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[455, 17, 61, 38, 395],⟨areaIndex (0,2,5),true,(113187/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 416, 445, 18, 359],⟨areaIndex (0,3,5),true,(111279/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[423, 408, 10, 409, 24],⟨areaIndex (2,8,9),true,(12109/125000)⟩⟩, .regular ⟨.polynomial 67,[7, 436, 22, 15, 18, 57, 407],⟨areaIndex (2,7,8),true,(146903/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 49, 443, 16, 18, 58, 408],⟨areaIndex (2,7,9),true,(182477/1000000)⟩⟩, .regular ⟨.polynomial 45,[432, 15, 420, 7, 14, 438, 365],⟨areaIndex (1,4,8),true,(41601/200000)⟩⟩,
   .regular ⟨.polynomial 68,[59, 5, 25, 44, 22, 425, 38],⟨areaIndex (0,1,7),true,(149753/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 6, 446, 24, 20, 426, 396],⟨areaIndex (0,3,7),true,(170621/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(170621/1000000)⟩, ⟨areaIndex (0,1,7),true,(149753/1000000)⟩, ⟨areaIndex (1,4,8),true,(41601/200000)⟩,
   ⟨areaIndex (2,7,9),true,(182477/1000000)⟩, ⟨areaIndex (2,7,8),true,(146903/1000000)⟩, ⟨areaIndex (2,8,9),true,(12109/125000)⟩,
   ⟨areaIndex (0,3,5),true,(111279/1000000)⟩, ⟨areaIndex (0,2,5),true,(113187/1000000)⟩, ⟨areaIndex (3,5,8),true,(185621/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(9187/40000)⟩, ⟨areaIndex (1,2,8),true,(12411/62500)⟩, ⟨areaIndex (1,2,4),true,(320929/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 46,[9, 427, 28, 46, 438, 25, 366],⟨areaIndex (1,3,7),true,(49451/250000)⟩⟩, .regular ⟨.polynomial 47,[439, 17, 39, 47, 3, 428, 367],⟨areaIndex (1,7,8),true,(145573/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[440, 50, 15, 48, 54, 429, 368],⟨areaIndex (1,7,9),true,(69587/250000)⟩⟩, .regular ⟨.polynomial 49,[23, 45, 28, 441, 49, 31, 406],⟨areaIndex (2,4,7),true,(198423/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[446, 451, 10, 1, 467, 19, 416],⟨areaIndex (5,7,9),true,(139999/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 419, 11, 10, 12, 424, 373],⟨areaIndex (0,8,9),true,(48221/500000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 420, 25, 11, 52, 421, 372],⟨areaIndex (1,8,9),true,(151463/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 7, 6],⟨areaIndex (0,1,3),true,(259089/500000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 449, 440],⟨areaIndex (1,2,3),true,(6009/15625)⟩⟩, .regular ⟨.polynomial 55,[450, 2, 428],⟨areaIndex (1,3,9),true,(337463/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 3, 425],⟨areaIndex (1,4,9),true,(113117/250000)⟩⟩, .regular ⟨.polynomial 56,[44, 9, 55],⟨areaIndex (1,5,8),true,(451011/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(451011/1000000)⟩, ⟨areaIndex (1,4,9),true,(113117/250000)⟩, ⟨areaIndex (1,3,9),true,(337463/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6009/15625)⟩, ⟨areaIndex (0,1,3),true,(259089/500000)⟩, ⟨areaIndex (1,8,9),true,(151463/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(48221/500000)⟩, ⟨areaIndex (5,7,9),true,(139999/1000000)⟩, ⟨areaIndex (2,4,7),true,(198423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(69587/250000)⟩, ⟨areaIndex (1,7,8),true,(145573/1000000)⟩, ⟨areaIndex (1,3,7),true,(49451/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[8, 439, 54],⟨areaIndex (2,4,5),true,(30451/62500)⟩⟩, .regular ⟨.polynomial 69,[440, 17, 57],⟨areaIndex (2,5,8),true,(379713/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[441, 17, 9],⟨areaIndex (2,5,9),true,(103869/250000)⟩⟩, .regular ⟨.polynomial 24,[23, 434, 429],⟨areaIndex (3,5,9),true,(371621/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(6009/15625)⟩⟩, .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(125237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[428, 15, 465, 19, 47, 6, 432],⟨areaIndex (5,7,8),true,(70393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[425, 22, 466, 31, 25, 44, 3],⟨areaIndex (3,5,7),true,(30571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[426, 23, 467, 32, 472, 7, 34],⟨areaIndex (4,5,7),true,(197201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[425, 453, 462, 31, 13, 47],⟨areaIndex (0,3,8),true,(83379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[426, 454, 463, 32, 5, 390],⟨areaIndex (2,5,8),false,(608841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[427, 455, 464, 33, 42, 10, 446],⟨areaIndex (4,5,8),true,(7819/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(7819/40000)⟩, ⟨areaIndex (2,5,8),false,(608841/1000000)⟩, ⟨areaIndex (0,3,8),true,(83379/500000)⟩,
   ⟨areaIndex (4,5,7),true,(197201/1000000)⟩, ⟨areaIndex (3,5,7),true,(30571/125000)⟩, ⟨areaIndex (5,7,8),true,(70393/500000)⟩,
   ⟨areaIndex (3,4,5),false,(125237/500000)⟩, ⟨areaIndex (1,2,5),true,(6009/15625)⟩, ⟨areaIndex (3,5,9),true,(371621/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(103869/250000)⟩, ⟨areaIndex (2,5,8),true,(379713/1000000)⟩, ⟨areaIndex (2,4,5),true,(30451/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[426, 443, 17, 465, 462, 52, 37],⟨areaIndex (4,7,8),true,(66511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[426, 4, 58, 463, 16, 460, 50],⟨areaIndex (2,3,7),true,(88281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[427, 5, 59, 464, 36, 455, 12],⟨areaIndex (2,7,8),true,(73751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[428, 6, 60, 465, 468, 448, 35],⟨areaIndex (3,7,8),true,(51443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[396, 8, 455, 2, 54, 35],⟨areaIndex (0,2,7),true,(58509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[397, 9, 456, 3, 12, 471],⟨areaIndex (1,5,7),true,(16719/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[398, 10, 457, 4, 398],⟨areaIndex (2,3,7),false,(71179/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[399, 39, 17, 463, 22, 14],⟨areaIndex (1,2,8),true,(100217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[400, 40, 18, 464, 398, 14],⟨areaIndex (4,5,8),false,(56261/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[2, 5, 6, 465, 40, 39, 484],⟨areaIndex (0,5,8),true,(50691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 15, 7, 461, 469, 457, 455],⟨areaIndex (3,4,7),true,(136009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[431, 449, 454, 43, 35, 486, 482],⟨areaIndex (0,7,8),true,(1273/12500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1273/12500)⟩, ⟨areaIndex (3,4,7),true,(136009/1000000)⟩, ⟨areaIndex (0,5,8),true,(50691/500000)⟩,
   ⟨areaIndex (4,5,8),false,(56261/125000)⟩, ⟨areaIndex (1,2,8),true,(100217/500000)⟩, ⟨areaIndex (2,3,7),false,(71179/125000)⟩,
   ⟨areaIndex (1,5,7),true,(16719/100000)⟩, ⟨areaIndex (0,2,7),true,(58509/500000)⟩, ⟨areaIndex (3,7,8),true,(51443/500000)⟩,
   ⟨areaIndex (2,7,8),true,(73751/500000)⟩, ⟨areaIndex (2,3,7),true,(88281/250000)⟩, ⟨areaIndex (4,7,8),true,(66511/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 29,[0, 8],⟨areaIndex (0,2,3),true,(88947/125000)⟩⟩, .regular ⟨.polynomial 30,[9, 18],⟨areaIndex (2,3,5),true,(375261/500000)⟩⟩,
   .regular ⟨.polynomial 64,[39, 2, 36],⟨areaIndex (0,1,8),true,(198583/500000)⟩⟩, .regular ⟨.polynomial 65,[10, 3, 12],⟨areaIndex (0,2,8),true,(9159/25000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 487, 43],⟨areaIndex (0,2,9),true,(78499/200000)⟩⟩, .regular ⟨.polynomial 31,[19, 35, 460],⟨areaIndex (0,3,9),true,(1781/5000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 483, 474],⟨areaIndex (1,2,3),true,(193217/500000)⟩⟩, .regular ⟨.polynomial 33,[481, 13, 22],⟨areaIndex (1,4,5),true,(457391/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 42, 25],⟨areaIndex (1,5,8),true,(453549/1000000)⟩⟩, .regular ⟨.polynomial 35,[41, 472, 24],⟨areaIndex (2,4,5),true,(30539/62500)⟩⟩,
   .regular ⟨.polynomial 36,[473, 19, 27],⟨areaIndex (2,5,8),true,(47661/125000)⟩⟩, .regular ⟨.polynomial 38,[19, 466, 460],⟨areaIndex (3,7,9),true,(144443/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(144443/500000)⟩, ⟨areaIndex (2,5,8),true,(47661/125000)⟩, ⟨areaIndex (2,4,5),true,(30539/62500)⟩,
   ⟨areaIndex (1,5,8),true,(453549/1000000)⟩, ⟨areaIndex (1,4,5),true,(457391/1000000)⟩, ⟨areaIndex (1,2,3),true,(193217/500000)⟩,
   ⟨areaIndex (0,3,9),true,(1781/5000)⟩, ⟨areaIndex (0,2,9),true,(78499/200000)⟩, ⟨areaIndex (0,2,8),true,(9159/25000)⟩,
   ⟨areaIndex (0,1,8),true,(198583/500000)⟩, ⟨areaIndex (2,3,5),true,(375261/500000)⟩, ⟨areaIndex (0,2,3),true,(88947/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 39,[24, 463, 462],⟨areaIndex (4,5,9),true,(15259/40000)⟩⟩, .regular ⟨.polynomial 40,[24, 464, 462],⟨areaIndex (4,7,9),true,(159511/500000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 477, 57, 24, 418],⟨areaIndex (0,2,7),true,(117029/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 5, 34, 486, 419],⟨areaIndex (1,2,4),true,(4081/12500)⟩⟩,
   .regular ⟨.polynomial 41,[9, 5, 35, 484, 420],⟨areaIndex (1,2,8),true,(201883/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 476, 495, 488, 421],⟨areaIndex (1,3,4),true,(115049/500000)⟩⟩,
   .regular ⟨.polynomial 6,[496, 486, 495, 16, 458],⟨areaIndex (3,5,8),true,(46439/250000)⟩⟩, .regular ⟨.polynomial 42,[518, 17, 61, 38, 458],⟨areaIndex (0,2,5),true,(113921/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 479, 508, 18, 422],⟨areaIndex (0,3,5),true,(55751/500000)⟩⟩, .regular ⟨.polynomial 66,[486, 471, 10, 472, 24],⟨areaIndex (2,8,9),true,(49/500)⟩⟩,
   .regular ⟨.polynomial 67,[7, 499, 22, 15, 18, 57, 470],⟨areaIndex (2,7,8),true,(37207/250000)⟩⟩, .regular ⟨.polynomial 59,[8, 49, 506, 16, 18, 58, 471],⟨areaIndex (2,7,9),true,(37131/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(37131/200000)⟩, ⟨areaIndex (2,7,8),true,(37207/250000)⟩, ⟨areaIndex (2,8,9),true,(49/500)⟩,
   ⟨areaIndex (0,3,5),true,(55751/500000)⟩, ⟨areaIndex (0,2,5),true,(113921/1000000)⟩, ⟨areaIndex (3,5,8),true,(46439/250000)⟩,
   ⟨areaIndex (1,3,4),true,(115049/500000)⟩, ⟨areaIndex (1,2,8),true,(201883/1000000)⟩, ⟨areaIndex (1,2,4),true,(4081/12500)⟩,
   ⟨areaIndex (0,2,7),true,(117029/1000000)⟩, ⟨areaIndex (4,7,9),true,(159511/500000)⟩, ⟨areaIndex (4,5,9),true,(15259/40000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 45,[495, 15, 483, 7, 14, 501, 428],⟨areaIndex (1,4,8),true,(52579/250000)⟩⟩, .regular ⟨.polynomial 68,[59, 5, 25, 44, 22, 488, 38],⟨areaIndex (0,1,7),true,(19029/125000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 6, 509, 24, 20, 489, 459],⟨areaIndex (0,3,7),true,(21393/125000)⟩⟩, .regular ⟨.polynomial 46,[9, 490, 28, 46, 501, 25, 429],⟨areaIndex (1,3,7),true,(199033/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[502, 17, 39, 47, 3, 491, 430],⟨areaIndex (1,7,8),true,(73631/500000)⟩⟩, .regular ⟨.polynomial 48,[503, 50, 15, 48, 54, 492, 431],⟨areaIndex (1,7,9),true,(282117/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 45, 28, 504, 49, 31, 469],⟨areaIndex (2,4,7),true,(200647/1000000)⟩⟩, .regular ⟨.polynomial 50,[509, 514, 10, 1, 530, 19, 479],⟨areaIndex (5,7,9),true,(70293/500000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 482, 11, 10, 12, 487, 436],⟨areaIndex (0,8,9),true,(9669/100000)⟩⟩, .regular ⟨.polynomial 62,[17, 483, 25, 11, 52, 484, 435],⟨areaIndex (1,8,9),true,(76943/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 7, 6],⟨areaIndex (0,1,3),true,(522409/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 512, 503],⟨areaIndex (1,2,3),true,(387883/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(387883/1000000)⟩, ⟨areaIndex (0,1,3),true,(522409/1000000)⟩, ⟨areaIndex (1,8,9),true,(76943/500000)⟩,
   ⟨areaIndex (0,8,9),true,(9669/100000)⟩, ⟨areaIndex (5,7,9),true,(70293/500000)⟩, ⟨areaIndex (2,4,7),true,(200647/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(282117/1000000)⟩, ⟨areaIndex (1,7,8),true,(73631/500000)⟩, ⟨areaIndex (1,3,7),true,(199033/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(21393/125000)⟩, ⟨areaIndex (0,1,7),true,(19029/125000)⟩, ⟨areaIndex (1,4,8),true,(52579/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 55,[513, 2, 491],⟨areaIndex (1,3,9),true,(169943/500000)⟩⟩, .regular ⟨.polynomial 22,[12, 3, 488],⟨areaIndex (1,4,9),true,(228601/500000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 9, 55],⟨areaIndex (1,5,8),true,(227619/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 502, 54],⟨areaIndex (2,4,5),true,(15339/31250)⟩⟩,
   .regular ⟨.polynomial 69,[503, 17, 57],⟨areaIndex (2,5,8),true,(191307/500000)⟩⟩, .regular ⟨.polynomial 63,[504, 17, 9],⟨areaIndex (2,5,9),true,(419241/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 497, 492],⟨areaIndex (3,5,9),true,(92939/250000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(387883/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(124739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[491, 15, 528, 19, 47, 6, 495],⟨areaIndex (5,7,8),true,(141481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[488, 22, 529, 31, 25, 44, 3],⟨areaIndex (3,5,7),true,(245107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[489, 23, 530, 32, 535, 7, 34],⟨areaIndex (4,5,7),true,(6193/31250)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(6193/31250)⟩, ⟨areaIndex (3,5,7),true,(245107/1000000)⟩, ⟨areaIndex (5,7,8),true,(141481/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(124739/500000)⟩, ⟨areaIndex (1,2,5),true,(387883/1000000)⟩, ⟨areaIndex (3,5,9),true,(92939/250000)⟩,
   ⟨areaIndex (2,5,9),true,(419241/1000000)⟩, ⟨areaIndex (2,5,8),true,(191307/500000)⟩, ⟨areaIndex (2,4,5),true,(15339/31250)⟩,
   ⟨areaIndex (1,5,8),true,(227619/500000)⟩, ⟨areaIndex (1,4,9),true,(228601/500000)⟩, ⟨areaIndex (1,3,9),true,(169943/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[488, 516, 525, 31, 13, 47],⟨areaIndex (0,3,8),true,(83673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[489, 517, 526, 32, 5, 453],⟨areaIndex (2,5,8),false,(76049/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[490, 518, 527, 33, 42, 10, 509],⟨areaIndex (4,5,8),true,(19637/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[489, 506, 17, 528, 525, 52, 37],⟨areaIndex (4,7,8),true,(66651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[489, 4, 58, 526, 16, 523, 50],⟨areaIndex (2,3,7),true,(3541/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[490, 5, 59, 527, 530, 510, 34],⟨areaIndex (3,7,8),true,(102901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[458, 7, 517, 1, 53, 34],⟨areaIndex (0,2,7),true,(117437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[459, 8, 518, 2, 11, 533],⟨areaIndex (1,5,7),true,(21039/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[460, 9, 519, 3, 460],⟨areaIndex (2,3,7),false,(568893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[461, 38, 16, 525, 21, 13],⟨areaIndex (1,2,8),true,(101699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[462, 39, 17, 526, 460, 13],⟨areaIndex (4,5,8),false,(448163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[2, 5, 36, 527, 39, 38, 546],⟨areaIndex (0,5,8),true,(12703/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12703/125000)⟩, ⟨areaIndex (4,5,8),false,(448163/1000000)⟩, ⟨areaIndex (1,2,8),true,(101699/500000)⟩,
   ⟨areaIndex (2,3,7),false,(568893/1000000)⟩, ⟨areaIndex (1,5,7),true,(21039/125000)⟩, ⟨areaIndex (0,2,7),true,(117437/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102901/1000000)⟩, ⟨areaIndex (2,3,7),true,(3541/10000)⟩, ⟨areaIndex (4,7,8),true,(66651/500000)⟩,
   ⟨areaIndex (4,5,8),true,(19637/100000)⟩, ⟨areaIndex (2,5,8),false,(76049/125000)⟩, ⟨areaIndex (0,3,8),true,(83673/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[10, 14, 37, 523, 531, 519, 517],⟨areaIndex (3,4,7),true,(68127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[493, 511, 516, 42, 34, 548, 544],⟨areaIndex (0,7,8),true,(1019/10000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 8],⟨areaIndex (0,2,3),true,(711651/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 17],⟨areaIndex (2,3,5),true,(11738/15625)⟩⟩,
   .regular ⟨.polynomial 64,[38, 2, 35],⟨areaIndex (0,1,8),true,(200697/500000)⟩⟩, .regular ⟨.polynomial 65,[10, 3, 42],⟨areaIndex (0,2,8),true,(73633/200000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 549, 42],⟨areaIndex (0,2,9),true,(99023/250000)⟩⟩, .regular ⟨.polynomial 31,[18, 34, 522],⟨areaIndex (0,3,9),true,(89259/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 545, 536],⟨areaIndex (1,2,3),true,(194699/500000)⟩⟩, .regular ⟨.polynomial 33,[543, 13, 21],⟨areaIndex (1,4,5),true,(14359/31250)⟩⟩,
   .regular ⟨.polynomial 34,[14, 41, 24],⟨areaIndex (1,5,8),true,(91411/200000)⟩⟩, .regular ⟨.polynomial 35,[40, 534, 23],⟨areaIndex (2,4,5),true,(491823/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(491823/1000000)⟩, ⟨areaIndex (1,5,8),true,(91411/200000)⟩, ⟨areaIndex (1,4,5),true,(14359/31250)⟩,
   ⟨areaIndex (1,2,3),true,(194699/500000)⟩, ⟨areaIndex (0,3,9),true,(89259/250000)⟩, ⟨areaIndex (0,2,9),true,(99023/250000)⟩,
   ⟨areaIndex (0,2,8),true,(73633/200000)⟩, ⟨areaIndex (0,1,8),true,(200697/500000)⟩, ⟨areaIndex (2,3,5),true,(11738/15625)⟩,
   ⟨areaIndex (0,2,3),true,(711651/1000000)⟩, ⟨areaIndex (0,7,8),true,(1019/10000)⟩, ⟨areaIndex (3,4,7),true,(68127/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 36,[535, 49, 26],⟨areaIndex (2,5,8),true,(383309/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 528, 522],⟨areaIndex (3,7,9),true,(288901/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 525, 524],⟨areaIndex (4,5,9),true,(38237/100000)⟩⟩, .regular ⟨.polynomial 40,[23, 526, 524],⟨areaIndex (4,7,9),true,(159651/500000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 539, 56, 23, 480],⟨areaIndex (0,2,7),true,(23489/200000)⟩⟩, .regular ⟨.polynomial 61,[8, 5, 33, 548, 481],⟨areaIndex (1,2,4),true,(330467/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 5, 34, 546, 482],⟨areaIndex (1,2,8),true,(12771/62500)⟩⟩, .regular ⟨.polynomial 5,[10, 538, 557, 550, 483],⟨areaIndex (1,3,4),true,(115201/500000)⟩⟩,
   .regular ⟨.polynomial 6,[558, 548, 557, 16, 520],⟨areaIndex (3,5,8),true,(46463/250000)⟩⟩, .regular ⟨.polynomial 42,[580, 17, 60, 37, 520],⟨areaIndex (0,2,5),true,(114447/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 541, 570, 18, 484],⟨areaIndex (0,3,5),true,(111661/1000000)⟩⟩, .regular ⟨.polynomial 66,[548, 533, 10, 534, 24],⟨areaIndex (2,8,9),true,(2471/25000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2471/25000)⟩, ⟨areaIndex (0,3,5),true,(111661/1000000)⟩, ⟨areaIndex (0,2,5),true,(114447/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(46463/250000)⟩, ⟨areaIndex (1,3,4),true,(115201/500000)⟩, ⟨areaIndex (1,2,8),true,(12771/62500)⟩,
   ⟨areaIndex (1,2,4),true,(330467/1000000)⟩, ⟨areaIndex (0,2,7),true,(23489/200000)⟩, ⟨areaIndex (4,7,9),true,(159651/500000)⟩,
   ⟨areaIndex (4,5,9),true,(38237/100000)⟩, ⟨areaIndex (3,7,9),true,(288901/1000000)⟩, ⟨areaIndex (2,5,8),true,(383309/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 67,[7, 561, 22, 15, 18, 56, 532],⟨areaIndex (2,7,8),true,(37563/250000)⟩⟩, .regular ⟨.polynomial 59,[8, 48, 568, 16, 18, 57, 533],⟨areaIndex (2,7,9),true,(93979/500000)⟩⟩,
   .regular ⟨.polynomial 45,[557, 15, 545, 7, 14, 563, 490],⟨areaIndex (1,4,8),true,(105987/500000)⟩⟩, .regular ⟨.polynomial 68,[58, 5, 25, 43, 22, 550, 37],⟨areaIndex (0,1,7),true,(77013/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 6, 571, 24, 20, 551, 521],⟨areaIndex (0,3,7),true,(171519/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 552, 28, 45, 563, 25, 491],⟨areaIndex (1,3,7),true,(2499/12500)⟩⟩,
   .regular ⟨.polynomial 47,[564, 17, 38, 46, 3, 553, 492],⟨areaIndex (1,7,8),true,(148497/1000000)⟩⟩, .regular ⟨.polynomial 48,[565, 49, 15, 47, 53, 554, 493],⟨areaIndex (1,7,9),true,(71207/250000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 44, 28, 566, 48, 31, 531],⟨areaIndex (2,4,7),true,(202241/1000000)⟩⟩, .regular ⟨.polynomial 50,[571, 576, 10, 1, 592, 19, 541],⟨areaIndex (5,7,9),true,(141009/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 544, 11, 10, 12, 549, 498],⟨areaIndex (0,8,9),true,(12109/125000)⟩⟩, .regular ⟨.polynomial 62,[17, 545, 25, 11, 51, 546, 497],⟨areaIndex (1,8,9),true,(2432/15625)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(2432/15625)⟩, ⟨areaIndex (0,8,9),true,(12109/125000)⟩, ⟨areaIndex (5,7,9),true,(141009/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(202241/1000000)⟩, ⟨areaIndex (1,7,9),true,(71207/250000)⟩, ⟨areaIndex (1,7,8),true,(148497/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(2499/12500)⟩, ⟨areaIndex (0,3,7),true,(171519/1000000)⟩, ⟨areaIndex (0,1,7),true,(77013/500000)⟩,
   ⟨areaIndex (1,4,8),true,(105987/500000)⟩, ⟨areaIndex (2,7,9),true,(93979/500000)⟩, ⟨areaIndex (2,7,8),true,(37563/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 18,[8, 7, 6],⟨areaIndex (0,1,3),true,(105093/200000)⟩⟩, .regular ⟨.polynomial 21,[18, 574, 565],⟨areaIndex (1,2,3),true,(6099/15625)⟩⟩,
   .regular ⟨.polynomial 55,[575, 2, 553],⟨areaIndex (1,3,9),true,(21353/62500)⟩⟩, .regular ⟨.polynomial 22,[12, 3, 550],⟨areaIndex (1,4,9),true,(230311/500000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 9, 54],⟨areaIndex (1,5,8),true,(45829/100000)⟩⟩, .regular ⟨.polynomial 23,[8, 564, 53],⟨areaIndex (2,4,5),true,(493417/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[565, 17, 56],⟨areaIndex (2,5,8),true,(384733/1000000)⟩⟩, .regular ⟨.polynomial 63,[566, 17, 9],⟨areaIndex (2,5,9),true,(421967/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 559, 554],⟨areaIndex (3,5,9),true,(92963/250000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(6099/15625)⟩⟩,
   .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(3887/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[553, 15, 590, 19, 47, 6, 557],⟨areaIndex (5,7,8),true,(70993/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(70993/500000)⟩, ⟨areaIndex (3,4,5),false,(3887/15625)⟩, ⟨areaIndex (1,2,5),true,(6099/15625)⟩,
   ⟨areaIndex (3,5,9),true,(92963/250000)⟩, ⟨areaIndex (2,5,9),true,(421967/1000000)⟩, ⟨areaIndex (2,5,8),true,(384733/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(493417/1000000)⟩, ⟨areaIndex (1,5,8),true,(45829/100000)⟩, ⟨areaIndex (1,4,9),true,(230311/500000)⟩,
   ⟨areaIndex (1,3,9),true,(21353/62500)⟩, ⟨areaIndex (1,2,3),true,(6099/15625)⟩, ⟨areaIndex (0,1,3),true,(105093/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[550, 22, 591, 31, 25, 44, 3],⟨areaIndex (3,5,7),true,(61373/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[551, 23, 592, 32, 597, 7, 34],⟨areaIndex (4,5,7),true,(99433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[550, 578, 587, 31, 13, 47],⟨areaIndex (0,3,8),true,(167771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[551, 579, 588, 32, 5, 515],⟨areaIndex (2,5,8),false,(30403/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[552, 580, 589, 33, 42, 10, 571],⟨areaIndex (4,5,8),true,(197003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[551, 568, 17, 590, 587, 52, 37],⟨areaIndex (4,7,8),true,(133507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[551, 4, 58, 588, 16, 585, 50],⟨areaIndex (2,3,7),true,(177411/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[552, 5, 59, 589, 592, 572, 34],⟨areaIndex (3,7,8),true,(102911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[520, 7, 579, 1, 53, 34],⟨areaIndex (0,2,7),true,(117741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[521, 8, 580, 2, 11, 595],⟨areaIndex (1,5,7),true,(169141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[522, 37, 15, 586, 20, 12],⟨areaIndex (1,2,8),true,(51399/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[523, 38, 16, 587, 521, 12],⟨areaIndex (4,5,8),false,(11169/25000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(11169/25000)⟩, ⟨areaIndex (1,2,8),true,(51399/250000)⟩, ⟨areaIndex (1,5,7),true,(169141/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(117741/1000000)⟩, ⟨areaIndex (3,7,8),true,(102911/1000000)⟩, ⟨areaIndex (2,3,7),true,(177411/500000)⟩,
   ⟨areaIndex (4,7,8),true,(133507/1000000)⟩, ⟨areaIndex (4,5,8),true,(197003/1000000)⟩, ⟨areaIndex (2,5,8),false,(30403/50000)⟩,
   ⟨areaIndex (0,3,8),true,(167771/1000000)⟩, ⟨areaIndex (4,5,7),true,(99433/500000)⟩, ⟨areaIndex (3,5,7),true,(61373/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[552, 570, 575, 39, 31, 607, 603],⟨areaIndex (0,7,8),true,(101943/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 5],⟨areaIndex (0,2,3),true,(88963/125000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 14],⟨areaIndex (2,3,5),true,(751747/1000000)⟩⟩, .regular ⟨.polynomial 64,[35, 2, 32],⟨areaIndex (0,1,8),true,(202233/500000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 3, 39],⟨areaIndex (0,2,8),true,(23121/62500)⟩⟩, .regular ⟨.polynomial 57,[8, 608, 39],⟨areaIndex (0,2,9),true,(398699/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 31, 581],⟨areaIndex (0,3,9),true,(357643/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 604, 595],⟨areaIndex (1,2,3),true,(97899/250000)⟩⟩,
   .regular ⟨.polynomial 33,[602, 10, 18],⟨areaIndex (1,4,5),true,(461007/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 38, 21],⟨areaIndex (1,5,8),true,(57453/125000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 593, 20],⟨areaIndex (2,4,5),true,(494107/1000000)⟩⟩, .regular ⟨.polynomial 36,[594, 46, 23],⟨areaIndex (2,5,8),true,(192619/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(192619/500000)⟩, ⟨areaIndex (2,4,5),true,(494107/1000000)⟩, ⟨areaIndex (1,5,8),true,(57453/125000)⟩,
   ⟨areaIndex (1,4,5),true,(461007/1000000)⟩, ⟨areaIndex (1,2,3),true,(97899/250000)⟩, ⟨areaIndex (0,3,9),true,(357643/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(398699/1000000)⟩, ⟨areaIndex (0,2,8),true,(23121/62500)⟩, ⟨areaIndex (0,1,8),true,(202233/500000)⟩,
   ⟨areaIndex (2,3,5),true,(751747/1000000)⟩, ⟨areaIndex (0,2,3),true,(88963/125000)⟩, ⟨areaIndex (0,7,8),true,(101943/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 38,[16, 587, 581],⟨areaIndex (3,7,9),true,(288911/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 584, 583],⟨areaIndex (4,5,9),true,(383003/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 585, 583],⟨areaIndex (4,7,9),true,(319507/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 598, 53, 20, 539],⟨areaIndex (0,2,7),true,(117747/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 5, 30, 607, 540],⟨areaIndex (1,2,4),true,(1667/5000)⟩⟩, .regular ⟨.polynomial 41,[9, 5, 31, 605, 541],⟨areaIndex (1,2,8),true,(206349/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 606, 16, 615, 578],⟨areaIndex (0,3,8),true,(83889/500000)⟩⟩, .regular ⟨.polynomial 6,[617, 607, 616, 16, 579],⟨areaIndex (3,5,8),true,(92961/500000)⟩⟩,
   .regular ⟨.polynomial 42,[639, 17, 57, 34, 579],⟨areaIndex (0,2,5),true,(22967/200000)⟩⟩, .regular ⟨.polynomial 43,[0, 600, 629, 18, 543],⟨areaIndex (0,3,5),true,(55889/500000)⟩⟩,
   .regular ⟨.polynomial 66,[607, 592, 10, 593, 22],⟨areaIndex (2,8,9),true,(3111/31250)⟩⟩, .regular ⟨.polynomial 70,[14, 626, 9, 55, 43, 630, 579],⟨areaIndex (0,4,7),true,(152999/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(152999/1000000)⟩, ⟨areaIndex (2,8,9),true,(3111/31250)⟩, ⟨areaIndex (0,3,5),true,(55889/500000)⟩,
   ⟨areaIndex (0,2,5),true,(22967/200000)⟩, ⟨areaIndex (3,5,8),true,(92961/500000)⟩, ⟨areaIndex (0,3,8),true,(83889/500000)⟩,
   ⟨areaIndex (1,2,8),true,(206349/1000000)⟩, ⟨areaIndex (1,2,4),true,(1667/5000)⟩, ⟨areaIndex (0,2,7),true,(117747/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(319507/1000000)⟩, ⟨areaIndex (4,5,9),true,(383003/1000000)⟩, ⟨areaIndex (3,7,9),true,(288911/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 67,[8, 621, 23, 16, 19, 54, 592],⟨areaIndex (2,7,8),true,(151403/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 46, 628, 17, 19, 55, 593],⟨areaIndex (2,7,9),true,(189641/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[617, 16, 605, 8, 15, 623, 550],⟨areaIndex (1,4,8),true,(42641/200000)⟩⟩, .regular ⟨.polynomial 68,[56, 6, 26, 41, 23, 610, 35],⟨areaIndex (0,1,7),true,(77673/500000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 7, 631, 25, 21, 611, 581],⟨areaIndex (0,3,7),true,(171793/1000000)⟩⟩, .regular ⟨.polynomial 47,[623, 17, 35, 43, 2, 612, 551],⟨areaIndex (1,7,8),true,(149469/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[624, 46, 15, 44, 50, 613, 552],⟨areaIndex (1,7,9),true,(143409/500000)⟩⟩, .regular ⟨.polynomial 51,[29, 601, 9, 8, 10, 606, 555],⟨areaIndex (0,8,9),true,(48509/500000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 602, 23, 9, 46, 603, 554],⟨areaIndex (1,8,9),true,(78503/500000)⟩⟩, .regular ⟨.polynomial 52,[5, 9, 627],⟨areaIndex (0,1,4),true,(80269/200000)⟩⟩,
   .regular ⟨.polynomial 71,[6, 33, 4],⟨areaIndex (0,1,8),true,(203379/500000)⟩⟩, .regular ⟨.polynomial 53,[7, 638, 4],⟨areaIndex (0,1,9),true,(133791/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(133791/250000)⟩, ⟨areaIndex (0,1,8),true,(203379/500000)⟩, ⟨areaIndex (0,1,4),true,(80269/200000)⟩,
   ⟨areaIndex (1,8,9),true,(78503/500000)⟩, ⟨areaIndex (0,8,9),true,(48509/500000)⟩, ⟨areaIndex (1,7,9),true,(143409/500000)⟩,
   ⟨areaIndex (1,7,8),true,(149469/1000000)⟩, ⟨areaIndex (0,3,7),true,(171793/1000000)⟩, ⟨areaIndex (0,1,7),true,(77673/500000)⟩,
   ⟨areaIndex (1,4,8),true,(42641/200000)⟩, ⟨areaIndex (2,7,9),true,(189641/1000000)⟩, ⟨areaIndex (2,7,8),true,(151403/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 20,[20, 639, 10],⟨areaIndex (0,2,9),true,(100097/250000)⟩⟩, .regular ⟨.polynomial 72,[18, 5, 612],⟨areaIndex (0,3,9),true,(89449/250000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 635, 626],⟨areaIndex (1,2,3),true,(392349/1000000)⟩⟩, .regular ⟨.polynomial 55,[636, 6, 614],⟨areaIndex (1,3,9),true,(171503/500000)⟩⟩,
   .regular ⟨.polynomial 73,[625, 17, 611],⟨areaIndex (2,4,9),true,(17847/62500)⟩⟩, .regular ⟨.polynomial 69,[624, 16, 53],⟨areaIndex (2,5,8),true,(386389/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 617, 612],⟨areaIndex (3,5,9),true,(185961/500000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(392349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[610, 13, 647, 16, 652, 35, 30],⟨areaIndex (4,5,7),true,(49901/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[607, 19, 648, 29, 23, 42, 2],⟨areaIndex (3,5,7),true,(245773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[603, 1, 48, 640, 7, 637, 43],⟨areaIndex (2,3,7),true,(355433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[571, 1, 630, 0, 8, 3],⟨areaIndex (1,2,7),true,(96991/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96991/500000)⟩, ⟨areaIndex (2,3,7),true,(355433/1000000)⟩, ⟨areaIndex (3,5,7),true,(245773/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(49901/250000)⟩, ⟨areaIndex (1,2,5),true,(392349/1000000)⟩, ⟨areaIndex (3,5,9),true,(185961/500000)⟩,
   ⟨areaIndex (2,5,8),true,(386389/1000000)⟩, ⟨areaIndex (2,4,9),true,(17847/62500)⟩, ⟨areaIndex (1,3,9),true,(171503/500000)⟩,
   ⟨areaIndex (1,2,3),true,(392349/1000000)⟩, ⟨areaIndex (0,3,9),true,(89449/250000)⟩, ⟨areaIndex (0,2,9),true,(100097/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[572, 2, 631, 1, 4, 646],⟨areaIndex (1,5,7),true,(169807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[573, 29, 7, 637, 10, 5],⟨areaIndex (1,2,8),true,(207373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[574, 30, 8, 638, 574],⟨areaIndex (3,5,8),false,(427611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[603, 621, 626, 31, 22, 658, 654],⟨areaIndex (0,7,8),true,(50987/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(50987/500000)⟩, ⟨areaIndex (3,5,8),false,(427611/1000000)⟩, ⟨areaIndex (1,2,8),true,(207373/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(169807/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(80269/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(77673/500000)⟩,
   ⟨areaIndex (0,1,8),true,(203379/500000)⟩, ⟨areaIndex (0,1,9),true,(133791/250000)⟩, ⟨areaIndex (0,2,3),true,(88963/125000)⟩,
   ⟨areaIndex (0,2,9),true,(100097/250000)⟩, ⟨areaIndex (0,3,9),true,(89449/250000)⟩, ⟨areaIndex (0,7,8),true,(50987/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(392349/1000000)⟩, ⟨areaIndex (1,2,7),true,(96991/500000)⟩,
   ⟨areaIndex (1,2,8),true,(207373/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(171503/500000)⟩, ⟨areaIndex (1,4,5),true,(461007/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(169807/1000000)⟩, ⟨areaIndex (1,7,9),true,(143409/500000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(355433/1000000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(17847/62500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(386389/1000000)⟩, ⟨areaIndex (3,5,8),false,(427611/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(288911/1000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmppmStage0
