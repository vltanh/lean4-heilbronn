module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(152931/250000)), ((21139/200000),(105809/200000)), ((52161/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((52161/100000),(881577/1000000)), ((508139/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((287227/1000000),(732381/1000000)), ((212863/1000000),(19491/31250)), ((177587/1000000),(17069/25000)), ((269103/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(148961/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(208539047813/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(286559739199/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(28851956681/40000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(218008132563/250000000000)⟩, ⟨areaIndex (0,1,4),false,(46543580323/62500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(7768160679/50000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(63407526437/200000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(45937480617/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(52161/100000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (208539047813/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286559739199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (28851956681/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (218008132563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (46543580323/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (7768160679/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (63407526437/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (45937480617/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (52161/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 4 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 3 4 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 7 0 4 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 8 4 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 7 0 4 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 2 4 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 4 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 0 2 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (5,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 2 1 4 5 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 7 0 2 4 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 7 0 4 5 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 9 0 1 3 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 9 0 3 4 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,4,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (0,2,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,4,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (4,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,4,5) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,5,8) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (3,4,5) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,5,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,3,5,7,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 3 9 2 4 5 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 5 8 0 3 4 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (3,4,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (4,5,7,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (4,5,7,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 20],⟨areaIndex (7,8,9),false,(234307/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 36, 23],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 24, 18],⟨areaIndex (4,8,9),false,(462157/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 25, 22],⟨areaIndex (5,8,9),false,(648157/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[68, 60, 66, 63, 18],⟨areaIndex (0,2,5),true,(49991/500000)⟩⟩, .regular ⟨.polynomial 4,[69, 41, 0, 56, 17],⟨areaIndex (1,2,5),true,(52427/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 40, 55, 42, 14],⟨areaIndex (2,5,9),true,(95753/1000000)⟩⟩, .regular ⟨.polynomial 6,[66, 29, 62, 43, 17],⟨areaIndex (2,4,8),true,(72851/500000)⟩⟩,
   .regular ⟨.polynomial 7,[67, 29, 64, 42, 11],⟨areaIndex (0,4,9),true,(440057/1000000)⟩⟩, .regular ⟨.polynomial 8,[64, 30, 0, 31, 19],⟨areaIndex (4,8,9),true,(135927/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[72, 46, 66, 4, 14],⟨areaIndex (0,2,5),true,(21279/200000)⟩⟩, .regular ⟨.polynomial 10,[73, 32, 67, 53, 15],⟨areaIndex (0,5,9),true,(122381/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(122381/1000000)⟩, ⟨areaIndex (0,2,5),true,(21279/200000)⟩, ⟨areaIndex (4,8,9),true,(135927/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(440057/1000000)⟩, ⟨areaIndex (2,4,8),true,(72851/500000)⟩, ⟨areaIndex (2,5,9),true,(95753/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52427/500000)⟩, ⟨areaIndex (0,2,5),true,(49991/500000)⟩, ⟨areaIndex (5,8,9),false,(648157/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(462157/1000000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (7,8,9),false,(234307/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[60, 34, 57, 38, 14],⟨areaIndex (1,5,8),true,(31497/250000)⟩⟩, .regular ⟨.polynomial 12,[49, 30, 6, 36, 13],⟨areaIndex (2,5,7),true,(547/5000)⟩⟩,
   .regular ⟨.polynomial 13,[69, 30, 66, 36, 11],⟨areaIndex (0,5,8),true,(56143/500000)⟩⟩, .regular ⟨.polynomial 14,[36, 30, 5, 32, 11],⟨areaIndex (4,7,9),true,(119081/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 74, 33, 75, 0, 5, 16],⟨areaIndex (0,2,7),true,(1632/15625)⟩⟩, .regular ⟨.polynomial 16,[47, 70, 38, 74, 44, 71, 18],⟨areaIndex (0,4,7),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 58, 39, 79, 6, 62, 27],⟨areaIndex (1,5,7),true,(115743/1000000)⟩⟩, .regular ⟨.polynomial 18,[42, 50, 36, 11, 40, 52, 17],⟨areaIndex (4,7,9),true,(37393/250000)⟩⟩,
   .regular ⟨.polynomial 19,[76, 44, 41, 77, 8, 49, 29],⟨areaIndex (3,5,7),true,(115743/1000000)⟩⟩, .regular ⟨.polynomial 20,[41, 14, 54, 42, 13, 38, 17],⟨areaIndex (2,4,7),true,(67111/500000)⟩⟩,
   .regular ⟨.polynomial 21,[59, 63, 68, 55, 71, 47, 21],⟨areaIndex (1,2,3),true,(110739/1000000)⟩⟩, .regular ⟨.polynomial 22,[44, 56, 16, 43, 57, 41, 26],⟨areaIndex (7,8,9),true,(23281/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(23281/250000)⟩, ⟨areaIndex (1,2,3),true,(110739/1000000)⟩, ⟨areaIndex (2,4,7),true,(67111/500000)⟩,
   ⟨areaIndex (3,5,7),true,(115743/1000000)⟩, ⟨areaIndex (4,7,9),true,(37393/250000)⟩, ⟨areaIndex (1,5,7),true,(115743/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4871/40000)⟩, ⟨areaIndex (0,2,7),true,(1632/15625)⟩, ⟨areaIndex (4,7,9),true,(119081/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(56143/500000)⟩, ⟨areaIndex (2,5,7),true,(547/5000)⟩, ⟨areaIndex (1,5,8),true,(31497/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[83, 41, 80, 56, 13, 4, 27],⟨areaIndex (0,7,9),true,(102509/1000000)⟩⟩, .regular ⟨.polynomial 24,[82, 0, 49],⟨areaIndex (0,3,9),true,(288509/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 11, 48],⟨areaIndex (0,4,5),true,(149143/500000)⟩⟩, .regular ⟨.polynomial 26,[13, 60, 45],⟨areaIndex (2,5,8),true,(1477/5000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 52, 45],⟨areaIndex (3,5,9),true,(301743/1000000)⟩⟩, .regular ⟨.polynomial 28,[47, 46, 5],⟨areaIndex (5,8,9),true,(69781/250000)⟩⟩,
   .regular ⟨.polynomial 29,[57],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 30,[61],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 31 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [80, 0] ⟨areaIndex (1,5,9),true,(47359/250000)⟩, .regular ⟨.polynomial 32,[10],⟨areaIndex (1,2,5),true,(110739/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (0,2,5),true,(149143/500000)⟩⟩, .regular ⟨.polynomial 34,[65],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(149143/500000)⟩, ⟨areaIndex (1,2,5),true,(110739/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(47359/250000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(69781/250000)⟩, ⟨areaIndex (3,5,9),true,(301743/1000000)⟩, ⟨areaIndex (2,5,8),true,(1477/5000)⟩,
   ⟨areaIndex (0,4,5),true,(149143/500000)⟩, ⟨areaIndex (0,3,9),true,(288509/1000000)⟩, ⟨areaIndex (0,7,9),true,(102509/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[49, 74, 93, 19, 91, 28, 64],⟨areaIndex (4,7,8),true,(4931/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[49, 15, 19, 20, 11, 74, 64],⟨areaIndex (3,7,9),true,(61383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[49, 0, 13, 95, 11, 68, 59],⟨areaIndex (4,5,7),true,(2069/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[50, 1, 14, 96, 24, 65, 9],⟨areaIndex (5,7,8),true,(58999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[50, 62, 25, 95, 5, 43],⟨areaIndex (2,5,8),false,(317247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[51, 63, 26, 96, 15, 68, 12],⟨areaIndex (3,8,9),true,(141453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[47, 21, 23, 89, 91, 79, 35],⟨areaIndex (2,7,9),true,(46629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[47, 65, 30, 86, 51, 50],⟨areaIndex (1,2,8),false,(694033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[47, 66, 16, 36, 9, 17],⟨areaIndex (0,5,8),true,(131417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 5, 78, 31, 84, 75, 73],⟨areaIndex (3,4,7),true,(12499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 6, 79, 32, 83, 17, 4],⟨areaIndex (3,7,9),true,(2639/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 7, 80, 33, 81, 68, 37],⟨areaIndex (4,7,9),true,(47123/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(47123/250000)⟩, ⟨areaIndex (3,7,9),true,(2639/20000)⟩, ⟨areaIndex (3,4,7),true,(12499/100000)⟩,
   ⟨areaIndex (0,5,8),true,(131417/1000000)⟩, ⟨areaIndex (1,2,8),false,(694033/1000000)⟩, ⟨areaIndex (2,7,9),true,(46629/500000)⟩,
   ⟨areaIndex (3,8,9),true,(141453/1000000)⟩, ⟨areaIndex (2,5,8),false,(317247/500000)⟩, ⟨areaIndex (5,7,8),true,(58999/500000)⟩,
   ⟨areaIndex (4,5,7),true,(2069/6250)⟩, ⟨areaIndex (3,7,9),true,(61383/500000)⟩, ⟨areaIndex (4,7,8),true,(4931/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[16, 65, 1, 27, 111, 110, 108],⟨areaIndex (0,1,7),true,(4871/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[17, 66, 2, 28, 51, 18],⟨areaIndex (4,5,7),false,(93/160)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[0, 10, 13, 72, 71, 2],⟨areaIndex (4,8,9),true,(36977/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 68, 3, 12, 110, 16, 109],⟨areaIndex (0,2,7),true,(192799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[21, 69, 4, 13, 55, 86],⟨areaIndex (2,4,7),false,(367549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[22, 70, 5, 14, 22],⟨areaIndex (4,5,7),false,(101129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[23, 24, 3, 76, 99, 21],⟨areaIndex (1,5,8),true,(26961/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[24, 25, 4, 77, 24],⟨areaIndex (5,8,9),false,(546229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[0, 32, 73, 16, 22, 106, 105],⟨areaIndex (1,2,7),true,(31923/250000)⟩⟩, .regular ⟨.polynomial 35,[90, 20],⟨areaIndex (2,4,5),true,(69847/100000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 34],⟨areaIndex (4,5,9),true,(349297/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 116, 106],⟨areaIndex (0,1,3),true,(12311/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(12311/40000)⟩, ⟨areaIndex (4,5,9),true,(349297/500000)⟩, ⟨areaIndex (2,4,5),true,(69847/100000)⟩,
   ⟨areaIndex (1,2,7),true,(31923/250000)⟩, ⟨areaIndex (5,8,9),false,(546229/1000000)⟩, ⟨areaIndex (1,5,8),true,(26961/200000)⟩,
   ⟨areaIndex (4,5,7),false,(101129/200000)⟩, ⟨areaIndex (2,4,7),false,(367549/1000000)⟩, ⟨areaIndex (0,2,7),true,(192799/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(36977/250000)⟩, ⟨areaIndex (4,5,7),false,(93/160)⟩, ⟨areaIndex (0,1,7),true,(4871/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[115, 15, 82],⟨areaIndex (0,4,5),true,(317417/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 105, 39],⟨areaIndex (1,2,4),true,(177457/500000)⟩⟩,
   .regular ⟨.polynomial 39,[109, 106, 16],⟨areaIndex (1,3,4),true,(31099/100000)⟩⟩, .regular ⟨.polynomial 40,[106, 8, 85],⟨areaIndex (1,4,5),true,(64161/200000)⟩⟩,
   .regular ⟨.polynomial 41,[108, 104, 16],⟨areaIndex (1,4,9),true,(93623/250000)⟩⟩, .regular ⟨.polynomial 4,[129, 7, 30, 3, 77],⟨areaIndex (1,2,5),true,(19377/100000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 100, 115, 8, 74],⟨areaIndex (2,5,9),true,(106947/1000000)⟩⟩, .regular ⟨.polynomial 42,[106, 0, 104, 9, 31],⟨areaIndex (2,4,9),true,(107659/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[127, 98, 7, 107, 71],⟨areaIndex (0,3,4),true,(207717/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 96, 1, 99, 38],⟨areaIndex (2,3,4),true,(120683/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 33, 48, 92, 16],⟨areaIndex (2,4,8),true,(80457/500000)⟩⟩, .regular ⟨.polynomial 46,[93, 23, 12, 34, 17],⟨areaIndex (4,8,9),true,(4273/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(4273/25000)⟩, ⟨areaIndex (2,4,8),true,(80457/500000)⟩, ⟨areaIndex (2,3,4),true,(120683/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(207717/1000000)⟩, ⟨areaIndex (2,4,9),true,(107659/1000000)⟩, ⟨areaIndex (2,5,9),true,(106947/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(19377/100000)⟩, ⟨areaIndex (1,4,9),true,(93623/250000)⟩, ⟨areaIndex (1,4,5),true,(64161/200000)⟩,
   ⟨areaIndex (1,3,4),true,(31099/100000)⟩, ⟨areaIndex (1,2,4),true,(177457/500000)⟩, ⟨areaIndex (0,4,5),true,(317417/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[37, 13, 11, 5, 75],⟨areaIndex (0,5,9),true,(274879/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 90, 6, 34, 42],⟨areaIndex (2,5,7),true,(127501/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[132, 15, 1, 6, 83],⟨areaIndex (2,5,9),true,(1343/12500)⟩⟩, .regular ⟨.polynomial 49,[84, 43, 2, 102, 16],⟨areaIndex (0,3,9),false,(720761/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[113, 17, 1, 103, 44],⟨areaIndex (2,4,9),true,(62349/500000)⟩⟩, .regular ⟨.polynomial 51,[13, 135, 18, 141, 12, 42, 89],⟨areaIndex (1,5,9),true,(937/4000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 29, 17, 21, 43, 122, 90],⟨areaIndex (1,5,7),true,(6957/40000)⟩⟩, .regular ⟨.polynomial 53,[18, 112, 101, 27, 134, 5, 26],⟨areaIndex (0,5,8),true,(161359/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 33, 21, 137, 7, 34, 89],⟨areaIndex (3,5,7),true,(4011/25000)⟩⟩, .regular ⟨.polynomial 54,[21, 98, 128, 8, 138, 3, 49],⟨areaIndex (0,1,7),true,(6319/50000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 99, 36, 9, 139, 23, 50],⟨areaIndex (0,4,7),true,(98683/500000)⟩⟩, .regular ⟨.polynomial 20,[46, 8, 116, 24, 12, 100, 27],⟨areaIndex (2,4,7),true,(20717/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(20717/125000)⟩, ⟨areaIndex (0,4,7),true,(98683/500000)⟩, ⟨areaIndex (0,1,7),true,(6319/50000)⟩,
   ⟨areaIndex (3,5,7),true,(4011/25000)⟩, ⟨areaIndex (0,5,8),true,(161359/1000000)⟩, ⟨areaIndex (1,5,7),true,(6957/40000)⟩,
   ⟨areaIndex (1,5,9),true,(937/4000)⟩, ⟨areaIndex (2,4,9),true,(62349/500000)⟩, ⟨areaIndex (0,3,9),false,(720761/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(1343/12500)⟩, ⟨areaIndex (2,5,7),true,(127501/1000000)⟩, ⟨areaIndex (0,5,9),true,(274879/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[25, 117, 9, 47, 7, 44, 87],⟨areaIndex (7,8,9),true,(51203/500000)⟩⟩, .regular ⟨.polynomial 23,[144, 102, 24, 42, 50, 37, 88],⟨areaIndex (0,7,9),true,(152381/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[34, 3, 2],⟨areaIndex (0,2,4),true,(555901/1000000)⟩⟩, .regular ⟨.polynomial 24,[144, 1, 40],⟨areaIndex (0,3,9),true,(377331/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[143, 8, 110],⟨areaIndex (0,4,5),true,(347359/1000000)⟩⟩, .regular ⟨.polynomial 57,[32, 133, 5],⟨areaIndex (1,2,4),true,(96607/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 123, 50],⟨areaIndex (2,5,8),true,(338499/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 44, 108],⟨areaIndex (3,5,9),true,(38539/100000)⟩⟩,
   .regular ⟨.polynomial 28,[52, 109, 7],⟨areaIndex (5,8,9),true,(78351/250000)⟩⟩, .regular ⟨.polynomial 58,[16],⟨areaIndex (2,4,5),false,(437651/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (0,2,5),true,(347359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[107, 11, 12, 43, 7, 132, 122],⟨areaIndex (3,7,9),true,(73227/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(73227/500000)⟩, ⟨areaIndex (0,2,5),true,(347359/1000000)⟩, ⟨areaIndex (2,4,5),false,(437651/500000)⟩,
   ⟨areaIndex (5,8,9),true,(78351/250000)⟩, ⟨areaIndex (3,5,9),true,(38539/100000)⟩, ⟨areaIndex (2,5,8),true,(338499/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(96607/250000)⟩, ⟨areaIndex (0,4,5),true,(347359/1000000)⟩, ⟨areaIndex (0,3,9),true,(377331/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(555901/1000000)⟩, ⟨areaIndex (0,7,9),true,(152381/1000000)⟩, ⟨areaIndex (7,8,9),true,(51203/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[20, 0, 10, 153, 7, 126, 37],⟨areaIndex (4,5,7),true,(34703/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[21, 1, 11, 154, 152, 125, 25],⟨areaIndex (4,7,8),true,(51527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[22, 2, 12, 155, 18, 124, 5],⟨areaIndex (5,7,8),true,(4229/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[109, 121, 19, 154, 17, 143, 20],⟨areaIndex (1,7,8),true,(1067/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[110, 122, 20, 155, 12, 127, 8],⟨areaIndex (3,8,9),true,(1297/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[110, 53, 15, 18, 165, 11, 150],⟨areaIndex (1,2,7),true,(71901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[58, 135, 2, 0, 39, 32, 130],⟨areaIndex (3,4,7),true,(63233/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[109, 0, 147, 150, 152, 140, 26],⟨areaIndex (2,7,9),true,(48543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 126, 13, 33, 9, 15],⟨areaIndex (0,5,8),true,(85619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[11, 127, 14, 34, 11],⟨areaIndex (2,5,8),false,(155347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 7, 139, 32, 143, 14, 5],⟨areaIndex (3,7,9),true,(4717/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[1, 8, 140, 33, 30, 48, 35],⟨areaIndex (4,7,9),true,(110037/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(110037/500000)⟩, ⟨areaIndex (3,7,9),true,(4717/31250)⟩, ⟨areaIndex (2,5,8),false,(155347/250000)⟩,
   ⟨areaIndex (0,5,8),true,(85619/500000)⟩, ⟨areaIndex (2,7,9),true,(48543/500000)⟩, ⟨areaIndex (3,4,7),true,(63233/500000)⟩,
   ⟨areaIndex (1,2,7),true,(71901/500000)⟩, ⟨areaIndex (3,8,9),true,(1297/8000)⟩, ⟨areaIndex (1,7,8),true,(1067/10000)⟩,
   ⟨areaIndex (5,7,8),true,(4229/31250)⟩, ⟨areaIndex (4,7,8),true,(51527/500000)⟩, ⟨areaIndex (4,5,7),true,(34703/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[54, 9, 10, 130, 49, 0],⟨areaIndex (4,8,9),true,(36571/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[78, 126, 1, 12, 22, 14, 167],⟨areaIndex (0,2,7),true,(218807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[79, 127, 2, 13, 16, 33],⟨areaIndex (2,4,7),false,(33101/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[80, 128, 3, 14, 80],⟨areaIndex (4,5,7),false,(474063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[81, 129, 4, 15, 81],⟨areaIndex (4,7,9),false,(347107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[82, 20, 4, 135, 82],⟨areaIndex (5,8,9),false,(255641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[0, 29, 131, 15, 144, 142, 141],⟨areaIndex (3,4,7),true,(65127/500000)⟩⟩, .regular ⟨.polynomial 35,[148, 17],⟨areaIndex (2,4,5),true,(87863/125000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 31],⟨areaIndex (4,5,9),true,(71231/100000)⟩⟩, .regular ⟨.polynomial 59,[7, 34, 33],⟨areaIndex (0,2,4),true,(581909/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[173, 13, 140],⟨areaIndex (0,4,5),true,(178619/500000)⟩⟩, .regular ⟨.polynomial 60,[36, 33, 11],⟨areaIndex (0,4,9),true,(569821/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(569821/1000000)⟩, ⟨areaIndex (0,4,5),true,(178619/500000)⟩, ⟨areaIndex (0,2,4),true,(581909/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(71231/100000)⟩, ⟨areaIndex (2,4,5),true,(87863/125000)⟩, ⟨areaIndex (3,4,7),true,(65127/500000)⟩,
   ⟨areaIndex (5,8,9),false,(255641/500000)⟩, ⟨areaIndex (4,7,9),false,(347107/1000000)⟩, ⟨areaIndex (4,5,7),false,(474063/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(33101/100000)⟩, ⟨areaIndex (0,2,7),true,(218807/1000000)⟩, ⟨areaIndex (4,8,9),true,(36571/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 61,[8, 142, 22],⟨areaIndex (5,7,8),false,(278009/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 44, 179, 5, 133],⟨areaIndex (2,5,9),true,(30821/250000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 149, 2, 152, 91],⟨areaIndex (0,3,4),true,(12209/50000)⟩⟩, .regular ⟨.polynomial 45,[7, 25, 39, 145, 11],⟨areaIndex (2,4,8),true,(92657/500000)⟩⟩,
   .regular ⟨.polynomial 46,[146, 16, 7, 26, 12],⟨areaIndex (4,8,9),true,(99009/500000)⟩⟩, .regular ⟨.polynomial 47,[30, 8, 6, 3, 31],⟨areaIndex (0,5,9),true,(5203/15625)⟩⟩,
   .regular ⟨.polynomial 12,[10, 143, 4, 29, 95],⟨areaIndex (2,5,7),true,(687/5000)⟩⟩, .regular ⟨.polynomial 64,[0, 29, 160, 30, 6],⟨areaIndex (2,4,7),true,(167021/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 30, 161, 31, 17],⟨areaIndex (5,7,8),true,(140277/1000000)⟩⟩, .regular ⟨.polynomial 65,[1, 146, 25, 32, 16],⟨areaIndex (2,5,7),true,(70907/500000)⟩⟩,
   .regular ⟨.polynomial 49,[139, 98, 4, 157, 13],⟨areaIndex (0,3,9),false,(139859/200000)⟩⟩, .regular ⟨.polynomial 50,[168, 14, 9, 158, 99],⟨areaIndex (2,4,9),true,(16159/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(16159/125000)⟩, ⟨areaIndex (0,3,9),false,(139859/200000)⟩, ⟨areaIndex (2,5,7),true,(70907/500000)⟩,
   ⟨areaIndex (5,7,8),true,(140277/1000000)⟩, ⟨areaIndex (2,4,7),true,(167021/1000000)⟩, ⟨areaIndex (2,5,7),true,(687/5000)⟩,
   ⟨areaIndex (0,5,9),true,(5203/15625)⟩, ⟨areaIndex (4,8,9),true,(99009/500000)⟩, ⟨areaIndex (2,4,8),true,(92657/500000)⟩,
   ⟨areaIndex (0,3,4),true,(12209/50000)⟩, ⟨areaIndex (2,5,9),true,(30821/250000)⟩, ⟨areaIndex (5,7,8),false,(278009/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[13, 165, 154, 22, 187, 2, 21],⟨areaIndex (0,5,8),true,(25211/125000)⟩⟩, .regular ⟨.polynomial 19,[14, 26, 16, 190, 7, 18, 142],⟨areaIndex (3,5,7),true,(185813/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 151, 19, 8, 191, 17, 102],⟨areaIndex (0,4,7),true,(6879/31250)⟩⟩, .regular ⟨.polynomial 20,[37, 13, 168, 18, 11, 152, 21],⟨areaIndex (2,4,7),true,(188123/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 169, 14, 38, 4, 7, 42],⟨areaIndex (7,8,9),true,(55457/500000)⟩⟩, .regular ⟨.polynomial 23,[19, 154, 18, 33, 42, 29, 43],⟨areaIndex (0,7,9),true,(94393/500000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 3, 2],⟨areaIndex (0,2,4),true,(313529/500000)⟩⟩, .regular ⟨.polynomial 24,[196, 1, 32],⟨areaIndex (0,3,9),true,(43273/100000)⟩⟩,
   .regular ⟨.polynomial 25,[195, 7, 162],⟨areaIndex (0,4,5),true,(48461/125000)⟩⟩, .regular ⟨.polynomial 26,[11, 174, 12],⟨areaIndex (2,5,8),true,(375091/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 35, 159],⟨areaIndex (3,5,9),true,(429757/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 160, 6],⟨areaIndex (5,8,9),true,(344191/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(344191/1000000)⟩, ⟨areaIndex (3,5,9),true,(429757/1000000)⟩, ⟨areaIndex (2,5,8),true,(375091/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(48461/125000)⟩, ⟨areaIndex (0,3,9),true,(43273/100000)⟩, ⟨areaIndex (0,2,4),true,(313529/500000)⟩,
   ⟨areaIndex (0,7,9),true,(94393/500000)⟩, ⟨areaIndex (7,8,9),true,(55457/500000)⟩, ⟨areaIndex (2,4,7),true,(188123/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(6879/31250)⟩, ⟨areaIndex (3,5,7),true,(185813/1000000)⟩, ⟨areaIndex (0,5,8),true,(25211/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 58,[12],⟨areaIndex (2,4,5),false,(108841/125000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (0,2,5),true,(48461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[158, 10, 11, 36, 6, 183, 173],⟨areaIndex (3,7,9),true,(20687/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[16, 0, 9, 204, 6, 177, 30],⟨areaIndex (4,5,7),true,(90587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[17, 1, 10, 205, 203, 176, 23],⟨areaIndex (4,7,8),true,(53483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[18, 2, 11, 206, 16, 175, 5],⟨areaIndex (5,7,8),true,(2377/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[156, 35, 194, 197, 199, 187, 18],⟨areaIndex (2,7,9),true,(24419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[6, 3, 21, 15, 6],⟨areaIndex (2,5,7),false,(320257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 4, 22, 16, 189, 179, 9],⟨areaIndex (3,7,9),true,(165757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 175, 11, 29, 8],⟨areaIndex (2,5,8),false,(296207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[0, 4, 187, 24, 22, 37, 29],⟨areaIndex (4,7,9),true,(29657/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[43, 5, 6, 177, 10, 3],⟨areaIndex (2,5,8),false,(566271/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(566271/1000000)⟩, ⟨areaIndex (4,7,9),true,(29657/125000)⟩, ⟨areaIndex (2,5,8),false,(296207/500000)⟩,
   ⟨areaIndex (3,7,9),true,(165757/1000000)⟩, ⟨areaIndex (2,5,7),false,(320257/1000000)⟩, ⟨areaIndex (2,7,9),true,(24419/250000)⟩,
   ⟨areaIndex (5,7,8),true,(2377/15625)⟩, ⟨areaIndex (4,7,8),true,(53483/500000)⟩, ⟨areaIndex (4,5,7),true,(90587/250000)⟩,
   ⟨areaIndex (3,7,9),true,(20687/125000)⟩, ⟨areaIndex (0,2,5),true,(48461/125000)⟩, ⟨areaIndex (2,4,5),false,(108841/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[44, 6, 7, 178, 39, 1],⟨areaIndex (4,8,9),true,(207267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[126, 174, 2, 9, 18, 11, 215],⟨areaIndex (0,2,7),true,(122461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[127, 175, 3, 10, 13, 26],⟨areaIndex (2,4,7),false,(76879/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[128, 176, 4, 11, 128],⟨areaIndex (4,5,7),false,(456881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[129, 177, 5, 12, 129],⟨areaIndex (4,7,9),false,(331789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[130, 17, 4, 183, 20, 35],⟨areaIndex (0,5,8),true,(208867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[131, 18, 5, 184, 131],⟨areaIndex (5,8,9),false,(48687/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[0, 26, 180, 13, 193, 191, 190],⟨areaIndex (3,4,7),true,(33843/250000)⟩⟩,
   .regular ⟨.polynomial 35,[197, 15],⟨areaIndex (2,4,5),true,(11044/15625)⟩⟩, .regular ⟨.polynomial 0,[16, 28],⟨areaIndex (4,5,9),true,(72473/100000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 31, 30],⟨areaIndex (0,2,4),true,(653173/1000000)⟩⟩, .regular ⟨.polynomial 37,[222, 5, 189],⟨areaIndex (0,4,5),true,(394867/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(394867/1000000)⟩, ⟨areaIndex (0,2,4),true,(653173/1000000)⟩, ⟨areaIndex (4,5,9),true,(72473/100000)⟩,
   ⟨areaIndex (2,4,5),true,(11044/15625)⟩, ⟨areaIndex (3,4,7),true,(33843/250000)⟩, ⟨areaIndex (5,8,9),false,(48687/100000)⟩,
   ⟨areaIndex (0,5,8),true,(208867/1000000)⟩, ⟨areaIndex (4,7,9),false,(331789/1000000)⟩, ⟨areaIndex (4,5,7),false,(456881/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(76879/250000)⟩, ⟨areaIndex (0,2,7),true,(122461/500000)⟩, ⟨areaIndex (4,8,9),true,(207267/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 60,[33, 30, 13],⟨areaIndex (0,4,9),true,(64617/100000)⟩⟩, .regular ⟨.polynomial 61,[9, 191, 20],⟨areaIndex (5,7,8),false,(51383/200000)⟩⟩,
   .regular ⟨.polynomial 66,[234, 38, 3, 219, 178],⟨areaIndex (0,2,9),true,(46893/500000)⟩⟩, .regular ⟨.polynomial 62,[25, 39, 0, 6, 183],⟨areaIndex (2,5,9),true,(132043/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 199, 3, 202, 141],⟨areaIndex (0,3,4),true,(275687/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 24, 37, 195, 13],⟨areaIndex (2,4,8),true,(101887/500000)⟩⟩,
   .regular ⟨.polynomial 46,[196, 19, 8, 25, 14],⟨areaIndex (4,8,9),true,(217969/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 9, 7, 3, 30],⟨areaIndex (0,5,9),true,(382563/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 193, 4, 28, 145],⟨areaIndex (2,5,7),true,(72147/500000)⟩⟩, .regular ⟨.polynomial 64,[0, 28, 210, 29, 7],⟨areaIndex (2,4,7),true,(191241/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 29, 211, 30, 19],⟨areaIndex (5,7,8),true,(159773/1000000)⟩⟩, .regular ⟨.polynomial 65,[1, 196, 28, 31, 18],⟨areaIndex (2,5,7),true,(40069/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(40069/250000)⟩, ⟨areaIndex (5,7,8),true,(159773/1000000)⟩, ⟨areaIndex (2,4,7),true,(191241/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(72147/500000)⟩, ⟨areaIndex (0,5,9),true,(382563/1000000)⟩, ⟨areaIndex (4,8,9),true,(217969/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(101887/500000)⟩, ⟨areaIndex (0,3,4),true,(275687/1000000)⟩, ⟨areaIndex (2,5,9),true,(132043/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(46893/500000)⟩, ⟨areaIndex (5,7,8),false,(51383/200000)⟩, ⟨areaIndex (0,4,9),true,(64617/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[9, 14, 4, 48, 189],⟨areaIndex (2,5,9),true,(26683/200000)⟩⟩, .regular ⟨.polynomial 49,[190, 149, 5, 208, 15],⟨areaIndex (0,3,9),false,(13619/20000)⟩⟩,
   .regular ⟨.polynomial 50,[219, 16, 1, 209, 150],⟨areaIndex (2,4,9),true,(3319/25000)⟩⟩, .regular ⟨.polynomial 53,[15, 216, 205, 25, 238, 3, 24],⟨areaIndex (0,5,8),true,(120979/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 31, 18, 241, 8, 20, 193],⟨areaIndex (3,5,7),true,(41957/200000)⟩⟩, .regular ⟨.polynomial 55,[12, 202, 21, 9, 242, 19, 153],⟨areaIndex (0,4,7),true,(240921/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 5, 219, 20, 12, 203, 23],⟨areaIndex (2,4,7),true,(20667/100000)⟩⟩, .regular ⟨.polynomial 22,[21, 220, 6, 38, 4, 8, 42],⟨areaIndex (7,8,9),true,(29539/250000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 205, 20, 37, 42, 33, 43],⟨areaIndex (0,7,9),true,(43939/200000)⟩⟩, .regular ⟨.polynomial 56,[31, 3, 2],⟨areaIndex (0,2,4),true,(692513/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[247, 1, 37],⟨areaIndex (0,3,9),true,(119613/250000)⟩⟩, .regular ⟨.polynomial 25,[246, 7, 213],⟨areaIndex (0,4,5),true,(213979/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(213979/500000)⟩, ⟨areaIndex (0,3,9),true,(119613/250000)⟩, ⟨areaIndex (0,2,4),true,(692513/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(43939/200000)⟩, ⟨areaIndex (7,8,9),true,(29539/250000)⟩, ⟨areaIndex (2,4,7),true,(20667/100000)⟩,
   ⟨areaIndex (0,4,7),true,(240921/1000000)⟩, ⟨areaIndex (3,5,7),true,(41957/200000)⟩, ⟨areaIndex (0,5,8),true,(120979/500000)⟩,
   ⟨areaIndex (2,4,9),true,(3319/25000)⟩, ⟨areaIndex (0,3,9),false,(13619/20000)⟩, ⟨areaIndex (2,5,9),true,(26683/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[12, 225, 13],⟨areaIndex (2,5,8),true,(413049/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 210, 5],⟨areaIndex (5,8,9),true,(370929/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11],⟨areaIndex (2,4,5),false,(21681/25000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (0,2,5),true,(213979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[208, 9, 10, 38, 5, 233, 223],⟨areaIndex (3,7,9),true,(91681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[15, 0, 8, 254, 5, 227, 31],⟨areaIndex (4,5,7),true,(75997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[16, 1, 9, 255, 253, 226, 23],⟨areaIndex (4,7,8),true,(110067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[17, 2, 10, 256, 15, 225, 5],⟨areaIndex (5,7,8),true,(42767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[206, 36, 244, 247, 249, 237, 17],⟨areaIndex (2,7,9),true,(49063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[6, 3, 21, 14, 6],⟨areaIndex (2,5,7),false,(56117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 224, 9, 28, 6, 10],⟨areaIndex (0,5,8),true,(6243/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[47, 3, 236, 23, 20, 37, 28],⟨areaIndex (4,7,9),true,(254097/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(254097/1000000)⟩, ⟨areaIndex (0,5,8),true,(6243/25000)⟩, ⟨areaIndex (2,5,7),false,(56117/200000)⟩,
   ⟨areaIndex (2,7,9),true,(49063/500000)⟩, ⟨areaIndex (5,7,8),true,(42767/250000)⟩, ⟨areaIndex (4,7,8),true,(110067/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(75997/200000)⟩, ⟨areaIndex (3,7,9),true,(91681/500000)⟩, ⟨areaIndex (0,2,5),true,(213979/500000)⟩,
   ⟨areaIndex (2,4,5),false,(21681/25000)⟩, ⟨areaIndex (5,8,9),true,(370929/1000000)⟩, ⟨areaIndex (2,5,8),true,(413049/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[44, 4, 5, 226, 9, 2],⟨areaIndex (2,5,8),false,(269449/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, false⟩,[45, 5, 6, 227, 235, 41],⟨areaIndex (3,4,8),true,(94769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[46, 6, 7, 228, 40, 2],⟨areaIndex (4,8,9),true,(56579/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[176, 224, 3, 9, 17, 11, 36],⟨areaIndex (0,2,7),true,(681/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[177, 225, 4, 10, 13, 25],⟨areaIndex (2,4,7),false,(282033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[178, 226, 5, 11, 178],⟨areaIndex (4,5,7),false,(11001/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[179, 227, 6, 12, 179],⟨areaIndex (4,7,9),false,(39269/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[180, 17, 4, 233, 180],⟨areaIndex (5,8,9),false,(467821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[0, 24, 229, 12, 242, 6, 239],⟨areaIndex (3,4,7),true,(140329/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 25],⟨areaIndex (4,5,9),true,(735073/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 28, 27],⟨areaIndex (0,2,4),true,(719991/1000000)⟩⟩, .regular ⟨.polynomial 37,[270, 12, 237],⟨areaIndex (0,4,5),true,(10893/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(10893/25000)⟩, ⟨areaIndex (0,2,4),true,(719991/1000000)⟩, ⟨areaIndex (4,5,9),true,(735073/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(140329/1000000)⟩, ⟨areaIndex (5,8,9),false,(467821/1000000)⟩, ⟨areaIndex (4,7,9),false,(39269/125000)⟩,
   ⟨areaIndex (4,5,7),false,(11001/25000)⟩, ⟨areaIndex (2,4,7),false,(282033/1000000)⟩, ⟨areaIndex (0,2,7),true,(681/2500)⟩,
   ⟨areaIndex (4,8,9),true,(56579/250000)⟩, ⟨areaIndex (3,4,8),true,(94769/1000000)⟩, ⟨areaIndex (2,5,8),false,(269449/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 60,[30, 27, 12],⟨areaIndex (0,4,9),true,(714713/1000000)⟩⟩, .regular ⟨.polynomial 67,[30, 37, 19],⟨areaIndex (2,4,5),true,(746931/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[38, 251, 18],⟨areaIndex (2,5,8),true,(53043/125000)⟩⟩, .regular ⟨.polynomial 69,[13, 245, 241],⟨areaIndex (3,4,5),true,(280769/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[35, 23, 237],⟨areaIndex (3,5,9),true,(486147/1000000)⟩⟩, .regular ⟨.polynomial 61,[11, 243, 22],⟨areaIndex (5,7,8),false,(236973/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[286, 39, 7, 271, 230],⟨areaIndex (0,2,9),true,(102213/1000000)⟩⟩, .regular ⟨.polynomial 62,[27, 40, 0, 5, 235],⟨areaIndex (2,5,9),true,(151049/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[4, 25, 11, 246, 14],⟨areaIndex (3,4,8),true,(49943/500000)⟩⟩, .regular ⟨.polynomial 46,[247, 21, 11, 26, 15],⟨areaIndex (4,8,9),true,(47513/200000)⟩⟩,
   .regular ⟨.polynomial 72,[30, 28, 10, 46, 31],⟨areaIndex (0,5,7),true,(268037/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 13, 11, 3, 32],⟨areaIndex (0,5,9),true,(438627/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(438627/1000000)⟩, ⟨areaIndex (0,5,7),true,(268037/1000000)⟩, ⟨areaIndex (4,8,9),true,(47513/200000)⟩,
   ⟨areaIndex (3,4,8),true,(49943/500000)⟩, ⟨areaIndex (2,5,9),true,(151049/1000000)⟩, ⟨areaIndex (0,2,9),true,(102213/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(236973/1000000)⟩, ⟨areaIndex (3,5,9),true,(486147/1000000)⟩, ⟨areaIndex (3,4,5),true,(280769/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(53043/125000)⟩, ⟨areaIndex (2,4,5),true,(746931/1000000)⟩, ⟨areaIndex (0,4,9),true,(714713/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[10, 245, 4, 30, 197],⟨areaIndex (2,5,7),true,(161167/1000000)⟩⟩, .regular ⟨.polynomial 64,[0, 30, 262, 31, 7],⟨areaIndex (2,4,7),true,(111991/500000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 31, 263, 32, 21],⟨areaIndex (5,7,8),true,(188197/1000000)⟩⟩, .regular ⟨.polynomial 65,[1, 248, 30, 33, 20],⟨areaIndex (2,5,7),true,(36999/200000)⟩⟩,
   .regular ⟨.polynomial 73,[265, 28, 31, 33, 23],⟨areaIndex (7,8,9),true,(122083/1000000)⟩⟩, .regular ⟨.polynomial 74,[14, 34, 266, 255, 11],⟨areaIndex (2,4,8),true,(233593/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 20, 6, 51, 243],⟨areaIndex (2,5,9),true,(18941/125000)⟩⟩, .regular ⟨.polynomial 49,[244, 203, 7, 262, 21],⟨areaIndex (0,3,9),false,(26571/40000)⟩⟩,
   .regular ⟨.polynomial 75,[19, 253, 8, 32, 205],⟨areaIndex (0,7,9),true,(226037/1000000)⟩⟩, .regular ⟨.polynomial 50,[274, 23, 2, 264, 205],⟨areaIndex (2,4,9),true,(137163/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 5, 37, 12, 27],⟨areaIndex (2,8,9),true,(63753/500000)⟩⟩, .regular ⟨.polynomial 15,[41, 16, 256, 24, 35, 43, 208],⟨areaIndex (0,2,7),true,(272559/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(272559/1000000)⟩, ⟨areaIndex (2,8,9),true,(63753/500000)⟩, ⟨areaIndex (2,4,9),true,(137163/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(226037/1000000)⟩, ⟨areaIndex (0,3,9),false,(26571/40000)⟩, ⟨areaIndex (2,5,9),true,(18941/125000)⟩,
   ⟨areaIndex (2,4,8),true,(233593/1000000)⟩, ⟨areaIndex (7,8,9),true,(122083/1000000)⟩, ⟨areaIndex (2,5,7),true,(36999/200000)⟩,
   ⟨areaIndex (5,7,8),true,(188197/1000000)⟩, ⟨areaIndex (2,4,7),true,(111991/500000)⟩, ⟨areaIndex (2,5,7),true,(161167/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[20, 3, 26, 297, 267, 13, 208],⟨areaIndex (0,4,7),true,(260761/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 274, 263, 1, 296, 9, 32],⟨areaIndex (0,5,8),true,(58911/200000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 3, 259, 8, 28, 275, 37],⟨areaIndex (4,7,9),true,(257073/1000000)⟩⟩, .regular ⟨.polynomial 77,[45, 280, 11, 270, 13, 22, 48],⟨areaIndex (3,7,9),true,(186143/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[31, 2, 3, 270, 301, 266, 22],⟨areaIndex (0,3,4),true,(15663/50000)⟩⟩, .regular ⟨.polynomial 55,[0, 262, 32, 17, 302, 31, 213],⟨areaIndex (0,4,7),true,(264577/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 11, 279, 32, 12, 263, 34],⟨areaIndex (2,4,7),true,(45643/200000)⟩⟩, .regular ⟨.polynomial 22,[33, 280, 12, 48, 9, 16, 52],⟨areaIndex (7,8,9),true,(127823/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 265, 32, 47, 52, 5, 53],⟨areaIndex (0,7,9),true,(31671/125000)⟩⟩, .regular ⟨.polynomial 24,[306, 0, 5],⟨areaIndex (0,3,9),true,(532511/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[305, 8, 272],⟨areaIndex (0,4,5),true,(96111/200000)⟩⟩, .regular ⟨.polynomial 79,[26, 277, 273],⟨areaIndex (3,4,5),true,(142943/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(142943/500000)⟩, ⟨areaIndex (0,4,5),true,(96111/200000)⟩, ⟨areaIndex (0,3,9),true,(532511/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(31671/125000)⟩, ⟨areaIndex (7,8,9),true,(127823/1000000)⟩, ⟨areaIndex (2,4,7),true,(45643/200000)⟩,
   ⟨areaIndex (0,4,7),true,(264577/1000000)⟩, ⟨areaIndex (0,3,4),true,(15663/50000)⟩, ⟨areaIndex (3,7,9),true,(186143/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(257073/1000000)⟩, ⟨areaIndex (0,5,8),true,(58911/200000)⟩, ⟨areaIndex (0,4,7),true,(260761/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 80,[274, 53, 21],⟨areaIndex (4,5,7),true,(12227/31250)⟩⟩, .regular ⟨.polynomial 81,[222, 10, 270],⟨areaIndex (4,5,7),false,(54633/125000)⟩⟩,
   .regular ⟨.polynomial 81,[1, 11, 271],⟨areaIndex (4,5,9),true,(741337/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 272, 7],⟨areaIndex (5,8,9),true,(20451/50000)⟩⟩,
   .regular ⟨.polynomial 58,[18],⟨areaIndex (2,4,5),false,(862837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[269, 10, 11, 17, 7, 294, 284],⟨areaIndex (3,7,9),true,(25847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[22, 0, 9, 315, 7, 6, 3],⟨areaIndex (4,5,7),true,(205123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[23, 1, 10, 316, 314, 34, 33],⟨areaIndex (4,7,8),true,(23173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[24, 2, 11, 317, 18, 286, 4],⟨areaIndex (5,7,8),true,(199983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[4, 2, 29, 14, 4],⟨areaIndex (2,4,7),false,(66899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[8, 1, 2, 284, 0, 30],⟨areaIndex (2,7,8),false,(3627/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(3627/40000)⟩, ⟨areaIndex (2,4,7),false,(66899/250000)⟩, ⟨areaIndex (5,7,8),true,(199983/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(23173/200000)⟩, ⟨areaIndex (4,5,7),true,(205123/500000)⟩, ⟨areaIndex (3,7,9),true,(25847/125000)⟩,
   ⟨areaIndex (2,4,5),false,(862837/1000000)⟩, ⟨areaIndex (5,8,9),true,(20451/50000)⟩, ⟨areaIndex (4,5,9),true,(741337/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(54633/125000)⟩, ⟨areaIndex (4,5,7),true,(12227/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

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
  exact false_of_endpoints (l := 296) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (3627/40000)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmmStage0
