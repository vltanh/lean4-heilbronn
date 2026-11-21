module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmpStage0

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
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(286559739199/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95149027/100000000)⟩,
   ⟨areaIndex (1,5,9),false,(47864136579/50000000000)⟩, ⟨areaIndex (1,4,9),false,(168890436071/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(28851956681/40000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,8),false,(775759536929/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(218008132563/250000000000)⟩, ⟨areaIndex (0,1,4),false,(46543580323/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(213440260801/500000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(52161/100000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(31109563929/200000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95149027/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47864136579/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (168890436071/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (775759536929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (213440260801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (52161/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (31109563929/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 7 0 2 4 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (0,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,5,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 7 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 5 0 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 7 2 3 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 8 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 7 3 4 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hbox hs,
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 22],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 34, 23],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[64, 52, 61, 57, 18],⟨areaIndex (0,2,5),true,(49991/500000)⟩⟩, .regular ⟨.polynomial 2,[65, 37, 0, 49, 17],⟨areaIndex (1,2,5),true,(52427/500000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 34, 39, 38, 6],⟨areaIndex (2,4,9),true,(102557/1000000)⟩⟩, .regular ⟨.polynomial 4,[39, 34, 38, 37, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 28, 55, 40, 17],⟨areaIndex (2,4,8),true,(72851/500000)⟩⟩, .regular ⟨.polynomial 6,[66, 41, 57, 3, 12],⟨areaIndex (0,2,5),true,(21279/200000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 30, 57, 39, 7],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 67, 59, 54, 1, 49, 23],⟨areaIndex (1,5,7),true,(28467/250000)⟩⟩,
   .regular ⟨.polynomial 9,[59, 1, 32],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 10,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (1,5,7),true,(28467/250000)⟩,
   ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (0,2,5),true,(21279/200000)⟩, ⟨areaIndex (2,4,8),true,(72851/500000)⟩,
   ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(102557/1000000)⟩, ⟨areaIndex (1,2,5),true,(52427/500000)⟩,
   ⟨areaIndex (0,2,5),true,(49991/500000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[42],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 12 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [36, 13] ⟨areaIndex (3,5,7),true,(61347/500000)⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 14,[43],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 15,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[32, 53, 69, 71, 6, 51, 45],⟨areaIndex (4,5,7),true,(324201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[33, 54, 70, 72, 67, 11, 45],⟨areaIndex (4,7,8),true,(4931/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 55, 71, 73, 10, 50, 44],⟨areaIndex (5,7,8),true,(56889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[32, 49, 68, 74, 71, 55, 44],⟨areaIndex (3,7,9),true,(57649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[32, 43, 12, 70, 35, 34],⟨areaIndex (0,2,8),false,(763247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[33, 44, 13, 71, 32, 31],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[34, 45, 14, 72, 81, 63, 13],⟨areaIndex (1,7,8),true,(95501/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(95501/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (0,2,8),false,(763247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(57649/500000)⟩, ⟨areaIndex (5,7,8),true,(56889/500000)⟩, ⟨areaIndex (4,7,8),true,(4931/50000)⟩,
   ⟨areaIndex (4,5,7),true,(324201/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (3,5,7),true,(61347/500000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[35, 46, 15, 73, 9, 25],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 42, 72, 73, 87, 69, 68],⟨areaIndex (1,2,7),true,(11533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[34, 20, 66, 0, 83, 79, 75],⟨areaIndex (0,7,8),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[33, 13, 17, 68, 70, 62, 57],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[31, 47, 67, 18, 70, 56, 54],⟨areaIndex (3,4,7),true,(129139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 15, 61, 65, 91, 90, 88],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[31, 52, 61, 23, 15, 19],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 11, 60, 63, 65, 24],⟨areaIndex (2,4,7),true,(24567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 12, 61, 64, 27, 53, 52],⟨areaIndex (4,7,9),true,(121919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[33, 55, 58, 60, 94, 93, 92],⟨areaIndex (0,1,8),true,(133331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[34, 56, 59, 61, 90, 89, 19],⟨areaIndex (0,2,8),true,(159901/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[35, 57, 60, 62, 14, 2, 54],⟨areaIndex (7,8,9),true,(10131/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(10131/100000)⟩, ⟨areaIndex (0,2,8),true,(159901/500000)⟩, ⟨areaIndex (0,1,8),true,(133331/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(121919/1000000)⟩, ⟨areaIndex (2,4,7),true,(24567/200000)⟩, ⟨areaIndex (0,5,8),true,(60729/500000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (3,4,7),true,(129139/1000000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(57647/500000)⟩, ⟨areaIndex (1,2,7),true,(11533/100000)⟩, ⟨areaIndex (2,5,8),false,(635747/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 54, 56, 58, 46, 45],⟨areaIndex (0,8,9),false,(766611/1000000)⟩⟩, .support 16 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [98, 44] ⟨areaIndex (0,1,4),true,(42549/250000)⟩,
   .regular ⟨.polynomial 17,[67, 19],⟨areaIndex (2,4,5),true,(69847/100000)⟩⟩, .regular ⟨.polynomial 18,[9, 91, 80],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[92, 87, 19],⟨areaIndex (0,3,9),true,(150649/500000)⟩⟩, .regular ⟨.polynomial 20,[90, 10, 63],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 18, 71],⟨areaIndex (1,2,8),true,(303831/1000000)⟩⟩, .regular ⟨.polynomial 22,[84, 83, 14],⟨areaIndex (1,3,4),true,(315139/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[76, 73, 24],⟨areaIndex (2,5,8),true,(149889/500000)⟩⟩, .regular ⟨.polynomial 24,[77, 17, 64],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[60, 30, 31, 84, 7],⟨areaIndex (0,2,3),false,(215303/250000)⟩⟩, .regular ⟨.polynomial 26,[102, 79, 32, 15, 48],⟨areaIndex (0,2,7),true,(23783/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23783/250000)⟩, ⟨areaIndex (0,2,3),false,(215303/250000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(149889/500000)⟩, ⟨areaIndex (1,3,4),true,(315139/1000000)⟩, ⟨areaIndex (1,2,8),true,(303831/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(153729/500000)⟩, ⟨areaIndex (0,3,9),true,(150649/500000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(69847/100000)⟩, ⟨areaIndex (0,1,4),true,(42549/250000)⟩, ⟨areaIndex (0,8,9),false,(766611/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[86, 2, 83, 9, 32],⟨areaIndex (2,4,9),true,(34697/250000)⟩⟩, .regular ⟨.polynomial 4,[10, 78, 42, 81, 24],⟨areaIndex (2,4,7),true,(123489/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[87, 76, 85, 78, 33],⟨areaIndex (3,5,9),true,(53633/250000)⟩⟩, .regular ⟨.polynomial 28,[106, 79, 9, 89, 52],⟨areaIndex (0,3,4),true,(206379/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[107, 74, 101, 13, 63],⟨areaIndex (2,4,8),true,(73119/500000)⟩⟩, .regular ⟨.polynomial 29,[14, 79, 4, 81, 40],⟨areaIndex (2,3,4),true,(143799/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 76, 12, 9, 55],⟨areaIndex (0,5,8),true,(26983/200000)⟩⟩, .regular ⟨.polynomial 8,[16, 25, 13, 29, 40, 95, 69],⟨areaIndex (1,5,7),true,(81639/500000)⟩⟩,
   .regular ⟨.polynomial 31,[82, 30, 7, 97, 91, 96, 39],⟨areaIndex (1,7,9),true,(13187/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 89, 28, 42, 109, 18, 41],⟨areaIndex (0,4,7),true,(42067/250000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 5, 12, 85, 93, 80, 42],⟨areaIndex (4,8,9),true,(93749/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 78, 85, 91, 94, 41, 47],⟨areaIndex (3,5,7),true,(341/2000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(341/2000)⟩, ⟨areaIndex (4,8,9),true,(93749/1000000)⟩, ⟨areaIndex (0,4,7),true,(42067/250000)⟩,
   ⟨areaIndex (1,7,9),true,(13187/125000)⟩, ⟨areaIndex (1,5,7),true,(81639/500000)⟩, ⟨areaIndex (0,5,8),true,(26983/200000)⟩,
   ⟨areaIndex (2,3,4),true,(143799/1000000)⟩, ⟨areaIndex (2,4,8),true,(73119/500000)⟩, ⟨areaIndex (0,3,4),true,(206379/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(53633/250000)⟩, ⟨areaIndex (2,4,7),true,(123489/1000000)⟩, ⟨areaIndex (2,4,9),true,(34697/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[86, 15, 11, 85, 95, 82, 43],⟨areaIndex (5,8,9),true,(80777/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 80, 89, 33, 22, 40, 45],⟨areaIndex (4,7,9),true,(17299/100000)⟩⟩,
   .regular ⟨.polynomial 9,[111, 7, 84],⟨areaIndex (0,4,5),true,(64183/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 110, 1],⟨areaIndex (0,4,9),true,(217129/500000)⟩⟩,
   .regular ⟨.polynomial 38,[86, 5, 3],⟨areaIndex (4,5,9),true,(348303/1000000)⟩⟩, .regular ⟨.polynomial 10,[26],⟨areaIndex (2,4,9),false,(30153/100000)⟩⟩,
   .regular ⟨.polynomial 11,[20],⟨areaIndex (4,5,9),false,(703531/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (0,2,5),true,(64183/200000)⟩⟩,
   .regular ⟨.polynomial 15,[14],⟨areaIndex (2,4,5),false,(856201/1000000)⟩⟩, .regular ⟨.polynomial 15,[30],⟨areaIndex (2,3,4),false,(30153/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[23, 106, 122, 22, 7, 31, 98],⟨areaIndex (4,5,7),true,(328823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[24, 107, 123, 23, 120, 18, 98],⟨areaIndex (4,7,8),true,(98749/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(98749/1000000)⟩, ⟨areaIndex (4,5,7),true,(328823/1000000)⟩, ⟨areaIndex (2,3,4),false,(30153/100000)⟩,
   ⟨areaIndex (2,4,5),false,(856201/1000000)⟩, ⟨areaIndex (0,2,5),true,(64183/200000)⟩, ⟨areaIndex (4,5,9),false,(703531/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(30153/100000)⟩, ⟨areaIndex (4,5,9),true,(348303/1000000)⟩, ⟨areaIndex (0,4,9),true,(217129/500000)⟩,
   ⟨areaIndex (0,4,5),true,(64183/200000)⟩, ⟨areaIndex (4,7,9),true,(17299/100000)⟩, ⟨areaIndex (5,8,9),true,(80777/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 108, 124, 24, 17, 27, 97],⟨areaIndex (5,7,8),true,(23971/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[87, 23, 15, 25, 32, 108, 99],⟨areaIndex (3,7,9),true,(122177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[85, 96, 19, 123, 44, 114, 18],⟨areaIndex (1,7,8),true,(104299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[86, 97, 20, 124, 7, 6],⟨areaIndex (2,5,8),false,(612489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[87, 98, 21, 125, 35, 102, 25],⟨areaIndex (3,8,9),true,(132533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[88, 99, 22, 126, 13, 12],⟨areaIndex (4,8,9),true,(93797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 42, 125, 51, 140, 35, 121],⟨areaIndex (1,2,7),true,(7411/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[87, 29, 119, 0, 45, 44, 128],⟨areaIndex (0,7,8),true,(31651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[86, 20, 24, 121, 123, 115, 34],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[84, 100, 24, 25, 37, 109, 107],⟨areaIndex (3,4,7),true,(67539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[66, 22, 114, 118, 144, 42, 141],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 105, 38, 30, 15, 20],⟨areaIndex (0,5,8),true,(73609/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(73609/500000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,4,7),true,(67539/500000)⟩,
   ⟨areaIndex (2,7,9),true,(11211/100000)⟩, ⟨areaIndex (0,7,8),true,(31651/250000)⟩, ⟨areaIndex (1,2,7),true,(7411/62500)⟩,
   ⟨areaIndex (4,8,9),true,(93797/1000000)⟩, ⟨areaIndex (3,8,9),true,(132533/1000000)⟩, ⟨areaIndex (2,5,8),false,(612489/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(104299/1000000)⟩, ⟨areaIndex (3,7,9),true,(122177/1000000)⟩, ⟨areaIndex (5,7,8),true,(23971/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 11, 113, 116, 45, 31],⟨areaIndex (2,4,7),true,(6413/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[85, 107, 110, 112, 45, 47, 144],⟨areaIndex (0,1,8),true,(139601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[86, 108, 111, 113, 12, 24, 105],⟨areaIndex (7,8,9),true,(55357/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 26, 9, 109, 97, 96],⟨areaIndex (0,8,9),false,(47737/62500)⟩⟩,
   .support 16 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [48, 95] ⟨areaIndex (0,1,4),true,(184831/1000000)⟩, .regular ⟨.polynomial 17,[118, 17],⟨areaIndex (2,4,5),true,(698599/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 142, 131],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 19,[143, 138, 17],⟨areaIndex (0,3,9),true,(308177/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[141, 8, 114],⟨areaIndex (0,4,5),true,(166609/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 140, 6],⟨areaIndex (0,8,9),true,(165159/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 19, 123],⟨areaIndex (1,2,8),true,(2527/8000)⟩⟩, .regular ⟨.polynomial 22,[136, 135, 13],⟨areaIndex (1,3,4),true,(160539/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(160539/500000)⟩, ⟨areaIndex (1,2,8),true,(2527/8000)⟩, ⟨areaIndex (0,8,9),true,(165159/500000)⟩,
   ⟨areaIndex (0,4,5),true,(166609/500000)⟩, ⟨areaIndex (0,3,9),true,(308177/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩,
   ⟨areaIndex (2,4,5),true,(698599/1000000)⟩, ⟨areaIndex (0,1,4),true,(184831/1000000)⟩, ⟨areaIndex (0,8,9),false,(47737/62500)⟩,
   ⟨areaIndex (7,8,9),true,(55357/500000)⟩, ⟨areaIndex (0,1,8),true,(139601/1000000)⟩, ⟨areaIndex (2,4,7),true,(6413/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[128, 125, 23],⟨areaIndex (2,5,8),true,(61171/200000)⟩⟩, .regular ⟨.polynomial 24,[129, 16, 116],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩,
   .regular ⟨.polynomial 25,[112, 82, 30, 44, 8],⟨areaIndex (0,2,3),false,(843789/1000000)⟩⟩, .regular ⟨.polynomial 26,[154, 131, 31, 14, 30],⟨areaIndex (0,2,7),true,(10473/100000)⟩⟩,
   .regular ⟨.polynomial 3,[46, 2, 135, 10, 84],⟨areaIndex (2,4,9),true,(74783/500000)⟩⟩, .regular ⟨.polynomial 4,[11, 130, 48, 133, 25],⟨areaIndex (2,4,7),true,(128279/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[139, 128, 137, 130, 32],⟨areaIndex (3,5,9),true,(13607/62500)⟩⟩, .regular ⟨.polynomial 28,[158, 131, 10, 49, 34],⟨areaIndex (0,3,4),true,(112967/500000)⟩⟩,
   .regular ⟨.polynomial 5,[159, 126, 153, 14, 115],⟨areaIndex (2,4,8),true,(146253/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 131, 4, 133, 38],⟨areaIndex (2,3,4),true,(151661/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 35, 13, 138, 37],⟨areaIndex (0,5,7),true,(1993/12500)⟩⟩, .regular ⟨.polynomial 30,[39, 129, 14, 10, 38],⟨areaIndex (0,5,8),true,(15389/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(15389/100000)⟩, ⟨areaIndex (0,5,7),true,(1993/12500)⟩, ⟨areaIndex (2,3,4),true,(151661/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146253/1000000)⟩, ⟨areaIndex (0,3,4),true,(112967/500000)⟩, ⟨areaIndex (3,5,9),true,(13607/62500)⟩,
   ⟨areaIndex (2,4,7),true,(128279/1000000)⟩, ⟨areaIndex (2,4,9),true,(74783/500000)⟩, ⟨areaIndex (0,2,7),true,(10473/100000)⟩,
   ⟨areaIndex (0,2,3),false,(843789/1000000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,5,8),true,(61171/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[18, 25, 15, 29, 40, 148, 122],⟨areaIndex (1,5,7),true,(86917/500000)⟩⟩, .regular ⟨.polynomial 31,[135, 30, 8, 150, 144, 149, 39],⟨areaIndex (1,7,9),true,(22277/200000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 142, 28, 42, 162, 20, 94],⟨areaIndex (0,4,7),true,(11211/62500)⟩⟩, .regular ⟨.polynomial 41,[139, 30, 8, 9, 137, 143, 44],⟨areaIndex (2,3,7),true,(1929/20000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 7, 14, 139, 147, 134, 96],⟨areaIndex (4,8,9),true,(9461/100000)⟩⟩, .regular ⟨.polynomial 34,[7, 132, 139, 145, 148, 42, 47],⟨areaIndex (3,5,7),true,(176877/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[140, 17, 13, 139, 149, 136, 44],⟨areaIndex (5,8,9),true,(169147/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 134, 143, 34, 25, 41, 99],⟨areaIndex (4,7,9),true,(7253/40000)⟩⟩,
   .regular ⟨.polynomial 9,[165, 8, 138],⟨areaIndex (0,4,5),true,(33989/100000)⟩⟩, .regular ⟨.polynomial 37,[6, 164, 1],⟨areaIndex (0,4,9),true,(453701/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 165, 137],⟨areaIndex (0,5,9),true,(2159/6250)⟩⟩, .regular ⟨.polynomial 38,[141, 6, 4],⟨areaIndex (4,5,9),true,(356757/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(356757/1000000)⟩, ⟨areaIndex (0,5,9),true,(2159/6250)⟩, ⟨areaIndex (0,4,9),true,(453701/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(33989/100000)⟩, ⟨areaIndex (4,7,9),true,(7253/40000)⟩, ⟨areaIndex (5,8,9),true,(169147/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(176877/1000000)⟩, ⟨areaIndex (4,8,9),true,(9461/100000)⟩, ⟨areaIndex (2,3,7),true,(1929/20000)⟩,
   ⟨areaIndex (0,4,7),true,(11211/62500)⟩, ⟨areaIndex (1,7,9),true,(22277/200000)⟩, ⟨areaIndex (1,5,7),true,(86917/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[30],⟨areaIndex (2,4,9),false,(301401/1000000)⟩⟩, .regular ⟨.polynomial 11,[23],⟨areaIndex (4,5,9),false,(70189/100000)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (0,2,5),true,(33989/100000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (2,4,5),false,(848339/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[34],⟨areaIndex (2,3,4),false,(301401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[26, 13, 177, 25, 8, 35, 153],⟨areaIndex (4,5,7),true,(332207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[27, 14, 178, 26, 175, 21, 153],⟨areaIndex (4,7,8),true,(98869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[28, 15, 179, 27, 19, 30, 152],⟨areaIndex (5,7,8),true,(6171/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[106, 157, 48, 28, 36, 163, 51],⟨areaIndex (3,7,9),true,(124643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[140, 151, 21, 178, 46, 169, 20],⟨areaIndex (1,7,8),true,(21187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[141, 152, 22, 179, 7, 6],⟨areaIndex (2,5,8),false,(302119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[142, 153, 23, 180, 39, 157, 28],⟨areaIndex (3,8,9),true,(66869/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(66869/500000)⟩, ⟨areaIndex (2,5,8),false,(302119/500000)⟩, ⟨areaIndex (1,7,8),true,(21187/200000)⟩,
   ⟨areaIndex (3,7,9),true,(124643/1000000)⟩, ⟨areaIndex (5,7,8),true,(6171/50000)⟩, ⟨areaIndex (4,7,8),true,(98869/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(332207/1000000)⟩, ⟨areaIndex (2,3,4),false,(301401/1000000)⟩, ⟨areaIndex (2,4,5),false,(848339/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(33989/100000)⟩, ⟨areaIndex (4,5,9),false,(70189/100000)⟩, ⟨areaIndex (2,4,9),false,(301401/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[143, 154, 24, 181, 14, 12],⟨areaIndex (4,8,9),true,(97141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[45, 46, 180, 53, 195, 38, 176],⟨areaIndex (1,2,7),true,(120137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[140, 20, 25, 175, 177, 169, 36],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[139, 19, 25, 175, 49, 184, 41],⟨areaIndex (0,7,8),true,(64571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[139, 155, 26, 27, 40, 164, 162],⟨areaIndex (3,4,7),true,(136799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[121, 23, 169, 25, 199, 46, 196],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 160, 41, 33, 15, 21],⟨areaIndex (0,5,8),true,(79901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 11, 168, 171, 49, 34],⟨areaIndex (2,4,7),true,(130033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[140, 162, 165, 167, 49, 51, 199],⟨areaIndex (0,1,8),true,(71239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[141, 163, 166, 168, 49, 23, 22],⟨areaIndex (0,8,9),true,(337837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[142, 164, 167, 169, 13, 26, 161],⟨areaIndex (7,8,9),true,(112467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 28, 10, 165, 153, 152],⟨areaIndex (0,8,9),false,(2386/3125)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(2386/3125)⟩, ⟨areaIndex (7,8,9),true,(112467/1000000)⟩, ⟨areaIndex (0,8,9),true,(337837/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(71239/500000)⟩, ⟨areaIndex (2,4,7),true,(130033/1000000)⟩, ⟨areaIndex (0,5,8),true,(79901/500000)⟩,
   ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (3,4,7),true,(136799/1000000)⟩, ⟨areaIndex (0,7,8),true,(64571/500000)⟩,
   ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (1,2,7),true,(120137/1000000)⟩, ⟨areaIndex (4,8,9),true,(97141/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 16 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [53, 151] ⟨areaIndex (0,1,4),true,(186719/1000000)⟩, .regular ⟨.polynomial 17,[174, 18],⟨areaIndex (2,4,5),true,(698719/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 198, 187],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 19,[199, 194, 18],⟨areaIndex (0,3,9),true,(310643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[197, 9, 170],⟨areaIndex (0,4,5),true,(172901/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 19, 178],⟨areaIndex (1,2,8),true,(9971/31250)⟩⟩,
   .regular ⟨.polynomial 22,[191, 190, 13],⟨areaIndex (1,3,4),true,(322799/1000000)⟩⟩, .regular ⟨.polynomial 23,[183, 180, 23],⟨areaIndex (2,5,8),true,(15471/50000)⟩⟩,
   .regular ⟨.polynomial 24,[184, 17, 171],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 43,[175, 20, 38],⟨areaIndex (4,5,9),true,(44911/125000)⟩⟩,
   .regular ⟨.polynomial 25,[168, 138, 31, 48, 8],⟨areaIndex (0,2,3),false,(417957/500000)⟩⟩, .regular ⟨.polynomial 26,[210, 187, 32, 15, 31],⟨areaIndex (0,2,7),true,(683/6250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(683/6250)⟩, ⟨areaIndex (0,2,3),false,(417957/500000)⟩, ⟨areaIndex (4,5,9),true,(44911/125000)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (2,5,8),true,(15471/50000)⟩, ⟨areaIndex (1,3,4),true,(322799/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(9971/31250)⟩, ⟨areaIndex (0,4,5),true,(172901/500000)⟩, ⟨areaIndex (0,3,9),true,(310643/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(698719/1000000)⟩, ⟨areaIndex (0,1,4),true,(186719/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[50, 3, 191, 10, 140],⟨areaIndex (2,4,9),true,(30573/200000)⟩⟩, .regular ⟨.polynomial 4,[11, 186, 52, 189, 26],⟨areaIndex (2,4,7),true,(32513/250000)⟩⟩,
   .regular ⟨.polynomial 27,[195, 184, 193, 186, 33],⟨areaIndex (3,5,9),true,(43561/200000)⟩⟩, .regular ⟨.polynomial 28,[214, 187, 10, 53, 35],⟨areaIndex (0,3,4),true,(116683/500000)⟩⟩,
   .regular ⟨.polynomial 5,[215, 182, 209, 14, 171],⟨areaIndex (2,4,8),true,(36567/250000)⟩⟩, .regular ⟨.polynomial 44,[210, 7, 43, 183, 172],⟨areaIndex (4,8,9),true,(24361/250000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 188, 5, 190, 40],⟨areaIndex (2,3,4),true,(153343/1000000)⟩⟩, .regular ⟨.polynomial 30,[40, 185, 14, 11, 39],⟨areaIndex (0,5,8),true,(163387/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 26, 15, 30, 41, 204, 178],⟨areaIndex (1,5,7),true,(178473/1000000)⟩⟩, .regular ⟨.polynomial 31,[191, 31, 8, 206, 200, 205, 40],⟨areaIndex (1,7,9),true,(112933/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 198, 29, 43, 218, 20, 150],⟨areaIndex (0,4,7),true,(46179/250000)⟩⟩, .regular ⟨.polynomial 41,[195, 32, 8, 9, 193, 199, 45],⟨areaIndex (2,3,7),true,(97303/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(97303/1000000)⟩, ⟨areaIndex (0,4,7),true,(46179/250000)⟩, ⟨areaIndex (1,7,9),true,(112933/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(178473/1000000)⟩, ⟨areaIndex (0,5,8),true,(163387/1000000)⟩, ⟨areaIndex (2,3,4),true,(153343/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(24361/250000)⟩, ⟨areaIndex (2,4,8),true,(36567/250000)⟩, ⟨areaIndex (0,3,4),true,(116683/500000)⟩,
   ⟨areaIndex (3,5,9),true,(43561/200000)⟩, ⟨areaIndex (2,4,7),true,(32513/250000)⟩, ⟨areaIndex (2,4,9),true,(30573/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[5, 187, 194, 200, 203, 42, 47],⟨areaIndex (3,5,7),true,(44629/250000)⟩⟩, .regular ⟨.polynomial 35,[195, 17, 12, 194, 204, 191, 44],⟨areaIndex (5,8,9),true,(85669/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 189, 198, 35, 24, 41, 154],⟨areaIndex (4,7,9),true,(46003/250000)⟩⟩, .regular ⟨.polynomial 45,[15, 223, 3],⟨areaIndex (0,2,3),true,(299583/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[221, 8, 194],⟨areaIndex (0,4,5),true,(349387/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 220, 2],⟨areaIndex (0,4,9),true,(14429/31250)⟩⟩,
   .regular ⟨.polynomial 38,[196, 12, 4],⟨areaIndex (4,5,9),true,(180891/500000)⟩⟩, .regular ⟨.polynomial 10,[29],⟨areaIndex (2,4,9),false,(301281/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23],⟨areaIndex (4,5,9),false,(87717/125000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (0,2,5),true,(349387/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(846657/1000000)⟩⟩, .regular ⟨.polynomial 15,[33],⟨areaIndex (2,3,4),false,(301281/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(301281/1000000)⟩, ⟨areaIndex (2,4,5),false,(846657/1000000)⟩, ⟨areaIndex (0,2,5),true,(349387/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(87717/125000)⟩, ⟨areaIndex (2,4,9),false,(301281/1000000)⟩, ⟨areaIndex (4,5,9),true,(180891/500000)⟩,
   ⟨areaIndex (0,4,9),true,(14429/31250)⟩, ⟨areaIndex (0,4,5),true,(349387/1000000)⟩, ⟨areaIndex (0,2,3),true,(299583/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(46003/250000)⟩, ⟨areaIndex (5,8,9),true,(85669/500000)⟩, ⟨areaIndex (3,5,7),true,(44629/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[25, 12, 232, 24, 7, 34, 208],⟨areaIndex (4,5,7),true,(333889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[26, 13, 233, 25, 230, 20, 208],⟨areaIndex (4,7,8),true,(49463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 14, 234, 26, 18, 30, 207],⟨areaIndex (5,7,8),true,(125271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[161, 212, 47, 27, 35, 218, 51],⟨areaIndex (3,7,9),true,(15669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[195, 206, 20, 233, 46, 224, 19],⟨areaIndex (1,7,8),true,(106539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[196, 207, 21, 234, 7, 6],⟨areaIndex (2,5,8),false,(30091/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[197, 208, 22, 235, 38, 212, 27],⟨areaIndex (3,8,9),true,(26809/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[198, 209, 23, 236, 13, 12],⟨areaIndex (4,8,9),true,(19741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 45, 235, 52, 250, 38, 231],⟨areaIndex (1,2,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[195, 20, 24, 230, 232, 224, 36],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[194, 19, 24, 230, 49, 239, 48],⟨areaIndex (0,7,8),true,(26149/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[194, 210, 25, 26, 40, 219, 217],⟨areaIndex (3,4,7),true,(137267/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(137267/1000000)⟩, ⟨areaIndex (0,7,8),true,(26149/200000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(15067/125000)⟩, ⟨areaIndex (4,8,9),true,(19741/200000)⟩, ⟨areaIndex (3,8,9),true,(26809/200000)⟩,
   ⟨areaIndex (2,5,8),false,(30091/50000)⟩, ⟨areaIndex (1,7,8),true,(106539/1000000)⟩, ⟨areaIndex (3,7,9),true,(15669/125000)⟩,
   ⟨areaIndex (5,7,8),true,(125271/1000000)⟩, ⟨areaIndex (4,7,8),true,(49463/500000)⟩, ⟨areaIndex (4,5,7),true,(333889/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[176, 23, 224, 24, 254, 45, 251],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 215, 41, 32, 15, 20],⟨areaIndex (0,5,8),true,(33213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 11, 223, 226, 48, 33],⟨areaIndex (2,4,7),true,(8161/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[195, 217, 220, 222, 48, 50, 254],⟨areaIndex (0,1,8),true,(142849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[196, 218, 221, 223, 24, 251, 18],⟨areaIndex (0,2,8),true,(85923/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[197, 219, 222, 224, 13, 26, 216],⟨areaIndex (7,8,9),true,(56509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 28, 10, 220, 208, 207],⟨areaIndex (0,8,9),false,(381747/500000)⟩⟩, .support 16 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [52, 206] ⟨areaIndex (0,1,4),true,(186963/1000000)⟩,
   .regular ⟨.polynomial 17,[229, 18],⟨areaIndex (2,4,5),true,(87347/125000)⟩⟩, .regular ⟨.polynomial 18,[8, 253, 242],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 19,[254, 249, 18],⟨areaIndex (0,3,9),true,(38919/125000)⟩⟩, .regular ⟨.polynomial 20,[252, 9, 225],⟨areaIndex (0,4,5),true,(70413/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(70413/200000)⟩, ⟨areaIndex (0,3,9),true,(38919/125000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩,
   ⟨areaIndex (2,4,5),true,(87347/125000)⟩, ⟨areaIndex (0,1,4),true,(186963/1000000)⟩, ⟨areaIndex (0,8,9),false,(381747/500000)⟩,
   ⟨areaIndex (7,8,9),true,(56509/500000)⟩, ⟨areaIndex (0,2,8),true,(85923/250000)⟩, ⟨areaIndex (0,1,8),true,(142849/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(8161/62500)⟩, ⟨areaIndex (0,5,8),true,(33213/200000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[15, 19, 233],⟨areaIndex (1,2,8),true,(12803/40000)⟩⟩, .regular ⟨.polynomial 23,[237, 234, 22],⟨areaIndex (2,5,8),true,(311271/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[238, 16, 225],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 43,[229, 19, 37],⟨areaIndex (4,5,9),true,(363043/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 192, 30, 45, 7],⟨areaIndex (0,2,3),false,(52059/62500)⟩⟩, .regular ⟨.polynomial 26,[264, 241, 31, 14, 30],⟨areaIndex (0,2,7),true,(111179/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 3, 245, 9, 194],⟨areaIndex (2,4,9),true,(153571/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 240, 50, 243, 25],⟨areaIndex (2,4,7),true,(26117/200000)⟩⟩,
   .regular ⟨.polynomial 27,[249, 238, 247, 240, 32],⟨areaIndex (3,5,9),true,(54473/250000)⟩⟩, .regular ⟨.polynomial 28,[268, 241, 9, 50, 34],⟨areaIndex (0,3,4),true,(235651/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[269, 236, 263, 13, 225],⟨areaIndex (2,4,8),true,(73137/500000)⟩⟩, .regular ⟨.polynomial 44,[264, 7, 41, 237, 226],⟨areaIndex (4,8,9),true,(12357/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(12357/125000)⟩, ⟨areaIndex (2,4,8),true,(73137/500000)⟩, ⟨areaIndex (0,3,4),true,(235651/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(54473/250000)⟩, ⟨areaIndex (2,4,7),true,(26117/200000)⟩, ⟨areaIndex (2,4,9),true,(153571/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(111179/1000000)⟩, ⟨areaIndex (0,2,3),false,(52059/62500)⟩, ⟨areaIndex (4,5,9),true,(363043/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (2,5,8),true,(311271/1000000)⟩, ⟨areaIndex (1,2,8),true,(12803/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[15, 242, 5, 244, 39],⟨areaIndex (2,3,4),true,(30733/200000)⟩⟩, .regular ⟨.polynomial 30,[39, 239, 13, 11, 38],⟨areaIndex (0,5,8),true,(167813/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 25, 14, 29, 40, 258, 232],⟨areaIndex (1,5,7),true,(22567/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 251, 27, 41, 271, 18, 203],⟨areaIndex (0,4,7),true,(187047/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[248, 30, 7, 8, 246, 252, 43],⟨areaIndex (2,3,7),true,(12189/125000)⟩⟩, .regular ⟨.polynomial 34,[4, 240, 247, 253, 256, 40, 45],⟨areaIndex (3,5,7),true,(89603/500000)⟩⟩,
   .regular ⟨.polynomial 35,[248, 16, 11, 247, 257, 244, 42],⟨areaIndex (5,8,9),true,(34439/200000)⟩⟩, .regular ⟨.polynomial 36,[6, 242, 251, 33, 22, 39, 207],⟨areaIndex (4,7,9),true,(46189/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 276, 3],⟨areaIndex (0,2,3),true,(301691/1000000)⟩⟩, .regular ⟨.polynomial 9,[274, 7, 247],⟨areaIndex (0,4,5),true,(353813/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 273, 2],⟨areaIndex (0,4,9),true,(464803/1000000)⟩⟩, .regular ⟨.polynomial 38,[249, 11, 4],⟨areaIndex (4,5,9),true,(364051/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(364051/1000000)⟩, ⟨areaIndex (0,4,9),true,(464803/1000000)⟩, ⟨areaIndex (0,4,5),true,(353813/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(301691/1000000)⟩, ⟨areaIndex (4,7,9),true,(46189/250000)⟩, ⟨areaIndex (5,8,9),true,(34439/200000)⟩,
   ⟨areaIndex (3,5,7),true,(89603/500000)⟩, ⟨areaIndex (2,3,7),true,(12189/125000)⟩, ⟨areaIndex (0,4,7),true,(187047/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22567/125000)⟩, ⟨areaIndex (0,5,8),true,(167813/1000000)⟩, ⟨areaIndex (2,3,4),true,(30733/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[27],⟨areaIndex (2,4,9),false,(37653/125000)⟩⟩, .regular ⟨.polynomial 11,[22],⟨areaIndex (4,5,9),false,(701721/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (0,2,5),true,(353813/1000000)⟩⟩, .regular ⟨.polynomial 15,[14],⟨areaIndex (2,4,5),false,(169267/200000)⟩⟩,
   .regular ⟨.polynomial 15,[31],⟨areaIndex (2,3,4),false,(37653/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[24, 12, 285, 23, 7, 32, 261],⟨areaIndex (4,5,7),true,(334627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[25, 13, 286, 24, 283, 19, 261],⟨areaIndex (4,7,8),true,(24737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[26, 14, 287, 25, 17, 29, 260],⟨areaIndex (5,7,8),true,(7883/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[214, 265, 45, 26, 33, 271, 49],⟨areaIndex (3,7,9),true,(7849/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[248, 259, 19, 286, 44, 277, 18],⟨areaIndex (1,7,8),true,(13349/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[249, 260, 20, 287, 7, 6],⟨areaIndex (2,5,8),false,(120209/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[250, 261, 21, 288, 36, 265, 26],⟨areaIndex (3,8,9),true,(134141/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(134141/1000000)⟩, ⟨areaIndex (2,5,8),false,(120209/200000)⟩, ⟨areaIndex (1,7,8),true,(13349/125000)⟩,
   ⟨areaIndex (3,7,9),true,(7849/62500)⟩, ⟨areaIndex (5,7,8),true,(7883/62500)⟩, ⟨areaIndex (4,7,8),true,(24737/250000)⟩,
   ⟨areaIndex (4,5,7),true,(334627/1000000)⟩, ⟨areaIndex (2,3,4),false,(37653/125000)⟩, ⟨areaIndex (2,4,5),false,(169267/200000)⟩,
   ⟨areaIndex (0,2,5),true,(353813/1000000)⟩, ⟨areaIndex (4,5,9),false,(701721/1000000)⟩, ⟨areaIndex (2,4,9),false,(37653/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[251, 262, 22, 289, 13, 12],⟨areaIndex (4,8,9),true,(49673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 43, 288, 50, 303, 36, 284],⟨areaIndex (1,2,7),true,(120659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[250, 30, 282, 0, 46, 45, 291],⟨areaIndex (0,7,8),true,(65719/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[249, 21, 24, 284, 286, 278, 36],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[228, 22, 276, 23, 306, 42, 303],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 267, 39, 30, 14, 19],⟨areaIndex (0,5,8),true,(84503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 10, 275, 278, 45, 31],⟨areaIndex (2,4,7),true,(26151/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[247, 269, 272, 274, 45, 47, 306],⟨areaIndex (0,1,8),true,(142897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[248, 270, 273, 275, 23, 303, 17],⟨areaIndex (0,2,8),true,(69167/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[249, 271, 274, 276, 12, 25, 268],⟨areaIndex (7,8,9),true,(14147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 27, 9, 272, 260, 259],⟨areaIndex (0,8,9),false,(190873/250000)⟩⟩, .support 16 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 258] ⟨areaIndex (0,1,4),true,(93497/500000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(93497/500000)⟩, ⟨areaIndex (0,8,9),false,(190873/250000)⟩, ⟨areaIndex (7,8,9),true,(14147/125000)⟩,
   ⟨areaIndex (0,2,8),true,(69167/200000)⟩, ⟨areaIndex (0,1,8),true,(142897/1000000)⟩, ⟨areaIndex (2,4,7),true,(26151/200000)⟩,
   ⟨areaIndex (0,5,8),true,(84503/500000)⟩, ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩,
   ⟨areaIndex (0,7,8),true,(65719/500000)⟩, ⟨areaIndex (1,2,7),true,(120659/1000000)⟩, ⟨areaIndex (4,8,9),true,(49673/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[281, 17],⟨areaIndex (2,4,5),true,(349399/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 305, 294],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[306, 301, 17],⟨areaIndex (0,3,9),true,(9737/31250)⟩⟩, .regular ⟨.polynomial 20,[304, 9, 277],⟨areaIndex (0,4,5),true,(177503/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 18, 285],⟨areaIndex (1,2,8),true,(320451/1000000)⟩⟩, .regular ⟨.polynomial 23,[289, 286, 21],⟨areaIndex (2,5,8),true,(4877/15625)⟩⟩,
   .regular ⟨.polynomial 24,[290, 14, 277],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩, .regular ⟨.polynomial 25,[273, 243, 28, 42, 6],⟨areaIndex (0,2,3),false,(103973/125000)⟩⟩,
   .regular ⟨.polynomial 26,[315, 292, 29, 13, 28],⟨areaIndex (0,2,7),true,(111979/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 2, 296, 8, 245],⟨areaIndex (2,4,9),true,(153707/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[45, 18, 297, 15, 33],⟨areaIndex (2,3,7),true,(97647/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 292, 48, 295, 24],⟨areaIndex (2,4,7),true,(65379/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(65379/500000)⟩, ⟨areaIndex (2,3,7),true,(97647/1000000)⟩, ⟨areaIndex (2,4,9),true,(153707/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(111979/1000000)⟩, ⟨areaIndex (0,2,3),false,(103973/125000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,5,8),true,(4877/15625)⟩, ⟨areaIndex (1,2,8),true,(320451/1000000)⟩, ⟨areaIndex (0,4,5),true,(177503/500000)⟩,
   ⟨areaIndex (0,3,9),true,(9737/31250)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩, ⟨areaIndex (2,4,5),true,(349399/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[301, 290, 299, 292, 31],⟨areaIndex (3,5,9),true,(217933/1000000)⟩⟩, .regular ⟨.polynomial 5,[320, 287, 314, 12, 276],⟨areaIndex (2,4,8),true,(146277/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 292, 4, 294, 36],⟨areaIndex (2,3,4),true,(6149/40000)⟩⟩, .regular ⟨.polynomial 30,[36, 289, 11, 9, 35],⟨areaIndex (0,5,8),true,(33961/200000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 23, 12, 26, 37, 308, 282],⟨areaIndex (1,5,7),true,(181463/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 288, 295, 301, 304, 35, 40],⟨areaIndex (3,5,7),true,(89743/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 289, 298, 26, 17, 33, 254],⟨areaIndex (4,7,9),true,(184993/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 323, 8],⟨areaIndex (0,2,3),true,(151313/500000)⟩⟩,
   .regular ⟨.polynomial 9,[321, 4, 294],⟨areaIndex (0,4,5),true,(71161/200000)⟩⟩, .regular ⟨.polynomial 11,[14],⟨areaIndex (4,5,9),false,(17543/25000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(71161/200000)⟩⟩, .regular ⟨.polynomial 15,[8],⟨areaIndex (2,4,5),false,(33851/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(33851/40000)⟩, ⟨areaIndex (0,2,5),true,(71161/200000)⟩, ⟨areaIndex (4,5,9),false,(17543/25000)⟩,
   ⟨areaIndex (0,4,5),true,(71161/200000)⟩, ⟨areaIndex (0,2,3),true,(151313/500000)⟩, ⟨areaIndex (4,7,9),true,(184993/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(89743/500000)⟩, ⟨areaIndex (1,5,7),true,(181463/1000000)⟩, ⟨areaIndex (0,5,8),true,(33961/200000)⟩,
   ⟨areaIndex (2,3,4),true,(6149/40000)⟩, ⟨areaIndex (2,4,8),true,(146277/1000000)⟩, ⟨areaIndex (3,5,9),true,(217933/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 15,[23],⟨areaIndex (2,3,4),false,(150601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[17, 14, 329, 16, 326, 11, 304],⟨areaIndex (4,7,8),true,(24739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[18, 15, 330, 17, 10, 20, 303],⟨areaIndex (5,7,8),true,(31629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[257, 308, 36, 18, 24, 314, 39],⟨areaIndex (3,7,9),true,(125669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[291, 302, 12, 329, 35, 320, 11],⟨areaIndex (1,7,8),true,(13363/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[292, 303, 13, 330, 9, 14, 318],⟨areaIndex (2,3,8),true,(25539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[293, 304, 14, 331, 7, 6],⟨areaIndex (2,5,8),false,(600761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[294, 305, 15, 332, 28, 309, 18],⟨areaIndex (3,8,9),true,(134173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 34, 331, 41, 346, 27, 327],⟨areaIndex (1,2,7),true,(24141/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[293, 21, 325, 0, 37, 36, 334],⟨areaIndex (0,7,8),true,(65857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[270, 16, 318, 23, 348, 32, 345],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 309, 29, 21, 12, 14],⟨areaIndex (0,5,8),true,(17033/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17033/100000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (0,7,8),true,(65857/500000)⟩,
   ⟨areaIndex (1,2,7),true,(24141/200000)⟩, ⟨areaIndex (3,8,9),true,(134173/1000000)⟩, ⟨areaIndex (2,5,8),false,(600761/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(25539/125000)⟩, ⟨areaIndex (1,7,8),true,(13363/125000)⟩, ⟨areaIndex (3,7,9),true,(125669/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31629/250000)⟩, ⟨areaIndex (4,7,8),true,(24739/250000)⟩, ⟨areaIndex (2,3,4),false,(150601/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 9, 317, 320, 325, 6],⟨areaIndex (2,3,7),true,(9771/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 10, 318, 321, 36, 23],⟨areaIndex (2,4,7),true,(6541/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[290, 312, 315, 317, 36, 38, 349],⟨areaIndex (0,1,8),true,(142903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[291, 313, 316, 318, 19, 346, 16],⟨areaIndex (0,2,8),true,(346789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[292, 314, 317, 319, 12, 21, 311],⟨areaIndex (7,8,9),true,(28307/250000)⟩⟩, .support 16 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [39, 300] ⟨areaIndex (0,1,4),true,(93499/500000)⟩,
   .regular ⟨.polynomial 17,[323, 16],⟨areaIndex (2,4,5),true,(349403/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 347, 336],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩,
   .regular ⟨.polynomial 19,[348, 343, 16],⟨areaIndex (0,3,9),true,(311669/1000000)⟩⟩, .regular ⟨.polynomial 20,[346, 9, 319],⟨areaIndex (0,4,5),true,(35633/100000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 17, 327],⟨areaIndex (1,2,8),true,(320609/1000000)⟩⟩, .regular ⟨.polynomial 23,[331, 328, 20],⟨areaIndex (2,5,8),true,(78129/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78129/250000)⟩, ⟨areaIndex (1,2,8),true,(320609/1000000)⟩, ⟨areaIndex (0,4,5),true,(35633/100000)⟩,
   ⟨areaIndex (0,3,9),true,(311669/1000000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (2,4,5),true,(349403/500000)⟩,
   ⟨areaIndex (0,1,4),true,(93499/500000)⟩, ⟨areaIndex (7,8,9),true,(28307/250000)⟩, ⟨areaIndex (0,2,8),true,(346789/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(142903/1000000)⟩, ⟨areaIndex (2,4,7),true,(6541/50000)⟩, ⟨areaIndex (2,3,7),true,(9771/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[314, 284, 25, 33, 5],⟨areaIndex (0,2,3),false,(166261/200000)⟩⟩, .regular ⟨.polynomial 26,[356, 333, 26, 11, 25],⟨areaIndex (0,2,7),true,(56161/500000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 43, 337, 7, 286],⟨areaIndex (2,4,9),true,(153733/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 332, 37, 335, 20],⟨areaIndex (2,4,7),true,(130821/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[341, 330, 339, 332, 27],⟨areaIndex (3,5,9),true,(217949/1000000)⟩⟩, .regular ⟨.polynomial 5,[360, 327, 354, 10, 316],⟨areaIndex (2,4,8),true,(73139/500000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 332, 3, 334, 32],⟨areaIndex (2,3,4),true,(153737/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 329, 9, 7, 31],⟨areaIndex (0,5,8),true,(170687/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 21, 10, 23, 33, 348, 322],⟨areaIndex (1,5,7),true,(291/1600)⟩⟩, .regular ⟨.polynomial 36,[2, 328, 337, 65, 14, 29, 293],⟨areaIndex (4,7,9),true,(92539/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 362, 21],⟨areaIndex (0,2,3),true,(37879/125000)⟩⟩, .regular ⟨.polynomial 9,[360, 3, 333],⟨areaIndex (0,4,5),true,(356687/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(356687/1000000)⟩, ⟨areaIndex (0,2,3),true,(37879/125000)⟩, ⟨areaIndex (4,7,9),true,(92539/500000)⟩,
   ⟨areaIndex (1,5,7),true,(291/1600)⟩, ⟨areaIndex (0,5,8),true,(170687/1000000)⟩, ⟨areaIndex (2,3,4),true,(153737/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73139/500000)⟩, ⟨areaIndex (3,5,9),true,(217949/1000000)⟩, ⟨areaIndex (2,4,7),true,(130821/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(153733/1000000)⟩, ⟨areaIndex (0,2,7),true,(56161/500000)⟩, ⟨areaIndex (0,2,3),false,(166261/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(356687/1000000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,5),false,(846263/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19],⟨areaIndex (2,3,4),false,(150597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[14, 26, 367, 13, 364, 9, 342],⟨areaIndex (4,7,8),true,(1237/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[15, 27, 368, 14, 8, 16, 341],⟨areaIndex (5,7,8),true,(3959/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[295, 346, 31, 15, 20, 352, 33],⟨areaIndex (3,7,9),true,(125703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[329, 340, 10, 367, 31, 358, 9],⟨areaIndex (1,7,8),true,(106953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[330, 341, 11, 368, 8, 12, 356],⟨areaIndex (2,3,8),true,(20437/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[331, 342, 12, 369, 7, 6],⟨areaIndex (2,5,8),false,(300323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[332, 343, 13, 370, 24, 347, 16],⟨areaIndex (3,8,9),true,(26837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[71, 29, 369, 36, 384, 23, 365],⟨areaIndex (1,2,7),true,(30181/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[331, 19, 363, 0, 32, 31, 372],⟨areaIndex (0,7,8),true,(65917/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(65917/500000)⟩, ⟨areaIndex (1,2,7),true,(30181/250000)⟩, ⟨areaIndex (3,8,9),true,(26837/200000)⟩,
   ⟨areaIndex (2,5,8),false,(300323/500000)⟩, ⟨areaIndex (2,3,8),true,(20437/100000)⟩, ⟨areaIndex (1,7,8),true,(106953/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125703/1000000)⟩, ⟨areaIndex (5,7,8),true,(3959/31250)⟩, ⟨areaIndex (4,7,8),true,(1237/12500)⟩,
   ⟨areaIndex (2,3,4),false,(150597/500000)⟩, ⟨areaIndex (2,4,5),false,(846263/1000000)⟩, ⟨areaIndex (0,2,5),true,(356687/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 346, 24, 18, 11, 12],⟨areaIndex (0,5,8),true,(85459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 8, 354, 357, 362, 5],⟨areaIndex (2,3,7),true,(48869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 9, 355, 358, 31, 20],⟨areaIndex (2,4,7),true,(130847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[327, 349, 352, 354, 31, 33, 386],⟨areaIndex (0,1,8),true,(17863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[328, 350, 353, 355, 17, 383, 15],⟨areaIndex (0,2,8),true,(347207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[329, 351, 354, 356, 11, 19, 348],⟨areaIndex (7,8,9),true,(3539/31250)⟩⟩,
   .regular ⟨.polynomial 17,[359, 14],⟨areaIndex (2,4,5),true,(69881/100000)⟩⟩, .regular ⟨.polynomial 19,[383, 378, 13],⟨areaIndex (0,3,9),true,(311703/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[381, 7, 354],⟨areaIndex (0,4,5),true,(178459/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 14, 362],⟨areaIndex (1,2,8),true,(320677/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[366, 363, 17],⟨areaIndex (2,5,8),true,(19543/62500)⟩⟩, .regular ⟨.polynomial 25,[349, 319, 22, 28, 4],⟨areaIndex (0,2,3),false,(831101/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(831101/1000000)⟩, ⟨areaIndex (2,5,8),true,(19543/62500)⟩, ⟨areaIndex (1,2,8),true,(320677/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(178459/500000)⟩, ⟨areaIndex (0,3,9),true,(311703/1000000)⟩, ⟨areaIndex (2,4,5),true,(69881/100000)⟩,
   ⟨areaIndex (7,8,9),true,(3539/31250)⟩, ⟨areaIndex (0,2,8),true,(347207/1000000)⟩, ⟨areaIndex (0,1,8),true,(17863/125000)⟩,
   ⟨areaIndex (2,4,7),true,(130847/1000000)⟩, ⟨areaIndex (2,3,7),true,(48869/500000)⟩, ⟨areaIndex (0,5,8),true,(85459/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 26,[391, 368, 23, 9, 22],⟨areaIndex (0,2,7),true,(14059/125000)⟩⟩, .regular ⟨.polynomial 3,[30, 78, 372, 6, 321],⟨areaIndex (2,4,9),true,(153739/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[375, 364, 373, 366, 23],⟨areaIndex (3,5,9),true,(43591/200000)⟩⟩, .regular ⟨.polynomial 29,[8, 365, 1, 367, 65],⟨areaIndex (2,3,4),true,(7687/50000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 362, 7, 5, 26],⟨areaIndex (0,5,8),true,(42769/250000)⟩⟩, .regular ⟨.polynomial 8,[10, 54, 8, 18, 28, 381, 355],⟨areaIndex (1,5,7),true,(182057/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 361, 370, 98, 11, 24, 326],⟨areaIndex (4,7,9),true,(23139/125000)⟩⟩, .regular ⟨.polynomial 45,[6, 395, 17],⟨areaIndex (0,2,3),true,(30321/100000)⟩⟩,
   .regular ⟨.polynomial 9,[393, 3, 366],⟨areaIndex (0,4,5),true,(89269/250000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(89269/250000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,5),false,(42313/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 21, 399, 10, 396, 41, 374],⟨areaIndex (4,7,8),true,(98961/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(98961/1000000)⟩, ⟨areaIndex (2,4,5),false,(42313/50000)⟩, ⟨areaIndex (0,2,5),true,(89269/250000)⟩,
   ⟨areaIndex (0,4,5),true,(89269/250000)⟩, ⟨areaIndex (0,2,3),true,(30321/100000)⟩, ⟨areaIndex (4,7,9),true,(23139/125000)⟩,
   ⟨areaIndex (1,5,7),true,(182057/1000000)⟩, ⟨areaIndex (0,5,8),true,(42769/250000)⟩, ⟨areaIndex (2,3,4),true,(7687/50000)⟩,
   ⟨areaIndex (3,5,9),true,(43591/200000)⟩, ⟨areaIndex (2,4,9),true,(153739/1000000)⟩, ⟨areaIndex (0,2,7),true,(14059/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 22, 400, 11, 7, 13, 373],⟨areaIndex (5,7,8),true,(31691/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[327, 378, 25, 12, 17, 384, 27],⟨areaIndex (3,7,9),true,(125717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[361, 372, 9, 399, 63, 390, 8],⟨areaIndex (1,7,8),true,(4279/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[362, 373, 10, 400, 7, 11, 388],⟨areaIndex (2,3,8),true,(204393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[363, 374, 11, 401, 6, 5],⟨areaIndex (2,5,8),false,(600597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[364, 375, 12, 402, 21, 379, 14],⟨areaIndex (3,8,9),true,(13419/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[103, 24, 401, 30, 416, 20, 397],⟨areaIndex (1,2,7),true,(120733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[363, 28, 395, 0, 27, 26, 404],⟨areaIndex (0,7,8),true,(65943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 378, 21, 50, 10, 11],⟨areaIndex (0,5,8),true,(85589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 8, 386, 389, 394, 5],⟨areaIndex (2,3,7),true,(391/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 9, 387, 390, 27, 52],⟨areaIndex (2,4,7),true,(65429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[359, 381, 384, 386, 9, 16, 378],⟨areaIndex (7,8,9),true,(22651/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(22651/200000)⟩, ⟨areaIndex (2,4,7),true,(65429/500000)⟩, ⟨areaIndex (2,3,7),true,(391/4000)⟩,
   ⟨areaIndex (0,5,8),true,(85589/500000)⟩, ⟨areaIndex (0,7,8),true,(65943/500000)⟩, ⟨areaIndex (1,2,7),true,(120733/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(13419/100000)⟩, ⟨areaIndex (2,5,8),false,(600597/1000000)⟩, ⟨areaIndex (2,3,8),true,(204393/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4279/40000)⟩, ⟨areaIndex (3,7,9),true,(125717/1000000)⟩, ⟨areaIndex (5,7,8),true,(31691/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 17,[389, 12],⟨areaIndex (2,4,5),true,(698811/1000000)⟩⟩, .regular ⟨.polynomial 19,[413, 408, 11],⟨areaIndex (0,3,9),true,(311717/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[411, 5, 384],⟨areaIndex (0,4,5),true,(178589/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 12, 392],⟨areaIndex (1,2,8),true,(80177/250000)⟩⟩,
   .regular ⟨.polynomial 23,[396, 393, 15],⟨areaIndex (2,5,8),true,(78191/250000)⟩⟩, .regular ⟨.polynomial 25,[379, 349, 19, 25, 4],⟨areaIndex (0,2,3),false,(207753/250000)⟩⟩,
   .regular ⟨.polynomial 26,[421, 398, 20, 7, 19],⟨areaIndex (0,2,7),true,(112537/1000000)⟩⟩, .regular ⟨.polynomial 5,[422, 389, 416, 6, 378],⟨areaIndex (2,4,8),true,(146279/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 390, 5, 3, 21],⟨areaIndex (0,5,8),true,(10703/62500)⟩⟩, .regular ⟨.polynomial 8,[8, 82, 6, 14, 23, 409, 383],⟨areaIndex (1,5,7),true,(91069/500000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 422, 12],⟨areaIndex (0,2,3),true,(303287/1000000)⟩⟩, .regular ⟨.polynomial 9,[420, 2, 393],⟨areaIndex (0,4,5),true,(5582/15625)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(5582/15625)⟩, ⟨areaIndex (0,2,3),true,(303287/1000000)⟩, ⟨areaIndex (1,5,7),true,(91069/500000)⟩,
   ⟨areaIndex (0,5,8),true,(10703/62500)⟩, ⟨areaIndex (2,4,8),true,(146279/1000000)⟩, ⟨areaIndex (0,2,7),true,(112537/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(207753/250000)⟩, ⟨areaIndex (2,5,8),true,(78191/250000)⟩, ⟨areaIndex (1,2,8),true,(80177/250000)⟩,
   ⟨areaIndex (0,4,5),true,(178589/500000)⟩, ⟨areaIndex (0,3,9),true,(311717/1000000)⟩, ⟨areaIndex (2,4,5),true,(698811/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(5582/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[7, 15, 425, 6, 422, 5, 400],⟨areaIndex (4,7,8),true,(49481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[8, 16, 426, 7, 5, 9, 399],⟨areaIndex (5,7,8),true,(63399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[353, 404, 19, 8, 13, 410, 21],⟨areaIndex (3,7,9),true,(125723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[387, 398, 7, 425, 89, 416, 6],⟨areaIndex (1,7,8),true,(21397/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[388, 399, 8, 426, 6, 37, 414],⟨areaIndex (2,3,8),true,(204403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[389, 400, 9, 427, 5, 31],⟨areaIndex (2,5,8),false,(9384/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[128, 19, 426, 23, 441, 15, 422],⟨areaIndex (1,2,7),true,(3773/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[33, 402, 15, 12, 7, 8],⟨areaIndex (0,5,8),true,(42823/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 6, 410, 413, 418, 3],⟨areaIndex (2,3,7),true,(19551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 7, 411, 414, 21, 14],⟨areaIndex (2,4,7),true,(130863/1000000)⟩⟩, .regular ⟨.polynomial 17,[412, 9],⟨areaIndex (2,4,5),true,(174703/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(174703/250000)⟩, ⟨areaIndex (2,4,7),true,(130863/1000000)⟩, ⟨areaIndex (2,3,7),true,(19551/200000)⟩,
   ⟨areaIndex (0,5,8),true,(42823/250000)⟩, ⟨areaIndex (1,2,7),true,(3773/31250)⟩, ⟨areaIndex (2,5,8),false,(9384/15625)⟩,
   ⟨areaIndex (2,3,8),true,(204403/1000000)⟩, ⟨areaIndex (1,7,8),true,(21397/200000)⟩, ⟨areaIndex (3,7,9),true,(125723/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(63399/500000)⟩, ⟨areaIndex (4,7,8),true,(49481/500000)⟩, ⟨areaIndex (0,2,5),true,(5582/15625)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 19,[436, 431, 8],⟨areaIndex (0,3,9),true,(311723/1000000)⟩⟩, .regular ⟨.polynomial 20,[434, 4, 407],⟨areaIndex (0,4,5),true,(89323/250000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 9, 415],⟨areaIndex (1,2,8),true,(320721/1000000)⟩⟩, .regular ⟨.polynomial 23,[419, 416, 12],⟨areaIndex (2,5,8),true,(156399/500000)⟩⟩,
   .regular ⟨.polynomial 25,[402, 372, 15, 48, 4],⟨areaIndex (0,2,3),false,(830973/1000000)⟩⟩, .regular ⟨.polynomial 26,[444, 421, 16, 6, 42],⟨areaIndex (0,2,7),true,(56283/500000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 412, 4, 2, 43],⟨areaIndex (0,5,8),true,(171323/1000000)⟩⟩, .regular ⟨.polynomial 9,[440, 0, 413],⟨areaIndex (0,4,5),true,(357323/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(357323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[4, 11, 445, 3, 1, 9, 421],⟨areaIndex (4,5,7),true,(335197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[47, 416, 6, 26, 1, 2],⟨areaIndex (0,5,8),true,(171343/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(171343/1000000)⟩, ⟨areaIndex (4,5,7),true,(335197/1000000)⟩, ⟨areaIndex (0,2,5),true,(357323/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(357323/1000000)⟩, ⟨areaIndex (0,5,8),true,(171323/1000000)⟩, ⟨areaIndex (0,2,7),true,(56283/500000)⟩,
   ⟨areaIndex (0,2,3),false,(830973/1000000)⟩, ⟨areaIndex (2,5,8),true,(156399/500000)⟩, ⟨areaIndex (1,2,8),true,(320721/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(89323/250000)⟩, ⟨areaIndex (0,3,9),true,(311723/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(357323/1000000)⟩, ⟨areaIndex (0,3,9),true,(311723/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(171343/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(320721/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(174703/250000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(335197/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmpStage0
