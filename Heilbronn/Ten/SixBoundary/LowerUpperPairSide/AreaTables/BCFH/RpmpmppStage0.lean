module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30953/250000),(618663/1000000)), ((106141/1000000),(507927/1000000)), ((347/500),(427977/500000)), ((427749/1000000),(76337/100000)), ((347/500),(427977/500000)), ((531047/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((245333/1000000),(640703/1000000)), ((291377/1000000),(645847/1000000)), ((40569/200000),(540289/1000000)), ((283879/500000),(178301/200000)), ((864109/1000000),(1)), ((30957/250000),(232767/500000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(408756865963/500000000000)⟩, ⟨areaIndex (3,4,5),false,(139342834073/250000000000)⟩, ⟨areaIndex (2,5,9),false,(157270149/250000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(427977/500000)⟩, ⟨areaIndex (2,3,5),false,(41788939/50000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,5,9),false,(471635622147/500000000000)⟩, ⟨areaIndex (1,4,9),false,(205266398937/250000000000)⟩,
   ⟨areaIndex (1,4,5),false,(427977/500000)⟩, ⟨areaIndex (1,2,5),false,(749813/1000000)⟩, ⟨areaIndex (0,5,9),false,(219047/250000)⟩,
   ⟨areaIndex (0,4,9),false,(1711283/1953125)⟩, ⟨areaIndex (0,4,5),false,(93747077919/125000000000)⟩, ⟨areaIndex (0,3,8),false,(141208179847/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(219047/250000)⟩, ⟨areaIndex (0,3,4),false,(332627861/500000000)⟩, ⟨areaIndex (0,2,5),false,(93747077919/125000000000)⟩,
   ⟨areaIndex (0,2,4),false,(427977/500000)⟩, ⟨areaIndex (0,1,4),false,(723238427901/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(92729851/250000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(110657165927/250000000000)⟩, ⟨areaIndex (2,3,4),true,(72023/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(97081799291/500000000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(22639962901/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(186073/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(167372139/500000000)⟩, ⟨areaIndex (0,1,9),true,(26747190441/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(156072177117/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (408756865963/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (139342834073/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (157270149/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (427977/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (41788939/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (471635622147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (205266398937/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (427977/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (749813/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (219047/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1711283/1953125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (93747077919/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (141208179847/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (219047/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (332627861/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (93747077919/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (427977/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (723238427901/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (92729851/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (110657165927/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (72023/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (97081799291/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (22639962901/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (186073/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (167372139/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (26747190441/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (156072177117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 2 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 2 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 4 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 2 4 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 7 2 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 2 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,5,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (3,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 3 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 38],⟨areaIndex (5,7,8),false,(32013/125000)⟩⟩, .regular ⟨.polynomial 1,[10, 41, 26],⟨areaIndex (1,5,8),false,(241977/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 34, 27],⟨areaIndex (2,4,8),false,(241977/500000)⟩⟩, .regular ⟨.polynomial 3,[57, 53, 56, 54, 19],⟨areaIndex (0,2,7),true,(71907/500000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 46, 60, 50, 23],⟨areaIndex (1,2,5),true,(113167/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 40, 49, 42, 8],⟨areaIndex (1,2,3),true,(10033/100000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 37, 41, 40, 11],⟨areaIndex (2,4,9),true,(125309/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 35, 50, 42, 13],⟨areaIndex (1,3,9),true,(993/10000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 36, 43, 37, 14],⟨areaIndex (3,5,9),true,(109659/500000)⟩⟩, .regular ⟨.polynomial 9,[55, 34, 49, 43, 18],⟨areaIndex (2,4,8),true,(246427/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 35, 50, 39, 19],⟨areaIndex (3,4,8),true,(115539/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 35, 50, 36, 20],⟨areaIndex (4,8,9),true,(141997/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(141997/1000000)⟩, ⟨areaIndex (3,4,8),true,(115539/1000000)⟩, ⟨areaIndex (2,4,8),true,(246427/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(109659/500000)⟩, ⟨areaIndex (1,3,9),true,(993/10000)⟩, ⟨areaIndex (2,4,9),true,(125309/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(10033/100000)⟩, ⟨areaIndex (1,2,5),true,(113167/1000000)⟩, ⟨areaIndex (0,2,7),true,(71907/500000)⟩,
   ⟨areaIndex (2,4,8),false,(241977/500000)⟩, ⟨areaIndex (1,5,8),false,(241977/500000)⟩, ⟨areaIndex (5,7,8),false,(32013/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 37, 54, 44, 16],⟨areaIndex (1,5,8),true,(119253/500000)⟩⟩, .regular ⟨.polynomial 13,[65, 38, 62, 45, 10],⟨areaIndex (0,5,8),true,(107229/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 71, 52, 68, 59, 65, 28],⟨areaIndex (1,2,7),true,(507/5000)⟩⟩, .regular ⟨.polynomial 15,[43, 11, 8, 66, 50, 65, 21],⟨areaIndex (0,7,9),true,(13757/125000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 62, 47, 59, 51, 58, 21],⟨areaIndex (1,4,9),true,(50407/250000)⟩⟩, .regular ⟨.polynomial 17,[51, 55, 42, 2, 49, 58, 14],⟨areaIndex (1,5,7),true,(3226/15625)⟩⟩,
   .regular ⟨.polynomial 18,[42, 3, 49, 59, 11, 0, 22],⟨areaIndex (1,7,9),true,(104479/1000000)⟩⟩, .regular ⟨.polynomial 19,[56, 40, 47, 52, 54, 45, 22],⟨areaIndex (3,5,7),true,(156837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 52, 13, 47, 55, 45, 26],⟨areaIndex (5,8,9),true,(75571/500000)⟩⟩, .regular ⟨.polynomial 21,[70, 7, 46],⟨areaIndex (0,4,5),true,(293229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 60, 52],⟨areaIndex (1,2,8),true,(1437/5000)⟩⟩, .regular ⟨.polynomial 23,[32, 10, 48],⟨areaIndex (1,4,8),false,(16389/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(16389/31250)⟩, ⟨areaIndex (1,2,8),true,(1437/5000)⟩, ⟨areaIndex (0,4,5),true,(293229/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(75571/500000)⟩, ⟨areaIndex (3,5,7),true,(156837/1000000)⟩, ⟨areaIndex (1,7,9),true,(104479/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(3226/15625)⟩, ⟨areaIndex (1,4,9),true,(50407/250000)⟩, ⟨areaIndex (0,7,9),true,(13757/125000)⟩,
   ⟨areaIndex (1,2,7),true,(507/5000)⟩, ⟨areaIndex (0,5,8),true,(107229/1000000)⟩, ⟨areaIndex (1,5,8),true,(119253/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 5, 45],⟨areaIndex (1,5,9),true,(403943/1000000)⟩⟩, .regular ⟨.polynomial 25,[29, 15, 50],⟨areaIndex (2,5,8),false,(516527/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 53, 51],⟨areaIndex (3,4,5),true,(301539/1000000)⟩⟩, .regular ⟨.polynomial 27,[52, 15, 6],⟨areaIndex (4,5,9),true,(386139/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [5, 2] ⟨areaIndex (1,2,5),true,(142287/1000000)⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(293229/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,5),false,(698461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[46, 11, 79, 82, 86, 23, 6],⟨areaIndex (1,7,9),true,(133011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[45, 57, 18, 81, 44, 43],⟨areaIndex (0,8,9),false,(47971/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 53, 17, 80, 91, 10, 77],⟨areaIndex (1,2,7),true,(60437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[43, 60, 16, 75, 78, 27, 65],⟨areaIndex (2,7,9),true,(60501/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[44, 60, 22, 75, 93, 53, 52],⟨areaIndex (0,2,8),false,(359153/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(359153/500000)⟩, ⟨areaIndex (2,7,9),true,(60501/500000)⟩, ⟨areaIndex (1,2,7),true,(60437/500000)⟩,
   ⟨areaIndex (0,8,9),false,(47971/62500)⟩, ⟨areaIndex (1,7,9),true,(133011/1000000)⟩, ⟨areaIndex (2,3,5),false,(698461/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(293229/1000000)⟩, ⟨areaIndex (1,2,5),true,(142287/1000000)⟩, ⟨areaIndex (4,5,9),true,(386139/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(301539/1000000)⟩, ⟨areaIndex (2,5,8),false,(516527/1000000)⟩, ⟨areaIndex (1,5,9),true,(403943/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[45, 61, 23, 76, 30, 73, 72],⟨areaIndex (2,3,8),true,(56021/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[46, 62, 24, 77, 8, 41],⟨areaIndex (2,5,8),false,(93699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[47, 63, 25, 78, 81, 11],⟨areaIndex (3,4,8),true,(24577/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[48, 64, 26, 79, 31, 67, 30],⟨areaIndex (3,8,9),true,(67429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[49, 65, 27, 80, 23, 12],⟨areaIndex (4,8,9),true,(147769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[17, 64, 79, 82, 97, 19, 27],⟨areaIndex (0,5,7),true,(131029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[46, 67, 74, 32, 12, 20],⟨areaIndex (0,5,8),true,(63719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[47, 68, 75, 33, 89, 52],⟨areaIndex (1,4,8),false,(231869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[48, 69, 76, 34, 47, 46],⟨areaIndex (2,8,9),false,(227711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[49, 70, 77, 35, 51, 46],⟨areaIndex (3,4,8),false,(10887/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 68, 76, 79, 83, 19, 7],⟨areaIndex (3,4,7),true,(162549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 69, 77, 80, 82, 38, 7],⟨areaIndex (3,7,9),true,(7899/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(7899/62500)⟩, ⟨areaIndex (3,4,7),true,(162549/1000000)⟩, ⟨areaIndex (3,4,8),false,(10887/31250)⟩,
   ⟨areaIndex (2,8,9),false,(227711/500000)⟩, ⟨areaIndex (1,4,8),false,(231869/500000)⟩, ⟨areaIndex (0,5,8),true,(63719/500000)⟩,
   ⟨areaIndex (0,5,7),true,(131029/1000000)⟩, ⟨areaIndex (4,8,9),true,(147769/1000000)⟩, ⟨areaIndex (3,8,9),true,(67429/500000)⟩,
   ⟨areaIndex (3,4,8),true,(24577/200000)⟩, ⟨areaIndex (2,5,8),false,(93699/200000)⟩, ⟨areaIndex (2,3,8),true,(56021/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 70, 78, 81, 41, 20, 7],⟨areaIndex (4,7,9),true,(22693/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[50, 74, 76, 10, 1, 0, 70],⟨areaIndex (7,8,9),true,(1771/15625)⟩⟩,
   .regular ⟨.polynomial 31,[101, 100, 3],⟨areaIndex (0,3,4),true,(348549/1000000)⟩⟩, .regular ⟨.polynomial 32,[100, 8, 76],⟨areaIndex (0,4,5),true,(156719/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 90, 82],⟨areaIndex (1,2,8),true,(153437/500000)⟩⟩, .regular ⟨.polynomial 34,[91, 21, 3],⟨areaIndex (1,8,9),true,(67871/200000)⟩⟩,
   .regular ⟨.polynomial 35,[87, 19, 75],⟨areaIndex (2,5,9),true,(153501/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 82, 80],⟨areaIndex (3,4,5),true,(61777/200000)⟩⟩,
   .regular ⟨.polynomial 37,[114, 88, 26, 3, 20],⟨areaIndex (1,2,5),true,(32279/200000)⟩⟩, .regular ⟨.polynomial 38,[4, 92, 101, 20, 12],⟨areaIndex (1,2,3),true,(13553/125000)⟩⟩,
   .regular ⟨.polynomial 6,[95, 3, 93, 92, 27],⟨areaIndex (2,4,9),true,(3893/25000)⟩⟩, .regular ⟨.polynomial 39,[113, 87, 8, 94, 65],⟨areaIndex (0,3,9),true,(207667/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(207667/1000000)⟩, ⟨areaIndex (2,4,9),true,(3893/25000)⟩, ⟨areaIndex (1,2,3),true,(13553/125000)⟩,
   ⟨areaIndex (1,2,5),true,(32279/200000)⟩, ⟨areaIndex (3,4,5),true,(61777/200000)⟩, ⟨areaIndex (2,5,9),true,(153501/500000)⟩,
   ⟨areaIndex (1,8,9),true,(67871/200000)⟩, ⟨areaIndex (1,2,8),true,(153437/500000)⟩, ⟨areaIndex (0,4,5),true,(156719/500000)⟩,
   ⟨areaIndex (0,3,4),true,(348549/1000000)⟩, ⟨areaIndex (7,8,9),true,(1771/15625)⟩, ⟨areaIndex (4,7,9),true,(22693/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[2, 88, 103, 95, 66],⟨areaIndex (1,3,9),true,(318/3125)⟩⟩, .regular ⟨.polynomial 8,[97, 89, 96, 5, 67],⟨areaIndex (3,5,9),true,(228401/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[105, 87, 102, 6, 71],⟨areaIndex (3,4,8),true,(783/6250)⟩⟩, .regular ⟨.polynomial 40,[33, 88, 11, 95, 67],⟨areaIndex (0,5,8),true,(5361/40000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 89, 106, 96, 68],⟨areaIndex (1,5,8),true,(121873/500000)⟩⟩, .regular ⟨.polynomial 41,[105, 44, 11, 90, 63],⟨areaIndex (4,8,9),true,(76173/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 112, 11, 109, 101, 108, 35],⟨areaIndex (1,4,9),true,(63191/250000)⟩⟩, .regular ⟨.polynomial 17,[101, 105, 92, 33, 99, 108, 64],⟨areaIndex (1,5,7),true,(105103/500000)⟩⟩,
   .regular ⟨.polynomial 42,[119, 13, 20, 38, 8, 101, 37],⟨areaIndex (0,7,9),true,(60793/500000)⟩⟩, .regular ⟨.polynomial 20,[97, 101, 10, 96, 104, 94, 75],⟨areaIndex (5,8,9),true,(32077/200000)⟩⟩,
   .regular ⟨.polynomial 21,[119, 6, 95],⟨areaIndex (0,4,5),true,(12801/40000)⟩⟩, .regular ⟨.polynomial 24,[3, 39, 92],⟨areaIndex (1,5,9),true,(436217/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(436217/1000000)⟩, ⟨areaIndex (0,4,5),true,(12801/40000)⟩, ⟨areaIndex (5,8,9),true,(32077/200000)⟩,
   ⟨areaIndex (0,7,9),true,(60793/500000)⟩, ⟨areaIndex (1,5,7),true,(105103/500000)⟩, ⟨areaIndex (1,4,9),true,(63191/250000)⟩,
   ⟨areaIndex (4,8,9),true,(76173/500000)⟩, ⟨areaIndex (1,5,8),true,(121873/500000)⟩, ⟨areaIndex (0,5,8),true,(5361/40000)⟩,
   ⟨areaIndex (3,4,8),true,(783/6250)⟩, ⟨areaIndex (3,5,9),true,(228401/1000000)⟩, ⟨areaIndex (1,3,9),true,(318/3125)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[9, 99, 97],⟨areaIndex (3,4,5),true,(3891/12500)⟩⟩, .regular ⟨.polynomial 27,[98, 7, 3],⟨areaIndex (4,5,9),true,(405731/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [21, 36] ⟨areaIndex (1,2,5),true,(166337/1000000)⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (0,2,5),true,(12801/40000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,5),false,(8609/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[92, 57, 35, 128, 132, 16, 5],⟨areaIndex (1,7,9),true,(27639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[45, 28, 9, 125, 136, 25, 122],⟨areaIndex (1,2,7),true,(126879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[88, 105, 11, 120, 123, 20, 24],⟨areaIndex (2,7,9),true,(65827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[89, 105, 15, 120, 22, 117, 116],⟨areaIndex (2,3,8),true,(113751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[90, 106, 16, 121, 6, 85],⟨areaIndex (2,5,8),false,(232941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[91, 107, 17, 122, 125, 9],⟨areaIndex (3,4,8),true,(6303/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[92, 108, 18, 123, 22, 111, 21],⟨areaIndex (3,8,9),true,(69043/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(69043/500000)⟩, ⟨areaIndex (3,4,8),true,(6303/50000)⟩, ⟨areaIndex (2,5,8),false,(232941/500000)⟩,
   ⟨areaIndex (2,3,8),true,(113751/500000)⟩, ⟨areaIndex (2,7,9),true,(65827/500000)⟩, ⟨areaIndex (1,2,7),true,(126879/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(27639/200000)⟩, ⟨areaIndex (2,3,5),false,(8609/12500)⟩, ⟨areaIndex (0,2,5),true,(12801/40000)⟩,
   ⟨areaIndex (1,2,5),true,(166337/1000000)⟩, ⟨areaIndex (4,5,9),true,(405731/1000000)⟩, ⟨areaIndex (3,4,5),true,(3891/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[93, 109, 19, 124, 17, 10],⟨areaIndex (4,8,9),true,(159711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[41, 108, 123, 126, 141, 14, 21],⟨areaIndex (0,5,7),true,(29351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[90, 111, 118, 76, 10, 15],⟨areaIndex (0,5,8),true,(139083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 109, 117, 120, 124, 14, 4],⟨areaIndex (3,4,7),true,(5207/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 110, 118, 121, 123, 26, 4],⟨areaIndex (3,7,9),true,(129029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 111, 119, 122, 30, 15, 4],⟨areaIndex (4,7,9),true,(25803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[91, 115, 117, 7, 1, 0, 111],⟨areaIndex (7,8,9),true,(7371/62500)⟩⟩, .regular ⟨.polynomial 31,[142, 141, 3],⟨areaIndex (0,3,4),true,(22039/62500)⟩⟩,
   .regular ⟨.polynomial 32,[141, 5, 117],⟨areaIndex (0,4,5),true,(325083/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 131, 123],⟨areaIndex (1,2,8),true,(312879/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[127, 14, 115],⟨areaIndex (2,5,9),true,(158827/500000)⟩⟩, .regular ⟨.polynomial 36,[12, 122, 120],⟨areaIndex (3,4,5),true,(15603/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(15603/50000)⟩, ⟨areaIndex (2,5,9),true,(158827/500000)⟩, ⟨areaIndex (1,2,8),true,(312879/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(325083/1000000)⟩, ⟨areaIndex (0,3,4),true,(22039/62500)⟩, ⟨areaIndex (7,8,9),true,(7371/62500)⟩,
   ⟨areaIndex (4,7,9),true,(25803/125000)⟩, ⟨areaIndex (3,7,9),true,(129029/1000000)⟩, ⟨areaIndex (3,4,7),true,(5207/31250)⟩,
   ⟨areaIndex (0,5,8),true,(139083/1000000)⟩, ⟨areaIndex (0,5,7),true,(29351/200000)⟩, ⟨areaIndex (4,8,9),true,(159711/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 43,[121, 11, 26],⟨areaIndex (4,5,9),true,(51637/125000)⟩⟩, .regular ⟨.polynomial 37,[155, 129, 21, 3, 61],⟨areaIndex (1,2,5),true,(87759/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 133, 142, 17, 53],⟨areaIndex (1,2,3),true,(110349/1000000)⟩⟩, .regular ⟨.polynomial 6,[136, 4, 134, 133, 22],⟨areaIndex (2,4,9),true,(3203/20000)⟩⟩,
   .regular ⟨.polynomial 39,[154, 128, 8, 135, 106],⟨areaIndex (0,3,9),true,(104453/500000)⟩⟩, .regular ⟨.polynomial 8,[137, 129, 136, 5, 107],⟨areaIndex (3,5,9),true,(114683/500000)⟩⟩,
   .regular ⟨.polynomial 10,[145, 127, 142, 6, 111],⟨areaIndex (3,4,8),true,(25263/200000)⟩⟩, .regular ⟨.polynomial 11,[143, 6, 36, 128, 112],⟨areaIndex (4,8,9),true,(2533/15625)⟩⟩,
   .regular ⟨.polynomial 40,[28, 129, 11, 136, 108],⟨areaIndex (0,5,8),true,(35183/250000)⟩⟩, .regular ⟨.polynomial 12,[7, 130, 147, 137, 109],⟨areaIndex (1,5,8),true,(1533/6250)⟩⟩,
   .regular ⟨.polynomial 44,[150, 134, 39, 141, 109],⟨areaIndex (1,3,9),true,(21017/200000)⟩⟩, .regular ⟨.polynomial 16,[5, 153, 12, 150, 142, 149, 30],⟨areaIndex (1,4,9),true,(130051/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(130051/500000)⟩, ⟨areaIndex (1,3,9),true,(21017/200000)⟩, ⟨areaIndex (1,5,8),true,(1533/6250)⟩,
   ⟨areaIndex (0,5,8),true,(35183/250000)⟩, ⟨areaIndex (4,8,9),true,(2533/15625)⟩, ⟨areaIndex (3,4,8),true,(25263/200000)⟩,
   ⟨areaIndex (3,5,9),true,(114683/500000)⟩, ⟨areaIndex (0,3,9),true,(104453/500000)⟩, ⟨areaIndex (2,4,9),true,(3203/20000)⟩,
   ⟨areaIndex (1,2,3),true,(110349/1000000)⟩, ⟨areaIndex (1,2,5),true,(87759/500000)⟩, ⟨areaIndex (4,5,9),true,(51637/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[142, 146, 133, 29, 140, 149, 105],⟨areaIndex (1,5,7),true,(1321/6250)⟩⟩, .regular ⟨.polynomial 42,[160, 14, 20, 33, 8, 142, 32],⟨areaIndex (0,7,9),true,(65529/500000)⟩⟩,
   .regular ⟨.polynomial 20,[138, 142, 10, 137, 145, 135, 116],⟨areaIndex (5,8,9),true,(161731/1000000)⟩⟩, .regular ⟨.polynomial 21,[160, 6, 136],⟨areaIndex (0,4,5),true,(81683/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 34, 133],⟨areaIndex (1,5,9),true,(88511/200000)⟩⟩, .regular ⟨.polynomial 26,[10, 140, 138],⟨areaIndex (3,4,5),true,(62463/200000)⟩⟩,
   .regular ⟨.polynomial 27,[139, 10, 3],⟨areaIndex (4,5,9),true,(416843/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (0,2,5),true,(81683/250000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (2,3,5),false,(137537/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[132, 97, 31, 168, 172, 10, 4],⟨areaIndex (1,7,9),true,(28249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[85, 27, 8, 165, 176, 24, 162],⟨areaIndex (1,2,7),true,(8159/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[128, 145, 10, 160, 163, 19, 24],⟨areaIndex (2,7,9),true,(13399/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(13399/100000)⟩, ⟨areaIndex (1,2,7),true,(8159/62500)⟩, ⟨areaIndex (1,7,9),true,(28249/200000)⟩,
   ⟨areaIndex (2,3,5),false,(137537/200000)⟩, ⟨areaIndex (0,2,5),true,(81683/250000)⟩, ⟨areaIndex (4,5,9),true,(416843/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(62463/200000)⟩, ⟨areaIndex (1,5,9),true,(88511/200000)⟩, ⟨areaIndex (0,4,5),true,(81683/250000)⟩,
   ⟨areaIndex (5,8,9),true,(161731/1000000)⟩, ⟨areaIndex (0,7,9),true,(65529/500000)⟩, ⟨areaIndex (1,5,7),true,(1321/6250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[129, 145, 14, 160, 21, 157, 156],⟨areaIndex (2,3,8),true,(28539/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[130, 146, 15, 161, 23, 125],⟨areaIndex (2,5,8),false,(116221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[131, 147, 16, 162, 165, 8],⟨areaIndex (3,4,8),true,(63199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[132, 148, 17, 163, 16, 151, 21],⟨areaIndex (3,8,9),true,(138761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[133, 149, 18, 164, 16, 9],⟨areaIndex (4,8,9),true,(164131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[81, 148, 163, 166, 181, 13, 20],⟨areaIndex (0,5,7),true,(29889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[130, 151, 158, 116, 10, 14],⟨areaIndex (0,5,8),true,(70999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 149, 157, 160, 164, 13, 4],⟨areaIndex (3,4,7),true,(167121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 150, 158, 161, 163, 26, 4],⟨areaIndex (3,7,9),true,(64717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 151, 159, 162, 29, 14, 4],⟨areaIndex (4,7,9),true,(212297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[131, 155, 157, 7, 1, 0, 151],⟨areaIndex (7,8,9),true,(14873/125000)⟩⟩, .regular ⟨.polynomial 31,[182, 181, 3],⟨areaIndex (0,3,4),true,(353121/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(353121/1000000)⟩, ⟨areaIndex (7,8,9),true,(14873/125000)⟩, ⟨areaIndex (4,7,9),true,(212297/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64717/500000)⟩, ⟨areaIndex (3,4,7),true,(167121/1000000)⟩, ⟨areaIndex (0,5,8),true,(70999/500000)⟩,
   ⟨areaIndex (0,5,7),true,(29889/200000)⟩, ⟨areaIndex (4,8,9),true,(164131/1000000)⟩, ⟨areaIndex (3,8,9),true,(138761/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(63199/500000)⟩, ⟨areaIndex (2,5,8),false,(116221/250000)⟩, ⟨areaIndex (2,3,8),true,(28539/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[181, 5, 157],⟨areaIndex (0,4,5),true,(163999/500000)⟩⟩, .regular ⟨.polynomial 33,[14, 171, 163],⟨areaIndex (1,2,8),true,(4946/15625)⟩⟩,
   .regular ⟨.polynomial 35,[167, 14, 155],⟨areaIndex (2,5,9),true,(31999/100000)⟩⟩, .regular ⟨.polynomial 36,[12, 162, 160],⟨areaIndex (3,4,5),true,(156199/500000)⟩⟩,
   .regular ⟨.polynomial 43,[161, 11, 25],⟨areaIndex (4,5,9),true,(209431/500000)⟩⟩, .regular ⟨.polynomial 37,[195, 169, 21, 3, 101],⟨areaIndex (1,2,5),true,(180107/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 173, 182, 17, 93],⟨areaIndex (1,2,3),true,(55631/500000)⟩⟩, .regular ⟨.polynomial 6,[176, 4, 174, 173, 22],⟨areaIndex (2,4,9),true,(2011/12500)⟩⟩,
   .regular ⟨.polynomial 39,[194, 168, 8, 175, 146],⟨areaIndex (0,3,9),true,(209057/1000000)⟩⟩, .regular ⟨.polynomial 8,[177, 169, 176, 5, 147],⟨areaIndex (3,5,9),true,(57367/250000)⟩⟩,
   .regular ⟨.polynomial 10,[185, 167, 182, 6, 151],⟨areaIndex (3,4,8),true,(5057/40000)⟩⟩, .regular ⟨.polynomial 11,[183, 6, 35, 168, 152],⟨areaIndex (4,8,9),true,(164789/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(164789/1000000)⟩, ⟨areaIndex (3,4,8),true,(5057/40000)⟩, ⟨areaIndex (3,5,9),true,(57367/250000)⟩,
   ⟨areaIndex (0,3,9),true,(209057/1000000)⟩, ⟨areaIndex (2,4,9),true,(2011/12500)⟩, ⟨areaIndex (1,2,3),true,(55631/500000)⟩,
   ⟨areaIndex (1,2,5),true,(180107/1000000)⟩, ⟨areaIndex (4,5,9),true,(209431/500000)⟩, ⟨areaIndex (3,4,5),true,(156199/500000)⟩,
   ⟨areaIndex (2,5,9),true,(31999/100000)⟩, ⟨areaIndex (1,2,8),true,(4946/15625)⟩, ⟨areaIndex (0,4,5),true,(163999/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[28, 169, 11, 176, 148],⟨areaIndex (0,5,8),true,(142411/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 170, 187, 177, 149],⟨areaIndex (1,5,8),true,(245779/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[190, 174, 38, 181, 149],⟨areaIndex (1,3,9),true,(21463/200000)⟩⟩, .regular ⟨.polynomial 16,[5, 193, 12, 190, 182, 189, 30],⟨areaIndex (1,4,9),true,(26129/100000)⟩⟩,
   .regular ⟨.polynomial 17,[182, 186, 173, 29, 180, 189, 145],⟨areaIndex (1,5,7),true,(6627/31250)⟩⟩, .regular ⟨.polynomial 42,[200, 14, 20, 33, 8, 182, 32],⟨areaIndex (0,7,9),true,(66521/500000)⟩⟩,
   .regular ⟨.polynomial 20,[178, 182, 10, 177, 185, 175, 156],⟨areaIndex (5,8,9),true,(161953/1000000)⟩⟩, .regular ⟨.polynomial 21,[200, 6, 176],⟨areaIndex (0,4,5),true,(328411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 34, 173],⟨areaIndex (1,5,9),true,(446309/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 180, 178],⟨areaIndex (3,4,5),true,(12497/40000)⟩⟩,
   .regular ⟨.polynomial 27,[179, 10, 3],⟨areaIndex (4,5,9),true,(209871/500000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (0,2,5),true,(328411/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(328411/1000000)⟩, ⟨areaIndex (4,5,9),true,(209871/500000)⟩, ⟨areaIndex (3,4,5),true,(12497/40000)⟩,
   ⟨areaIndex (1,5,9),true,(446309/1000000)⟩, ⟨areaIndex (0,4,5),true,(328411/1000000)⟩, ⟨areaIndex (5,8,9),true,(161953/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(66521/500000)⟩, ⟨areaIndex (1,5,7),true,(6627/31250)⟩, ⟨areaIndex (1,4,9),true,(26129/100000)⟩,
   ⟨areaIndex (1,3,9),true,(21463/200000)⟩, ⟨areaIndex (1,5,8),true,(245779/1000000)⟩, ⟨areaIndex (0,5,8),true,(142411/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[2],⟨areaIndex (2,3,5),false,(27503/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[172, 137, 31, 208, 212, 10, 4],⟨areaIndex (1,7,9),true,(7153/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[125, 27, 8, 205, 216, 24, 202],⟨areaIndex (1,2,7),true,(32937/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[168, 185, 10, 200, 203, 19, 24],⟨areaIndex (2,7,9),true,(1681/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[169, 185, 14, 200, 21, 197, 196],⟨areaIndex (2,3,8),true,(45737/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[170, 186, 15, 201, 23, 165],⟨areaIndex (2,5,8),false,(232193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[171, 187, 16, 202, 205, 8],⟨areaIndex (3,4,8),true,(63217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[172, 188, 17, 203, 16, 191, 21],⟨areaIndex (3,8,9),true,(139037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[173, 189, 18, 204, 16, 9],⟨areaIndex (4,8,9),true,(33041/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[121, 188, 203, 206, 221, 13, 20],⟨areaIndex (0,5,7),true,(150119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[170, 191, 198, 156, 10, 14],⟨areaIndex (0,5,8),true,(17841/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 189, 197, 200, 204, 13, 4],⟨areaIndex (3,4,7),true,(20901/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20901/125000)⟩, ⟨areaIndex (0,5,8),true,(17841/125000)⟩, ⟨areaIndex (0,5,7),true,(150119/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(33041/200000)⟩, ⟨areaIndex (3,8,9),true,(139037/1000000)⟩, ⟨areaIndex (3,4,8),true,(63217/500000)⟩,
   ⟨areaIndex (2,5,8),false,(232193/500000)⟩, ⟨areaIndex (2,3,8),true,(45737/200000)⟩, ⟨areaIndex (2,7,9),true,(1681/12500)⟩,
   ⟨areaIndex (1,2,7),true,(32937/250000)⟩, ⟨areaIndex (1,7,9),true,(7153/50000)⟩, ⟨areaIndex (2,3,5),false,(27503/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 190, 198, 201, 203, 26, 4],⟨areaIndex (3,7,9),true,(129549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 191, 199, 202, 29, 14, 4],⟨areaIndex (4,7,9),true,(106793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[171, 195, 197, 7, 1, 0, 191],⟨areaIndex (7,8,9),true,(59609/500000)⟩⟩, .regular ⟨.polynomial 31,[222, 221, 3],⟨areaIndex (0,3,4),true,(44151/125000)⟩⟩,
   .regular ⟨.polynomial 32,[221, 5, 197],⟨areaIndex (0,4,5),true,(41091/125000)⟩⟩, .regular ⟨.polynomial 33,[14, 211, 203],⟨areaIndex (1,2,8),true,(79437/250000)⟩⟩,
   .regular ⟨.polynomial 35,[207, 14, 195],⟨areaIndex (2,5,9),true,(2003/6250)⟩⟩, .regular ⟨.polynomial 36,[12, 202, 200],⟨areaIndex (3,4,5),true,(156217/500000)⟩⟩,
   .regular ⟨.polynomial 43,[201, 11, 25],⟨areaIndex (4,5,9),true,(210079/500000)⟩⟩, .regular ⟨.polynomial 37,[235, 209, 21, 3, 141],⟨areaIndex (1,2,5),true,(181397/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 213, 222, 17, 133],⟨areaIndex (1,2,3),true,(22317/200000)⟩⟩, .regular ⟨.polynomial 6,[216, 4, 214, 213, 22],⟨areaIndex (2,4,9),true,(161009/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(161009/1000000)⟩, ⟨areaIndex (1,2,3),true,(22317/200000)⟩, ⟨areaIndex (1,2,5),true,(181397/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(210079/500000)⟩, ⟨areaIndex (3,4,5),true,(156217/500000)⟩, ⟨areaIndex (2,5,9),true,(2003/6250)⟩,
   ⟨areaIndex (1,2,8),true,(79437/250000)⟩, ⟨areaIndex (0,4,5),true,(41091/125000)⟩, ⟨areaIndex (0,3,4),true,(44151/125000)⟩,
   ⟨areaIndex (7,8,9),true,(59609/500000)⟩, ⟨areaIndex (4,7,9),true,(106793/500000)⟩, ⟨areaIndex (3,7,9),true,(129549/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[234, 208, 8, 215, 186],⟨areaIndex (0,3,9),true,(209083/1000000)⟩⟩, .regular ⟨.polynomial 8,[217, 209, 216, 5, 187],⟨areaIndex (3,5,9),true,(229479/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[225, 207, 222, 6, 191],⟨areaIndex (3,4,8),true,(31609/250000)⟩⟩, .regular ⟨.polynomial 11,[223, 6, 35, 208, 192],⟨areaIndex (4,8,9),true,(8267/50000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 209, 11, 216, 188],⟨areaIndex (0,5,8),true,(142831/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 210, 227, 217, 189],⟨areaIndex (1,5,8),true,(245919/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[230, 214, 38, 221, 189],⟨areaIndex (1,3,9),true,(26919/250000)⟩⟩, .regular ⟨.polynomial 16,[5, 233, 12, 230, 222, 229, 30],⟨areaIndex (1,4,9),true,(32687/125000)⟩⟩,
   .regular ⟨.polynomial 17,[222, 226, 213, 29, 220, 229, 185],⟨areaIndex (1,5,7),true,(26537/125000)⟩⟩, .regular ⟨.polynomial 42,[240, 14, 20, 33, 8, 222, 32],⟨areaIndex (0,7,9),true,(2086/15625)⟩⟩,
   .regular ⟨.polynomial 20,[218, 222, 10, 217, 225, 215, 196],⟨areaIndex (5,8,9),true,(20249/125000)⟩⟩, .regular ⟨.polynomial 21,[240, 6, 216],⟨areaIndex (0,4,5),true,(328831/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(328831/1000000)⟩, ⟨areaIndex (5,8,9),true,(20249/125000)⟩, ⟨areaIndex (0,7,9),true,(2086/15625)⟩,
   ⟨areaIndex (1,5,7),true,(26537/125000)⟩, ⟨areaIndex (1,4,9),true,(32687/125000)⟩, ⟨areaIndex (1,3,9),true,(26919/250000)⟩,
   ⟨areaIndex (1,5,8),true,(245919/1000000)⟩, ⟨areaIndex (0,5,8),true,(142831/1000000)⟩, ⟨areaIndex (4,8,9),true,(8267/50000)⟩,
   ⟨areaIndex (3,4,8),true,(31609/250000)⟩, ⟨areaIndex (3,5,9),true,(229479/1000000)⟩, ⟨areaIndex (0,3,9),true,(209083/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[3, 34, 213],⟨areaIndex (1,5,9),true,(112089/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 220, 218],⟨areaIndex (3,4,5),true,(78109/250000)⟩⟩,
   .regular ⟨.polynomial 27,[219, 10, 3],⟨areaIndex (4,5,9),true,(105083/250000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (0,2,5),true,(328831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (2,3,5),false,(171891/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[212, 177, 31, 248, 252, 10, 4],⟨areaIndex (1,7,9),true,(143339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[165, 27, 8, 245, 256, 24, 242],⟨areaIndex (1,2,7),true,(33023/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[208, 225, 10, 240, 243, 19, 24],⟨areaIndex (2,7,9),true,(134583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[209, 225, 14, 240, 21, 237, 236],⟨areaIndex (2,3,8),true,(45763/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[210, 226, 15, 241, 23, 205],⟨areaIndex (2,5,8),false,(232123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[211, 227, 16, 242, 245, 8],⟨areaIndex (3,4,8),true,(126437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[212, 228, 17, 243, 16, 231, 21],⟨areaIndex (3,8,9),true,(3477/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(3477/25000)⟩, ⟨areaIndex (3,4,8),true,(126437/1000000)⟩, ⟨areaIndex (2,5,8),false,(232123/500000)⟩,
   ⟨areaIndex (2,3,8),true,(45763/200000)⟩, ⟨areaIndex (2,7,9),true,(134583/1000000)⟩, ⟨areaIndex (1,2,7),true,(33023/250000)⟩,
   ⟨areaIndex (1,7,9),true,(143339/1000000)⟩, ⟨areaIndex (2,3,5),false,(171891/250000)⟩, ⟨areaIndex (0,2,5),true,(328831/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(105083/250000)⟩, ⟨areaIndex (3,4,5),true,(78109/250000)⟩, ⟨areaIndex (1,5,9),true,(112089/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[213, 229, 18, 244, 16, 9],⟨areaIndex (4,8,9),true,(165419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[161, 228, 243, 246, 261, 13, 20],⟨areaIndex (0,5,7),true,(150287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[210, 231, 238, 196, 10, 14],⟨areaIndex (0,5,8),true,(14291/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 229, 237, 240, 244, 13, 4],⟨areaIndex (3,4,7),true,(20903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 230, 238, 241, 243, 26, 4],⟨areaIndex (3,7,9),true,(129571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 231, 239, 242, 29, 14, 4],⟨areaIndex (4,7,9),true,(213841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[211, 235, 237, 7, 1, 0, 231],⟨areaIndex (7,8,9),true,(3727/31250)⟩⟩, .regular ⟨.polynomial 31,[262, 261, 3],⟨areaIndex (0,3,4),true,(44153/125000)⟩⟩,
   .regular ⟨.polynomial 32,[261, 5, 237],⟨areaIndex (0,4,5),true,(32891/100000)⟩⟩, .regular ⟨.polynomial 33,[14, 251, 243],⟨areaIndex (1,2,8),true,(79523/250000)⟩⟩,
   .regular ⟨.polynomial 35,[247, 14, 235],⟨areaIndex (2,5,9),true,(320583/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 242, 240],⟨areaIndex (3,4,5),true,(312437/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(312437/1000000)⟩, ⟨areaIndex (2,5,9),true,(320583/1000000)⟩, ⟨areaIndex (1,2,8),true,(79523/250000)⟩,
   ⟨areaIndex (0,4,5),true,(32891/100000)⟩, ⟨areaIndex (0,3,4),true,(44153/125000)⟩, ⟨areaIndex (7,8,9),true,(3727/31250)⟩,
   ⟨areaIndex (4,7,9),true,(213841/1000000)⟩, ⟨areaIndex (3,7,9),true,(129571/1000000)⟩, ⟨areaIndex (3,4,7),true,(20903/125000)⟩,
   ⟨areaIndex (0,5,8),true,(14291/100000)⟩, ⟨areaIndex (0,5,7),true,(150287/1000000)⟩, ⟨areaIndex (4,8,9),true,(165419/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[241, 11, 25],⟨areaIndex (4,5,9),true,(420411/1000000)⟩⟩, .regular ⟨.polynomial 37,[275, 249, 21, 3, 181],⟨areaIndex (1,2,5),true,(9087/50000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 253, 262, 17, 173],⟨areaIndex (1,2,3),true,(111681/1000000)⟩⟩, .regular ⟨.polynomial 6,[256, 4, 254, 253, 22],⟨areaIndex (2,4,9),true,(161033/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[274, 248, 8, 255, 226],⟨areaIndex (0,3,9),true,(3267/15625)⟩⟩, .regular ⟨.polynomial 8,[257, 249, 256, 5, 227],⟨areaIndex (3,5,9),true,(5737/25000)⟩⟩,
   .regular ⟨.polynomial 11,[262, 5, 34, 247, 231],⟨areaIndex (4,8,9),true,(33089/200000)⟩⟩, .regular ⟨.polynomial 40,[27, 248, 10, 255, 227],⟨areaIndex (0,5,8),true,(17867/125000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 249, 266, 256, 228],⟨areaIndex (1,5,8),true,(61489/250000)⟩⟩, .regular ⟨.polynomial 44,[269, 253, 37, 260, 228],⟨areaIndex (1,3,9),true,(53869/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 272, 11, 269, 261, 268, 29],⟨areaIndex (1,4,9),true,(130767/500000)⟩⟩, .regular ⟨.polynomial 17,[261, 265, 252, 28, 259, 268, 224],⟨areaIndex (1,5,7),true,(106181/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(106181/500000)⟩, ⟨areaIndex (1,4,9),true,(130767/500000)⟩, ⟨areaIndex (1,3,9),true,(53869/500000)⟩,
   ⟨areaIndex (1,5,8),true,(61489/250000)⟩, ⟨areaIndex (0,5,8),true,(17867/125000)⟩, ⟨areaIndex (4,8,9),true,(33089/200000)⟩,
   ⟨areaIndex (3,5,9),true,(5737/25000)⟩, ⟨areaIndex (0,3,9),true,(3267/15625)⟩, ⟨areaIndex (2,4,9),true,(161033/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(111681/1000000)⟩, ⟨areaIndex (1,2,5),true,(9087/50000)⟩, ⟨areaIndex (4,5,9),true,(420411/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[279, 13, 19, 32, 7, 261, 31],⟨areaIndex (0,7,9),true,(133611/1000000)⟩⟩, .regular ⟨.polynomial 20,[257, 261, 9, 256, 264, 254, 235],⟨areaIndex (5,8,9),true,(81/500)⟩⟩,
   .regular ⟨.polynomial 21,[279, 6, 255],⟨areaIndex (0,4,5),true,(41117/125000)⟩⟩, .regular ⟨.polynomial 24,[3, 33, 252],⟨areaIndex (1,5,9),true,(448701/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[257, 9, 2],⟨areaIndex (4,5,9),true,(84089/200000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (0,2,5),true,(41117/125000)⟩⟩,
   .regular ⟨.polynomial 30,[18],⟨areaIndex (2,3,5),false,(687563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[250, 215, 29, 286, 290, 9, 3],⟨areaIndex (1,7,9),true,(143387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[203, 25, 7, 283, 294, 22, 280],⟨areaIndex (1,2,7),true,(132183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[246, 263, 9, 278, 281, 17, 22],⟨areaIndex (2,7,9),true,(67303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[247, 263, 13, 278, 19, 275, 274],⟨areaIndex (2,3,8),true,(114427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[248, 264, 14, 279, 21, 243],⟨areaIndex (2,5,8),false,(29013/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(29013/62500)⟩, ⟨areaIndex (2,3,8),true,(114427/500000)⟩, ⟨areaIndex (2,7,9),true,(67303/500000)⟩,
   ⟨areaIndex (1,2,7),true,(132183/1000000)⟩, ⟨areaIndex (1,7,9),true,(143387/1000000)⟩, ⟨areaIndex (2,3,5),false,(687563/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(41117/125000)⟩, ⟨areaIndex (4,5,9),true,(84089/200000)⟩, ⟨areaIndex (1,5,9),true,(448701/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(41117/125000)⟩, ⟨areaIndex (5,8,9),true,(81/500)⟩, ⟨areaIndex (0,7,9),true,(133611/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[249, 265, 15, 280, 14, 268, 18],⟨areaIndex (3,8,9),true,(139087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[250, 266, 16, 281, 14, 8],⟨areaIndex (4,8,9),true,(8273/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[198, 265, 280, 283, 298, 11, 18],⟨areaIndex (0,5,7),true,(150329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[247, 268, 275, 233, 9, 12],⟨areaIndex (0,5,8),true,(35739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 266, 274, 277, 281, 28, 41],⟨areaIndex (3,4,7),true,(41807/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 267, 275, 278, 280, 23, 4],⟨areaIndex (3,7,9),true,(5183/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 268, 276, 279, 26, 13, 4],⟨areaIndex (4,7,9),true,(21389/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[248, 272, 274, 44, 1, 0, 268],⟨areaIndex (7,8,9),true,(119273/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[299, 298, 3],⟨areaIndex (0,3,4),true,(88307/250000)⟩⟩, .regular ⟨.polynomial 32,[298, 5, 274],⟨areaIndex (0,4,5),true,(82239/250000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 288, 280],⟨areaIndex (1,2,8),true,(318183/1000000)⟩⟩, .regular ⟨.polynomial 35,[284, 13, 272],⟨areaIndex (2,5,9),true,(160303/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(160303/500000)⟩, ⟨areaIndex (1,2,8),true,(318183/1000000)⟩, ⟨areaIndex (0,4,5),true,(82239/250000)⟩,
   ⟨areaIndex (0,3,4),true,(88307/250000)⟩, ⟨areaIndex (7,8,9),true,(119273/1000000)⟩, ⟨areaIndex (4,7,9),true,(21389/100000)⟩,
   ⟨areaIndex (3,7,9),true,(5183/40000)⟩, ⟨areaIndex (3,4,7),true,(41807/250000)⟩, ⟨areaIndex (0,5,8),true,(35739/250000)⟩,
   ⟨areaIndex (0,5,7),true,(150329/1000000)⟩, ⟨areaIndex (4,8,9),true,(8273/50000)⟩, ⟨areaIndex (3,8,9),true,(139087/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[277, 10, 22],⟨areaIndex (4,5,9),true,(21023/50000)⟩⟩, .regular ⟨.polynomial 37,[311, 285, 19, 2, 217],⟨areaIndex (1,2,5),true,(45457/250000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 289, 298, 15, 209],⟨areaIndex (1,2,3),true,(27927/250000)⟩⟩, .regular ⟨.polynomial 6,[292, 3, 290, 289, 20],⟨areaIndex (2,4,9),true,(80519/500000)⟩⟩,
   .regular ⟨.polynomial 39,[310, 284, 7, 291, 262],⟨areaIndex (0,3,9),true,(209089/1000000)⟩⟩, .regular ⟨.polynomial 11,[297, 4, 30, 282, 266],⟨areaIndex (4,8,9),true,(33093/200000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 283, 8, 290, 262],⟨areaIndex (0,5,8),true,(142963/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 284, 301, 291, 263],⟨areaIndex (1,5,8),true,(122983/500000)⟩⟩,
   .regular ⟨.polynomial 44,[304, 288, 33, 295, 263],⟨areaIndex (1,3,9),true,(431/4000)⟩⟩, .regular ⟨.polynomial 16,[39, 307, 9, 304, 296, 303, 26],⟨areaIndex (1,4,9),true,(130771/500000)⟩⟩,
   .regular ⟨.polynomial 17,[296, 300, 287, 25, 294, 303, 259],⟨areaIndex (1,5,7),true,(212379/1000000)⟩⟩, .regular ⟨.polynomial 42,[314, 11, 17, 29, 6, 296, 28],⟨areaIndex (0,7,9),true,(33409/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(33409/250000)⟩, ⟨areaIndex (1,5,7),true,(212379/1000000)⟩, ⟨areaIndex (1,4,9),true,(130771/500000)⟩,
   ⟨areaIndex (1,3,9),true,(431/4000)⟩, ⟨areaIndex (1,5,8),true,(122983/500000)⟩, ⟨areaIndex (0,5,8),true,(142963/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(33093/200000)⟩, ⟨areaIndex (0,3,9),true,(209089/1000000)⟩, ⟨areaIndex (2,4,9),true,(80519/500000)⟩,
   ⟨areaIndex (1,2,3),true,(27927/250000)⟩, ⟨areaIndex (1,2,5),true,(45457/250000)⟩, ⟨areaIndex (4,5,9),true,(21023/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[292, 296, 8, 291, 299, 289, 270],⟨areaIndex (5,8,9),true,(162001/1000000)⟩⟩, .regular ⟨.polynomial 21,[314, 6, 290],⟨areaIndex (0,4,5),true,(328963/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 30, 287],⟨areaIndex (1,5,9),true,(224383/500000)⟩⟩, .regular ⟨.polynomial 27,[292, 9, 2],⟨areaIndex (4,5,9),true,(210233/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (0,2,5),true,(328963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[284, 249, 26, 320, 324, 8, 2],⟨areaIndex (1,7,9),true,(35849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[237, 22, 6, 317, 328, 19, 314],⟨areaIndex (1,2,7),true,(66103/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[280, 297, 8, 312, 315, 15, 19],⟨areaIndex (2,7,9),true,(134611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[281, 297, 12, 312, 17, 309, 308],⟨areaIndex (2,3,8),true,(3576/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[282, 298, 13, 313, 19, 277],⟨areaIndex (2,5,8),false,(464199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[283, 299, 14, 314, 13, 302, 52],⟨areaIndex (3,8,9),true,(8693/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[284, 300, 15, 315, 13, 7],⟨areaIndex (4,8,9),true,(41367/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(41367/250000)⟩, ⟨areaIndex (3,8,9),true,(8693/62500)⟩, ⟨areaIndex (2,5,8),false,(464199/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3576/15625)⟩, ⟨areaIndex (2,7,9),true,(134611/1000000)⟩, ⟨areaIndex (1,2,7),true,(66103/500000)⟩,
   ⟨areaIndex (1,7,9),true,(35849/250000)⟩, ⟨areaIndex (0,2,5),true,(328963/1000000)⟩, ⟨areaIndex (4,5,9),true,(210233/500000)⟩,
   ⟨areaIndex (1,5,9),true,(224383/500000)⟩, ⟨areaIndex (0,4,5),true,(328963/1000000)⟩, ⟨areaIndex (5,8,9),true,(162001/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[232, 299, 314, 317, 332, 10, 17],⟨areaIndex (0,5,7),true,(7517/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[281, 302, 309, 267, 8, 11],⟨areaIndex (0,5,8),true,(17871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 300, 308, 311, 313, 56, 3],⟨areaIndex (3,7,9),true,(16197/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[5, 301, 309, 312, 23, 11, 3],⟨areaIndex (4,7,9),true,(2139/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[281, 305, 307, 77, 1, 0, 301],⟨areaIndex (7,8,9),true,(4771/40000)⟩⟩, .regular ⟨.polynomial 32,[330, 3, 306],⟨areaIndex (0,4,5),true,(41121/125000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 320, 312],⟨areaIndex (1,2,8),true,(159103/500000)⟩⟩, .regular ⟨.polynomial 35,[316, 11, 304],⟨areaIndex (2,5,9),true,(320611/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[309, 8, 19],⟨areaIndex (4,5,9),true,(420469/1000000)⟩⟩, .regular ⟨.polynomial 37,[343, 317, 16, 2, 249],⟨areaIndex (1,2,5),true,(181851/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 321, 330, 13, 241],⟨areaIndex (1,2,3),true,(22343/200000)⟩⟩, .regular ⟨.polynomial 6,[324, 3, 322, 321, 52],⟨areaIndex (2,4,9),true,(161039/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(161039/1000000)⟩, ⟨areaIndex (1,2,3),true,(22343/200000)⟩, ⟨areaIndex (1,2,5),true,(181851/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(420469/1000000)⟩, ⟨areaIndex (2,5,9),true,(320611/1000000)⟩, ⟨areaIndex (1,2,8),true,(159103/500000)⟩,
   ⟨areaIndex (0,4,5),true,(41121/125000)⟩, ⟨areaIndex (7,8,9),true,(4771/40000)⟩, ⟨areaIndex (4,7,9),true,(2139/10000)⟩,
   ⟨areaIndex (3,7,9),true,(16197/125000)⟩, ⟨areaIndex (0,5,8),true,(17871/125000)⟩, ⟨areaIndex (0,5,7),true,(7517/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[328, 3, 26, 313, 297],⟨areaIndex (4,8,9),true,(165469/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 314, 7, 321, 293],⟨areaIndex (0,5,8),true,(142969/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 315, 332, 322, 294],⟨areaIndex (1,5,8),true,(15373/62500)⟩⟩, .regular ⟨.polynomial 44,[335, 319, 29, 326, 294],⟨areaIndex (1,3,9),true,(13469/125000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 338, 8, 335, 327, 334, 57],⟨areaIndex (1,4,9),true,(32693/125000)⟩⟩, .regular ⟨.polynomial 17,[327, 331, 318, 22, 325, 334, 290],⟨areaIndex (1,5,7),true,(6637/31250)⟩⟩,
   .regular ⟨.polynomial 42,[345, 10, 15, 25, 37, 327, 59],⟨areaIndex (0,7,9),true,(66821/500000)⟩⟩, .regular ⟨.polynomial 20,[323, 327, 7, 322, 330, 320, 301],⟨areaIndex (5,8,9),true,(81001/500000)⟩⟩,
   .regular ⟨.polynomial 21,[345, 6, 321],⟨areaIndex (0,4,5),true,(328969/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 27, 318],⟨areaIndex (1,5,9),true,(22439/50000)⟩⟩,
   .regular ⟨.polynomial 27,[323, 9, 2],⟨areaIndex (4,5,9),true,(420471/1000000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (0,2,5),true,(328969/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(328969/1000000)⟩, ⟨areaIndex (4,5,9),true,(420471/1000000)⟩, ⟨areaIndex (1,5,9),true,(22439/50000)⟩,
   ⟨areaIndex (0,4,5),true,(328969/1000000)⟩, ⟨areaIndex (5,8,9),true,(81001/500000)⟩, ⟨areaIndex (0,7,9),true,(66821/500000)⟩,
   ⟨areaIndex (1,5,7),true,(6637/31250)⟩, ⟨areaIndex (1,4,9),true,(32693/125000)⟩, ⟨areaIndex (1,3,9),true,(13469/125000)⟩,
   ⟨areaIndex (1,5,8),true,(15373/62500)⟩, ⟨areaIndex (0,5,8),true,(142969/1000000)⟩, ⟨areaIndex (4,8,9),true,(165469/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[315, 280, 23, 351, 355, 8, 2],⟨areaIndex (1,7,9),true,(143397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[268, 20, 6, 348, 359, 18, 345],⟨areaIndex (1,2,7),true,(33053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[311, 328, 8, 343, 346, 14, 18],⟨areaIndex (2,7,9),true,(33653/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[312, 328, 12, 343, 16, 340, 339],⟨areaIndex (2,3,8),true,(228867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[313, 329, 13, 344, 18, 308],⟨areaIndex (2,5,8),false,(116049/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[314, 330, 14, 345, 12, 6],⟨areaIndex (4,8,9),true,(16547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[315, 331, 15, 346, 8, 306],⟨areaIndex (5,8,9),false,(20673/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[263, 330, 345, 348, 363, 10, 17],⟨areaIndex (0,5,7),true,(150343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[3, 330, 338, 341, 20, 9, 2],⟨areaIndex (4,7,9),true,(213903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[310, 334, 336, 106, 30, 0, 330],⟨areaIndex (7,8,9),true,(29819/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 348, 340],⟨areaIndex (1,2,8),true,(79553/250000)⟩⟩, .regular ⟨.polynomial 35,[344, 8, 332],⟨areaIndex (2,5,9),true,(80153/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(80153/250000)⟩, ⟨areaIndex (1,2,8),true,(79553/250000)⟩, ⟨areaIndex (7,8,9),true,(29819/250000)⟩,
   ⟨areaIndex (4,7,9),true,(213903/1000000)⟩, ⟨areaIndex (0,5,7),true,(150343/1000000)⟩, ⟨areaIndex (5,8,9),false,(20673/50000)⟩,
   ⟨areaIndex (4,8,9),true,(16547/100000)⟩, ⟨areaIndex (2,5,8),false,(116049/250000)⟩, ⟨areaIndex (2,3,8),true,(228867/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(33653/250000)⟩, ⟨areaIndex (1,2,7),true,(33053/250000)⟩, ⟨areaIndex (1,7,9),true,(143397/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[337, 6, 16],⟨areaIndex (4,5,9),true,(52559/125000)⟩⟩, .regular ⟨.polynomial 37,[371, 345, 13, 2, 277],⟨areaIndex (1,2,5),true,(5683/31250)⟩⟩,
   .regular ⟨.polynomial 38,[3, 349, 358, 10, 269],⟨areaIndex (1,2,3),true,(27929/250000)⟩⟩, .regular ⟨.polynomial 12,[1, 340, 357, 347, 319],⟨areaIndex (1,5,8),true,(245969/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[360, 344, 23, 351, 319],⟨areaIndex (1,3,9),true,(107753/1000000)⟩⟩, .regular ⟨.polynomial 17,[351, 355, 342, 15, 349, 358, 314],⟨areaIndex (1,5,7),true,(42477/200000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 17, 339],⟨areaIndex (1,5,9),true,(224391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[334, 299, 11, 370, 374, 2, 0],⟨areaIndex (1,7,9),true,(71699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[329, 345, 4, 360, 5, 357, 356],⟨areaIndex (2,3,8),true,(57217/250000)⟩⟩, .regular ⟨.polynomial 45,[3, 1, 342],⟨areaIndex (1,5,9),true,(448783/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(448783/1000000)⟩, ⟨areaIndex (2,3,8),true,(57217/250000)⟩, ⟨areaIndex (1,7,9),true,(71699/500000)⟩,
   ⟨areaIndex (1,5,9),true,(224391/500000)⟩, ⟨areaIndex (1,5,7),true,(42477/200000)⟩, ⟨areaIndex (1,3,9),true,(107753/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(245969/1000000)⟩, ⟨areaIndex (1,2,3),true,(27929/250000)⟩, ⟨areaIndex (1,2,5),true,(5683/31250)⟩,
   ⟨areaIndex (4,5,9),true,(52559/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(186073/1000000)⟩, ⟨areaIndex (1,2,5),false,(749813/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(427977/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,8),false,(231869/500000)⟩, ⟨areaIndex (1,4,9),true,(32693/125000)⟩,
   ⟨areaIndex (1,4,9),false,(205266398937/250000000000)⟩, ⟨areaIndex (1,5,9),true,(448783/1000000)⟩, ⟨areaIndex (1,5,9),false,(471635622147/500000000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(72023/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),true,(110657165927/250000000000)⟩, ⟨areaIndex (2,3,5),false,(687563/1000000)⟩, ⟨areaIndex (2,3,8),true,(57217/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(246427/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(241977/500000)⟩, ⟨areaIndex (2,4,9),true,(161039/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),false,(116049/250000)⟩, ⟨areaIndex (2,5,9),true,(80153/250000)⟩,
   ⟨areaIndex (2,5,9),false,(157270149/250000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(33653/250000)⟩,
   ⟨areaIndex (3,4,5),true,(312437/1000000)⟩, ⟨areaIndex (3,4,8),true,(126437/1000000)⟩, ⟨areaIndex (3,4,8),false,(10887/31250)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(5737/25000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(52559/125000)⟩, ⟨areaIndex (4,5,9),false,(408756865963/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(32013/125000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(81001/500000)⟩, ⟨areaIndex (5,8,9),false,(20673/50000)⟩,
   ⟨areaIndex (7,8,9),true,(29819/250000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmppStage0
