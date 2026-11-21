module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmpmStage0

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
   Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(408756865963/500000000000)⟩, ⟨areaIndex (3,5,9),false,(67169788733/100000000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(427977/500000)⟩, ⟨areaIndex (1,4,9),false,(205266398937/250000000000)⟩, ⟨areaIndex (1,4,5),false,(427977/500000)⟩,
   ⟨areaIndex (1,2,4),false,(749813/1000000)⟩, ⟨areaIndex (0,4,9),false,(1711283/1953125)⟩, ⟨areaIndex (0,4,5),false,(93747077919/125000000000)⟩,
   ⟨areaIndex (0,3,8),false,(141208179847/200000000000)⟩, ⟨areaIndex (0,2,5),false,(93747077919/125000000000)⟩, ⟨areaIndex (0,2,4),false,(427977/500000)⟩,
   ⟨areaIndex (0,2,3),false,(371262767739/500000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(110321760197/1000000000000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(110657165927/250000000000)⟩, ⟨areaIndex (2,3,4),true,(72023/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(25204496711/100000000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(22639962901/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(186073/1000000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(26749541877/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(26747190441/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (67169788733/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (749813/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (371262767739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (110321760197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (25204496711/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (26749541877/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,4,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 2 4 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 7 2 4 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 4 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 7 1 4 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 7 0 2 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 1 2 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 2 3 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 1 2 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 2 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 2 4 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (5,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def relation40 : Relation := .fan (0,1,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 4 2 5 7 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 3 1 4 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 8 1 5 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 5 7 1 2 3 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 2 1 4 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 32],⟨areaIndex (5,7,8),false,(32013/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 17],⟨areaIndex (7,8,9),false,(3401/15625)⟩⟩,
   .regular ⟨.polynomial 2,[7, 36, 20],⟨areaIndex (1,5,8),false,(241977/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 30, 21],⟨areaIndex (2,4,8),false,(241977/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 23, 18],⟨areaIndex (4,7,9),false,(222757/500000)⟩⟩, .regular ⟨.polynomial 5,[5, 23, 18],⟨areaIndex (4,8,9),false,(222757/500000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 35, 53, 37, 18],⟨areaIndex (2,4,9),true,(107679/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 25, 41, 35, 12],⟨areaIndex (2,4,8),true,(246427/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 25, 44, 1, 11],⟨areaIndex (1,4,9),true,(238171/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 27, 43, 33, 14],⟨areaIndex (3,4,8),true,(115539/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 27, 1, 28, 15],⟨areaIndex (4,8,9),true,(31511/125000)⟩⟩, .regular ⟨.polynomial 11,[47, 25, 44, 30, 11],⟨areaIndex (1,5,7),true,(82483/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(82483/500000)⟩, ⟨areaIndex (4,8,9),true,(31511/125000)⟩, ⟨areaIndex (3,4,8),true,(115539/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(238171/1000000)⟩, ⟨areaIndex (2,4,8),true,(246427/1000000)⟩, ⟨areaIndex (2,4,9),true,(107679/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(222757/500000)⟩, ⟨areaIndex (4,7,9),false,(222757/500000)⟩, ⟨areaIndex (2,4,8),false,(241977/500000)⟩,
   ⟨areaIndex (1,5,8),false,(241977/500000)⟩, ⟨areaIndex (7,8,9),false,(3401/15625)⟩, ⟨areaIndex (5,7,8),false,(32013/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 25, 45, 30, 12],⟨areaIndex (1,5,8),true,(265519/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 13, 46, 31, 49],⟨areaIndex (5,8,9),false,(53631/100000)⟩⟩,
   .regular ⟨.polynomial 13,[42, 28, 40, 33, 14],⟨areaIndex (2,5,7),true,(116599/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 40, 47, 0, 14],⟨areaIndex (1,2,7),true,(20449/200000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 29, 57, 34, 10],⟨areaIndex (0,5,8),true,(116481/1000000)⟩⟩, .regular ⟨.polynomial 16,[55, 40, 8, 46, 19],⟨areaIndex (1,3,9),true,(2013/20000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 35, 51, 11, 22],⟨areaIndex (2,5,9),true,(55831/500000)⟩⟩, .regular ⟨.polynomial 18,[48, 36, 0, 42, 20],⟨areaIndex (2,4,9),true,(27887/250000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 52, 38, 4, 47, 55, 16],⟨areaIndex (1,5,7),true,(103313/500000)⟩⟩, .regular ⟨.polynomial 20,[38, 5, 2, 56, 1, 0, 24],⟨areaIndex (1,7,9),true,(121959/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[40, 0, 35, 57, 39, 54, 16],⟨areaIndex (1,5,7),true,(22857/100000)⟩⟩, .regular ⟨.polynomial 22,[59, 48, 41, 7, 57, 8, 20],⟨areaIndex (2,4,7),true,(220231/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(220231/1000000)⟩, ⟨areaIndex (1,5,7),true,(22857/100000)⟩, ⟨areaIndex (1,7,9),true,(121959/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103313/500000)⟩, ⟨areaIndex (2,4,9),true,(27887/250000)⟩, ⟨areaIndex (2,5,9),true,(55831/500000)⟩,
   ⟨areaIndex (1,3,9),true,(2013/20000)⟩, ⟨areaIndex (0,5,8),true,(116481/1000000)⟩, ⟨areaIndex (1,2,7),true,(20449/200000)⟩,
   ⟨areaIndex (2,5,7),true,(116599/1000000)⟩, ⟨areaIndex (5,8,9),false,(53631/100000)⟩, ⟨areaIndex (1,5,8),true,(265519/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72, 38, 4, 67, 71, 43, 31],⟨areaIndex (2,5,7),true,(59787/500000)⟩⟩, .regular ⟨.polynomial 24,[50, 58, 57, 6, 64, 39, 11],⟨areaIndex (1,2,7),true,(111449/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 58, 8, 51, 64, 46, 24],⟨areaIndex (1,2,3),true,(4899/40000)⟩⟩, .regular ⟨.polynomial 26,[7, 59, 18, 52, 65, 43, 25],⟨areaIndex (1,2,4),true,(189157/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 43, 52, 53, 58, 44, 31],⟨areaIndex (3,7,8),true,(11757/125000)⟩⟩, .regular ⟨.polynomial 28,[46, 54, 10, 45, 9, 44, 32],⟨areaIndex (7,8,9),true,(19931/200000)⟩⟩,
   .regular ⟨.polynomial 29,[74, 13, 48],⟨areaIndex (0,4,5),true,(302481/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 63, 56],⟨areaIndex (1,2,8),true,(297449/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[64, 10, 2],⟨areaIndex (1,8,9),true,(157307/500000)⟩⟩, .regular ⟨.polynomial 32,[36, 25, 51],⟨areaIndex (2,5,8),false,(516527/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[37, 36, 51],⟨areaIndex (2,5,9),false,(233977/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 60, 50],⟨areaIndex (2,5,8),true,(152787/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(152787/500000)⟩, ⟨areaIndex (2,5,9),false,(233977/500000)⟩, ⟨areaIndex (2,5,8),false,(516527/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(157307/500000)⟩, ⟨areaIndex (1,2,8),true,(297449/1000000)⟩, ⟨areaIndex (0,4,5),true,(302481/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(19931/200000)⟩, ⟨areaIndex (3,7,8),true,(11757/125000)⟩, ⟨areaIndex (1,2,4),true,(189157/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4899/40000)⟩, ⟨areaIndex (1,2,7),true,(111449/1000000)⟩, ⟨areaIndex (2,5,7),true,(59787/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[26, 57, 54],⟨areaIndex (3,4,5),true,(301539/1000000)⟩⟩, .regular ⟨.polynomial 36,[52, 51, 7],⟨areaIndex (5,8,9),true,(57131/200000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [6, 4] ⟨areaIndex (1,2,5),true,(73631/500000)⟩, .regular ⟨.polynomial 38,[8],⟨areaIndex (0,2,5),true,(302481/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3],⟨areaIndex (2,3,5),false,(698461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[50, 12, 83, 87, 90, 23, 8],⟨areaIndex (1,7,9),true,(129677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[50, 60, 25, 86, 89, 22, 23],⟨areaIndex (2,8,9),true,(108283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[48, 62, 20, 78, 81, 23, 24],⟨areaIndex (2,7,9),true,(4999/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[49, 62, 31, 78, 96, 55, 54],⟨areaIndex (0,2,8),false,(359153/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[50, 63, 32, 79, 18, 76, 75],⟨areaIndex (2,3,8),true,(233521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[51, 64, 33, 80, 18, 74],⟨areaIndex (2,4,8),true,(123381/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[52, 65, 34, 81, 8, 50],⟨areaIndex (2,5,8),false,(233977/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(233977/500000)⟩, ⟨areaIndex (2,4,8),true,(123381/500000)⟩, ⟨areaIndex (2,3,8),true,(233521/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(359153/500000)⟩, ⟨areaIndex (2,7,9),true,(4999/50000)⟩, ⟨areaIndex (2,8,9),true,(108283/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(129677/1000000)⟩, ⟨areaIndex (2,3,5),false,(698461/1000000)⟩, ⟨areaIndex (0,2,5),true,(302481/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(73631/500000)⟩, ⟨areaIndex (5,8,9),true,(57131/200000)⟩, ⟨areaIndex (3,4,5),true,(301539/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[53, 66, 35, 82, 85, 11],⟨areaIndex (3,4,8),true,(24577/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[54, 67, 36, 83, 82, 49],⟨areaIndex (5,8,9),false,(108709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[55, 68, 37, 84, 8, 45, 64],⟨areaIndex (7,8,9),false,(20749/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[54, 70, 26, 27, 103, 102, 101],⟨areaIndex (0,1,7),true,(118983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[55, 70, 16, 5, 12, 21],⟨areaIndex (0,5,8),true,(140849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[5, 68, 78, 28, 5],⟨areaIndex (2,5,7),false,(140977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 69, 79, 29, 34, 71, 43],⟨areaIndex (4,7,9),true,(131607/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[55, 69, 0, 74, 103, 15, 102],⟨areaIndex (0,2,7),true,(118357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[56, 18, 45, 74, 92, 89],⟨areaIndex (1,5,8),true,(271169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[57, 19, 46, 75, 60, 37],⟨areaIndex (2,4,8),false,(89361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[58, 20, 47, 76, 60, 23],⟨areaIndex (2,8,9),false,(35813/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[59, 21, 48, 77, 59],⟨areaIndex (4,8,9),false,(438859/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(438859/1000000)⟩, ⟨areaIndex (2,8,9),false,(35813/100000)⟩, ⟨areaIndex (2,4,8),false,(89361/200000)⟩,
   ⟨areaIndex (1,5,8),true,(271169/1000000)⟩, ⟨areaIndex (0,2,7),true,(118357/500000)⟩, ⟨areaIndex (4,7,9),true,(131607/500000)⟩,
   ⟨areaIndex (2,5,7),false,(140977/500000)⟩, ⟨areaIndex (0,5,8),true,(140849/1000000)⟩, ⟨areaIndex (0,1,7),true,(118983/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(20749/100000)⟩, ⟨areaIndex (5,8,9),false,(108709/250000)⟩, ⟨areaIndex (3,4,8),true,(24577/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[10, 30, 74, 75, 21, 28, 98],⟨areaIndex (1,2,7),true,(149161/1000000)⟩⟩, .regular ⟨.polynomial 1,[77, 31],⟨areaIndex (4,5,9),true,(139901/200000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 107, 97],⟨areaIndex (0,1,4),true,(304983/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 105, 88],⟨areaIndex (0,2,8),true,(211357/500000)⟩⟩,
   .regular ⟨.polynomial 42,[108, 11, 82],⟨areaIndex (0,4,5),true,(326849/1000000)⟩⟩, .regular ⟨.polynomial 43,[4, 97, 90],⟨areaIndex (1,2,8),true,(335161/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 87, 84],⟨areaIndex (3,4,5),true,(61777/200000)⟩⟩, .regular ⟨.polynomial 45,[27, 47, 114, 95, 78],⟨areaIndex (2,5,9),true,(31543/250000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 97, 106, 22, 9],⟨areaIndex (1,2,3),true,(36919/250000)⟩⟩, .regular ⟨.polynomial 47,[100, 1, 98, 97, 28],⟨areaIndex (2,4,9),true,(59213/500000)⟩⟩,
   .regular ⟨.polynomial 9,[107, 88, 104, 3, 75],⟨areaIndex (3,4,8),true,(783/6250)⟩⟩, .regular ⟨.polynomial 48,[31, 90, 6, 46, 74],⟨areaIndex (0,5,7),true,(72127/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(72127/500000)⟩, ⟨areaIndex (3,4,8),true,(783/6250)⟩, ⟨areaIndex (2,4,9),true,(59213/500000)⟩,
   ⟨areaIndex (1,2,3),true,(36919/250000)⟩, ⟨areaIndex (2,5,9),true,(31543/250000)⟩, ⟨areaIndex (3,4,5),true,(61777/200000)⟩,
   ⟨areaIndex (1,2,8),true,(335161/1000000)⟩, ⟨areaIndex (0,4,5),true,(326849/1000000)⟩, ⟨areaIndex (0,2,8),true,(211357/500000)⟩,
   ⟨areaIndex (0,1,4),true,(304983/1000000)⟩, ⟨areaIndex (4,5,9),true,(139901/200000)⟩, ⟨areaIndex (1,2,7),true,(149161/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[8, 90, 116, 36, 14],⟨areaIndex (0,5,8),true,(151589/1000000)⟩⟩, .regular ⟨.polynomial 50,[87, 121, 29, 8, 5, 118, 80],⟨areaIndex (2,5,7),true,(1943/15625)⟩⟩,
   .regular ⟨.polynomial 19,[102, 106, 92, 13, 38, 109, 16],⟨areaIndex (1,5,7),true,(119551/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 14, 7, 110, 5, 0, 78],⟨areaIndex (1,7,9),true,(168687/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[94, 0, 38, 111, 14, 108, 16],⟨areaIndex (1,5,7),true,(48903/200000)⟩⟩, .regular ⟨.polynomial 51,[113, 106, 15, 8, 110, 108, 36],⟨areaIndex (1,4,9),true,(146141/500000)⟩⟩,
   .regular ⟨.polynomial 22,[114, 103, 96, 17, 112, 4, 75],⟨areaIndex (2,4,7),true,(58429/250000)⟩⟩, .regular ⟨.polynomial 52,[2, 36, 93, 13, 112, 104, 31],⟨areaIndex (1,7,9),true,(173279/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[128, 94, 10, 8, 127, 99, 87],⟨areaIndex (2,5,7),true,(1988/15625)⟩⟩, .regular ⟨.polynomial 53,[12, 95, 110, 4, 119, 103, 27],⟨areaIndex (1,3,9),true,(32007/200000)⟩⟩,
   .regular ⟨.polynomial 24,[107, 115, 114, 14, 16, 96, 32],⟨areaIndex (1,2,7),true,(38143/250000)⟩⟩, .regular ⟨.polynomial 25,[112, 115, 1, 108, 121, 54, 32],⟨areaIndex (1,2,3),true,(155571/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(155571/1000000)⟩, ⟨areaIndex (1,2,7),true,(38143/250000)⟩, ⟨areaIndex (1,3,9),true,(32007/200000)⟩,
   ⟨areaIndex (2,5,7),true,(1988/15625)⟩, ⟨areaIndex (1,7,9),true,(173279/1000000)⟩, ⟨areaIndex (2,4,7),true,(58429/250000)⟩,
   ⟨areaIndex (1,4,9),true,(146141/500000)⟩, ⟨areaIndex (1,5,7),true,(48903/200000)⟩, ⟨areaIndex (1,7,9),true,(168687/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(119551/500000)⟩, ⟨areaIndex (2,5,7),true,(1943/15625)⟩, ⟨areaIndex (0,5,8),true,(151589/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[14, 116, 6, 109, 122, 100, 33],⟨areaIndex (1,2,4),true,(225769/1000000)⟩⟩, .regular ⟨.polynomial 27,[116, 100, 18, 110, 115, 101, 88],⟨areaIndex (3,7,8),true,(97303/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 111, 18, 102, 16, 101, 89],⟨areaIndex (7,8,9),true,(102577/1000000)⟩⟩, .regular ⟨.polynomial 29,[131, 14, 105],⟨areaIndex (0,4,5),true,(337589/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 120, 113],⟨areaIndex (1,2,8),true,(84643/250000)⟩⟩, .regular ⟨.polynomial 33,[92, 91, 27],⟨areaIndex (2,5,9),false,(462449/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 115, 105],⟨areaIndex (2,5,8),true,(19577/62500)⟩⟩, .regular ⟨.polynomial 35,[20, 112, 109],⟨areaIndex (3,4,5),true,(3891/12500)⟩⟩,
   .regular ⟨.polynomial 36,[107, 106, 5],⟨areaIndex (5,8,9),true,(288577/1000000)⟩⟩, .support 37 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 45] ⟨areaIndex (1,2,5),true,(183697/1000000)⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (0,2,5),true,(337589/1000000)⟩⟩, .regular ⟨.polynomial 39,[3],⟨areaIndex (2,3,5),false,(8609/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(8609/12500)⟩, ⟨areaIndex (0,2,5),true,(337589/1000000)⟩, ⟨areaIndex (1,2,5),true,(183697/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(288577/1000000)⟩, ⟨areaIndex (3,4,5),true,(3891/12500)⟩, ⟨areaIndex (2,5,8),true,(19577/62500)⟩,
   ⟨areaIndex (2,5,9),false,(462449/1000000)⟩, ⟨areaIndex (1,2,8),true,(84643/250000)⟩, ⟨areaIndex (0,4,5),true,(337589/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(102577/1000000)⟩, ⟨areaIndex (3,7,8),true,(97303/1000000)⟩, ⟨areaIndex (1,2,4),true,(225769/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[101, 115, 19, 131, 134, 26, 28],⟨areaIndex (2,7,9),true,(103867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[102, 115, 40, 131, 13, 128, 127],⟨areaIndex (2,3,8),true,(242621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[103, 116, 41, 132, 13, 126],⟨areaIndex (2,4,8),true,(12537/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[104, 117, 42, 133, 5, 102],⟨areaIndex (2,5,8),false,(115999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[105, 118, 43, 134, 138, 30, 32],⟨areaIndex (2,8,9),true,(111867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[106, 119, 44, 135, 138, 9],⟨areaIndex (3,4,8),true,(6303/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[107, 120, 45, 136, 24, 40],⟨areaIndex (4,8,9),true,(259761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[108, 121, 46, 137, 23, 98, 117],⟨areaIndex (7,8,9),false,(3168/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[107, 123, 23, 25, 156, 41, 154],⟨areaIndex (0,1,7),true,(124509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[108, 123, 14, 6, 10, 17],⟨areaIndex (0,5,8),true,(80109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[6, 121, 131, 25, 6],⟨areaIndex (2,5,7),false,(69499/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[107, 14, 4, 125, 110, 37],⟨areaIndex (2,4,8),false,(442963/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(442963/1000000)⟩, ⟨areaIndex (2,5,7),false,(69499/250000)⟩, ⟨areaIndex (0,5,8),true,(80109/500000)⟩,
   ⟨areaIndex (0,1,7),true,(124509/1000000)⟩, ⟨areaIndex (7,8,9),false,(3168/15625)⟩, ⟨areaIndex (4,8,9),true,(259761/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6303/50000)⟩, ⟨areaIndex (2,8,9),true,(111867/1000000)⟩, ⟨areaIndex (2,5,8),false,(115999/250000)⟩,
   ⟨areaIndex (2,4,8),true,(12537/50000)⟩, ⟨areaIndex (2,3,8),true,(242621/1000000)⟩, ⟨areaIndex (2,7,9),true,(103867/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[108, 15, 5, 126, 110, 18],⟨areaIndex (2,8,9),false,(44327/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[109, 16, 6, 127, 109],⟨areaIndex (4,8,9),false,(435937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[60, 23, 124, 125, 16, 21, 148],⟨areaIndex (1,2,7),true,(41729/250000)⟩⟩, .regular ⟨.polynomial 1,[127, 24],⟨areaIndex (4,5,9),true,(702427/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 157, 147],⟨areaIndex (0,1,4),true,(310509/1000000)⟩⟩, .regular ⟨.polynomial 42,[157, 7, 131],⟨areaIndex (0,4,5),true,(173109/500000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 146, 139],⟨areaIndex (1,2,8),true,(88229/250000)⟩⟩, .regular ⟨.polynomial 44,[13, 136, 133],⟨areaIndex (3,4,5),true,(15603/50000)⟩⟩,
   .regular ⟨.polynomial 54,[168, 25, 21, 1, 71],⟨areaIndex (1,2,5),true,(206417/1000000)⟩⟩, .regular ⟨.polynomial 45,[22, 47, 164, 145, 128],⟨areaIndex (2,5,9),true,(6673/50000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 147, 156, 20, 9],⟨areaIndex (1,2,3),true,(78091/500000)⟩⟩, .regular ⟨.polynomial 47,[150, 1, 148, 147, 23],⟨areaIndex (2,4,9),true,(60813/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(60813/500000)⟩, ⟨areaIndex (1,2,3),true,(78091/500000)⟩, ⟨areaIndex (2,5,9),true,(6673/50000)⟩,
   ⟨areaIndex (1,2,5),true,(206417/1000000)⟩, ⟨areaIndex (3,4,5),true,(15603/50000)⟩, ⟨areaIndex (1,2,8),true,(88229/250000)⟩,
   ⟨areaIndex (0,4,5),true,(173109/500000)⟩, ⟨areaIndex (0,1,4),true,(310509/1000000)⟩, ⟨areaIndex (4,5,9),true,(702427/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(41729/250000)⟩, ⟨areaIndex (4,8,9),false,(435937/1000000)⟩, ⟨areaIndex (2,8,9),false,(44327/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[157, 138, 154, 4, 125],⟨areaIndex (3,4,8),true,(25263/200000)⟩⟩, .regular ⟨.polynomial 48,[26, 140, 7, 40, 124],⟨areaIndex (0,5,7),true,(323/2000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 140, 8, 31, 125],⟨areaIndex (0,5,8),true,(1307/8000)⟩⟩, .regular ⟨.polynomial 56,[6, 11, 159, 5, 126],⟨areaIndex (1,5,9),true,(277601/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[160, 31, 0, 142, 124],⟨areaIndex (1,5,8),true,(276557/1000000)⟩⟩, .regular ⟨.polynomial 57,[161, 172, 13, 177, 47, 30, 136],⟨areaIndex (1,5,9),true,(69587/250000)⟩⟩,
   .regular ⟨.polynomial 50,[140, 174, 29, 12, 8, 171, 133],⟨areaIndex (2,5,7),true,(128871/1000000)⟩⟩, .regular ⟨.polynomial 19,[155, 159, 145, 16, 36, 162, 19],⟨areaIndex (1,5,7),true,(15407/62500)⟩⟩,
   .regular ⟨.polynomial 20,[16, 17, 10, 163, 8, 0, 131],⟨areaIndex (1,7,9),true,(37301/200000)⟩⟩, .regular ⟨.polynomial 21,[147, 0, 36, 164, 17, 161, 19],⟨areaIndex (1,5,7),true,(125601/500000)⟩⟩,
   .regular ⟨.polynomial 51,[166, 159, 18, 11, 4, 161, 34],⟨areaIndex (1,4,9),true,(311219/1000000)⟩⟩, .regular ⟨.polynomial 22,[167, 156, 149, 20, 165, 4, 128],⟨areaIndex (2,4,7),true,(239733/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(239733/1000000)⟩, ⟨areaIndex (1,4,9),true,(311219/1000000)⟩, ⟨areaIndex (1,5,7),true,(125601/500000)⟩,
   ⟨areaIndex (1,7,9),true,(37301/200000)⟩, ⟨areaIndex (1,5,7),true,(15407/62500)⟩, ⟨areaIndex (2,5,7),true,(128871/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(69587/250000)⟩, ⟨areaIndex (1,5,8),true,(276557/1000000)⟩, ⟨areaIndex (1,5,9),true,(277601/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1307/8000)⟩, ⟨areaIndex (0,5,7),true,(323/2000)⟩, ⟨areaIndex (3,4,8),true,(25263/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[2, 31, 146, 17, 6, 157, 32],⟨areaIndex (1,7,9),true,(187089/1000000)⟩⟩, .regular ⟨.polynomial 23,[181, 147, 13, 11, 180, 152, 140],⟨areaIndex (2,5,7),true,(130153/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 148, 163, 4, 172, 156, 27],⟨areaIndex (1,3,9),true,(167397/1000000)⟩⟩, .regular ⟨.polynomial 25,[164, 167, 0, 160, 173, 49, 31],⟨areaIndex (1,2,3),true,(20509/125000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 168, 5, 161, 174, 152, 32],⟨areaIndex (1,2,4),true,(241199/1000000)⟩⟩, .regular ⟨.polynomial 27,[168, 152, 21, 162, 167, 153, 140],⟨areaIndex (3,7,8),true,(6103/62500)⟩⟩,
   .regular ⟨.polynomial 28,[26, 163, 20, 154, 18, 153, 141],⟨areaIndex (7,8,9),true,(52017/500000)⟩⟩, .regular ⟨.polynomial 29,[183, 16, 157],⟨areaIndex (0,4,5),true,(559/1600)⟩⟩,
   .regular ⟨.polynomial 34,[6, 165, 155],⟨areaIndex (2,5,8),true,(316153/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 162, 159],⟨areaIndex (3,4,5),true,(62463/200000)⟩⟩,
   .regular ⟨.polynomial 36,[157, 156, 3],⟨areaIndex (5,8,9),true,(145017/500000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (0,2,5),true,(559/1600)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(559/1600)⟩, ⟨areaIndex (5,8,9),true,(145017/500000)⟩, ⟨areaIndex (3,4,5),true,(62463/200000)⟩,
   ⟨areaIndex (2,5,8),true,(316153/1000000)⟩, ⟨areaIndex (0,4,5),true,(559/1600)⟩, ⟨areaIndex (7,8,9),true,(52017/500000)⟩,
   ⟨areaIndex (3,7,8),true,(6103/62500)⟩, ⟨areaIndex (1,2,4),true,(241199/1000000)⟩, ⟨areaIndex (1,2,3),true,(20509/125000)⟩,
   ⟨areaIndex (1,3,9),true,(167397/1000000)⟩, ⟨areaIndex (2,5,7),true,(130153/1000000)⟩, ⟨areaIndex (1,7,9),true,(187089/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[2],⟨areaIndex (2,3,5),false,(137537/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[150, 164, 15, 180, 183, 25, 27],⟨areaIndex (2,7,9),true,(105797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[151, 164, 21, 180, 9, 174],⟨areaIndex (2,4,8),true,(252417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[152, 165, 22, 181, 30, 150],⟨areaIndex (2,5,8),false,(461527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[153, 166, 23, 182, 185, 6],⟨areaIndex (3,4,8),true,(63199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[154, 167, 24, 183, 18, 37],⟨areaIndex (4,8,9),true,(262771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[155, 168, 25, 184, 24, 150],⟨areaIndex (5,8,9),false,(215989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[156, 169, 26, 185, 18, 146, 165],⟨areaIndex (7,8,9),false,(50313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[155, 171, 18, 20, 204, 39, 202],⟨areaIndex (0,1,7),true,(126073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[156, 171, 12, 6, 9, 13],⟨areaIndex (0,5,8),true,(41751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[6, 169, 179, 20, 6],⟨areaIndex (2,5,7),false,(275527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[155, 12, 5, 173, 155],⟨areaIndex (4,8,9),false,(5431/12500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(5431/12500)⟩, ⟨areaIndex (2,5,7),false,(275527/1000000)⟩, ⟨areaIndex (0,5,8),true,(41751/250000)⟩,
   ⟨areaIndex (0,1,7),true,(126073/1000000)⟩, ⟨areaIndex (7,8,9),false,(50313/250000)⟩, ⟨areaIndex (5,8,9),false,(215989/500000)⟩,
   ⟨areaIndex (4,8,9),true,(262771/1000000)⟩, ⟨areaIndex (3,4,8),true,(63199/500000)⟩, ⟨areaIndex (2,5,8),false,(461527/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(252417/1000000)⟩, ⟨areaIndex (2,7,9),true,(105797/1000000)⟩, ⟨areaIndex (2,3,5),false,(137537/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[5, 17, 170, 171, 39, 41, 194],⟨areaIndex (1,2,7),true,(176271/1000000)⟩⟩, .regular ⟨.polynomial 1,[173, 18],⟨areaIndex (4,5,9),true,(175971/250000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 203, 193],⟨areaIndex (0,1,4),true,(312073/1000000)⟩⟩, .regular ⟨.polynomial 42,[203, 5, 177],⟨areaIndex (0,4,5),true,(88251/250000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 192, 185],⟨areaIndex (1,2,8),true,(362271/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 182, 179],⟨areaIndex (3,4,5),true,(156199/500000)⟩⟩,
   .regular ⟨.polynomial 54,[214, 21, 18, 1, 117],⟨areaIndex (1,2,5),true,(13571/62500)⟩⟩, .regular ⟨.polynomial 45,[19, 43, 210, 191, 174],⟨areaIndex (2,5,9),true,(136397/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[195, 0, 193, 192, 19],⟨areaIndex (2,4,9),true,(15303/125000)⟩⟩, .regular ⟨.polynomial 9,[202, 183, 199, 3, 170],⟨areaIndex (3,4,8),true,(5057/40000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 185, 6, 32, 169],⟨areaIndex (0,5,7),true,(33511/200000)⟩⟩, .regular ⟨.polynomial 55,[23, 185, 7, 26, 170],⟨areaIndex (0,5,8),true,(21043/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21043/125000)⟩, ⟨areaIndex (0,5,7),true,(33511/200000)⟩, ⟨areaIndex (3,4,8),true,(5057/40000)⟩,
   ⟨areaIndex (2,4,9),true,(15303/125000)⟩, ⟨areaIndex (2,5,9),true,(136397/1000000)⟩, ⟨areaIndex (1,2,5),true,(13571/62500)⟩,
   ⟨areaIndex (3,4,5),true,(156199/500000)⟩, ⟨areaIndex (1,2,8),true,(362271/1000000)⟩, ⟨areaIndex (0,4,5),true,(88251/250000)⟩,
   ⟨areaIndex (0,1,4),true,(312073/1000000)⟩, ⟨areaIndex (4,5,9),true,(175971/250000)⟩, ⟨areaIndex (1,2,7),true,(176271/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[5, 186, 204, 27, 171],⟨areaIndex (1,5,8),true,(139963/500000)⟩⟩, .regular ⟨.polynomial 57,[205, 216, 11, 221, 38, 25, 180],⟨areaIndex (1,5,9),true,(290261/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[184, 218, 24, 10, 6, 215, 177],⟨areaIndex (2,5,7),true,(26153/200000)⟩⟩, .regular ⟨.polynomial 20,[13, 14, 7, 206, 6, 41, 174],⟨areaIndex (1,7,9),true,(97851/500000)⟩⟩,
   .regular ⟨.polynomial 21,[190, 0, 29, 207, 14, 204, 16],⟨areaIndex (1,5,7),true,(63659/250000)⟩⟩, .regular ⟨.polynomial 51,[209, 202, 15, 37, 3, 204, 28],⟨areaIndex (1,4,9),true,(32259/100000)⟩⟩,
   .regular ⟨.polynomial 22,[210, 199, 192, 17, 208, 3, 171],⟨areaIndex (2,4,7),true,(242623/1000000)⟩⟩, .regular ⟨.polynomial 23,[223, 189, 10, 8, 222, 194, 182],⟨areaIndex (2,5,7),true,(65573/500000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 190, 205, 3, 214, 198, 21],⟨areaIndex (1,3,9),true,(172719/1000000)⟩⟩, .regular ⟨.polynomial 25,[206, 209, 0, 202, 215, 39, 25],⟨areaIndex (1,2,3),true,(83957/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 210, 4, 203, 216, 194, 26],⟨areaIndex (1,2,4),true,(12431/50000)⟩⟩, .regular ⟨.polynomial 27,[210, 194, 17, 204, 209, 195, 182],⟨areaIndex (3,7,8),true,(24421/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24421/250000)⟩, ⟨areaIndex (1,2,4),true,(12431/50000)⟩, ⟨areaIndex (1,2,3),true,(83957/500000)⟩,
   ⟨areaIndex (1,3,9),true,(172719/1000000)⟩, ⟨areaIndex (2,5,7),true,(65573/500000)⟩, ⟨areaIndex (2,4,7),true,(242623/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(32259/100000)⟩, ⟨areaIndex (1,5,7),true,(63659/250000)⟩, ⟨areaIndex (1,7,9),true,(97851/500000)⟩,
   ⟨areaIndex (2,5,7),true,(26153/200000)⟩, ⟨areaIndex (1,5,9),true,(290261/1000000)⟩, ⟨areaIndex (1,5,8),true,(139963/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[22, 205, 16, 196, 15, 195, 183],⟨areaIndex (7,8,9),true,(52299/500000)⟩⟩, .regular ⟨.polynomial 29,[225, 13, 199],⟨areaIndex (0,4,5),true,(44293/125000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 207, 197],⟨areaIndex (2,5,8),true,(158573/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 204, 201],⟨areaIndex (3,4,5),true,(12497/40000)⟩⟩,
   .regular ⟨.polynomial 36,[199, 198, 3],⟨areaIndex (5,8,9),true,(145299/500000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (0,2,5),true,(44293/125000)⟩⟩,
   .regular ⟨.polynomial 39,[2],⟨areaIndex (2,3,5),false,(27503/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[192, 206, 14, 222, 225, 22, 23],⟨areaIndex (2,7,9),true,(26617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[193, 206, 19, 222, 9, 216],⟨areaIndex (2,4,8),true,(253223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[194, 207, 20, 223, 26, 192],⟨areaIndex (2,5,8),false,(460363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[195, 208, 21, 224, 227, 6],⟨areaIndex (3,4,8),true,(63217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[196, 209, 22, 225, 17, 33],⟨areaIndex (4,8,9),true,(132241/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(132241/500000)⟩, ⟨areaIndex (3,4,8),true,(63217/500000)⟩, ⟨areaIndex (2,5,8),false,(460363/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(253223/1000000)⟩, ⟨areaIndex (2,7,9),true,(26617/250000)⟩, ⟨areaIndex (2,3,5),false,(27503/40000)⟩,
   ⟨areaIndex (0,2,5),true,(44293/125000)⟩, ⟨areaIndex (5,8,9),true,(145299/500000)⟩, ⟨areaIndex (3,4,5),true,(12497/40000)⟩,
   ⟨areaIndex (2,5,8),true,(158573/500000)⟩, ⟨areaIndex (0,4,5),true,(44293/125000)⟩, ⟨areaIndex (7,8,9),true,(52299/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[197, 210, 23, 226, 22, 192],⟨areaIndex (5,8,9),false,(430683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[198, 211, 24, 227, 21, 188, 207],⟨areaIndex (7,8,9),false,(50079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[197, 213, 18, 19, 246, 35, 244],⟨areaIndex (0,1,7),true,(25313/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[198, 213, 12, 6, 9, 13],⟨areaIndex (0,5,8),true,(16979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[6, 211, 221, 20, 6],⟨areaIndex (2,5,7),false,(274363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[197, 12, 5, 215, 197],⟨areaIndex (4,8,9),false,(108479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[5, 17, 212, 213, 35, 37, 236],⟨areaIndex (1,2,7),true,(181293/1000000)⟩⟩, .regular ⟨.polynomial 1,[215, 18],⟨areaIndex (4,5,9),true,(11007/15625)⟩⟩,
   .regular ⟨.polynomial 40,[5, 245, 235],⟨areaIndex (0,1,4),true,(62513/200000)⟩⟩, .regular ⟨.polynomial 42,[245, 5, 219],⟨areaIndex (0,4,5),true,(35579/100000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 234, 227],⟨areaIndex (1,2,8),true,(367293/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 224, 221],⟨areaIndex (3,4,5),true,(156217/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(156217/500000)⟩, ⟨areaIndex (1,2,8),true,(367293/1000000)⟩, ⟨areaIndex (0,4,5),true,(35579/100000)⟩,
   ⟨areaIndex (0,1,4),true,(62513/200000)⟩, ⟨areaIndex (4,5,9),true,(11007/15625)⟩, ⟨areaIndex (1,2,7),true,(181293/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(108479/250000)⟩, ⟨areaIndex (2,5,7),false,(274363/1000000)⟩, ⟨areaIndex (0,5,8),true,(16979/100000)⟩,
   ⟨areaIndex (0,1,7),true,(25313/200000)⟩, ⟨areaIndex (7,8,9),false,(50079/250000)⟩, ⟨areaIndex (5,8,9),false,(430683/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[256, 21, 18, 1, 159],⟨areaIndex (1,2,5),true,(27781/125000)⟩⟩, .regular ⟨.polynomial 45,[19, 40, 252, 233, 216],⟨areaIndex (2,5,9),true,(137433/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[237, 0, 235, 234, 19],⟨areaIndex (2,4,9),true,(122661/1000000)⟩⟩, .regular ⟨.polynomial 9,[244, 225, 241, 3, 212],⟨areaIndex (3,4,8),true,(31609/250000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 227, 6, 32, 211],⟨areaIndex (0,5,7),true,(170011/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 227, 7, 26, 212],⟨areaIndex (0,5,8),true,(85163/500000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 228, 246, 27, 213],⟨areaIndex (1,5,8),true,(140643/500000)⟩⟩, .regular ⟨.polynomial 57,[247, 258, 11, 263, 37, 25, 222],⟨areaIndex (1,5,9),true,(74209/250000)⟩⟩,
   .regular ⟨.polynomial 50,[226, 260, 24, 10, 6, 257, 219],⟨areaIndex (2,5,7),true,(32871/250000)⟩⟩, .regular ⟨.polynomial 20,[13, 14, 7, 248, 6, 40, 216],⟨areaIndex (1,7,9),true,(100313/500000)⟩⟩,
   .regular ⟨.polynomial 21,[232, 0, 29, 249, 14, 246, 16],⟨areaIndex (1,5,7),true,(51253/200000)⟩⟩, .regular ⟨.polynomial 51,[251, 244, 15, 37, 3, 246, 28],⟨areaIndex (1,4,9),true,(32809/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(32809/100000)⟩, ⟨areaIndex (1,5,7),true,(51253/200000)⟩, ⟨areaIndex (1,7,9),true,(100313/500000)⟩,
   ⟨areaIndex (2,5,7),true,(32871/250000)⟩, ⟨areaIndex (1,5,9),true,(74209/250000)⟩, ⟨areaIndex (1,5,8),true,(140643/500000)⟩,
   ⟨areaIndex (0,5,8),true,(85163/500000)⟩, ⟨areaIndex (0,5,7),true,(170011/1000000)⟩, ⟨areaIndex (3,4,8),true,(31609/250000)⟩,
   ⟨areaIndex (2,4,9),true,(122661/1000000)⟩, ⟨areaIndex (2,5,9),true,(137433/1000000)⟩, ⟨areaIndex (1,2,5),true,(27781/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[252, 241, 234, 17, 250, 3, 213],⟨areaIndex (2,4,7),true,(244003/1000000)⟩⟩, .regular ⟨.polynomial 23,[265, 231, 10, 8, 264, 236, 224],⟨areaIndex (2,5,7),true,(26307/200000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 232, 247, 3, 256, 240, 21],⟨areaIndex (1,3,9),true,(87653/500000)⟩⟩, .regular ⟨.polynomial 25,[248, 251, 0, 244, 257, 39, 25],⟨areaIndex (1,2,3),true,(42479/250000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 252, 4, 245, 258, 236, 26],⟨areaIndex (1,2,4),true,(50489/200000)⟩⟩, .regular ⟨.polynomial 27,[252, 236, 17, 246, 251, 237, 224],⟨areaIndex (3,7,8),true,(12211/125000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 247, 16, 238, 15, 237, 225],⟨areaIndex (7,8,9),true,(52399/500000)⟩⟩, .regular ⟨.polynomial 29,[267, 13, 241],⟨areaIndex (0,4,5),true,(178163/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 249, 239],⟨areaIndex (2,5,8),true,(63507/200000)⟩⟩, .regular ⟨.polynomial 35,[17, 246, 243],⟨areaIndex (3,4,5),true,(78109/250000)⟩⟩,
   .regular ⟨.polynomial 36,[241, 240, 3],⟨areaIndex (5,8,9),true,(145399/500000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (0,2,5),true,(178163/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(178163/500000)⟩, ⟨areaIndex (5,8,9),true,(145399/500000)⟩, ⟨areaIndex (3,4,5),true,(78109/250000)⟩,
   ⟨areaIndex (2,5,8),true,(63507/200000)⟩, ⟨areaIndex (0,4,5),true,(178163/500000)⟩, ⟨areaIndex (7,8,9),true,(52399/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12211/125000)⟩, ⟨areaIndex (1,2,4),true,(50489/200000)⟩, ⟨areaIndex (1,2,3),true,(42479/250000)⟩,
   ⟨areaIndex (1,3,9),true,(87653/500000)⟩, ⟨areaIndex (2,5,7),true,(26307/200000)⟩, ⟨areaIndex (2,4,7),true,(244003/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[2],⟨areaIndex (2,3,5),false,(171891/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[234, 248, 14, 264, 267, 22, 23],⟨areaIndex (2,7,9),true,(106707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[235, 248, 19, 264, 9, 258],⟨areaIndex (2,4,8),true,(253639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[236, 249, 20, 265, 26, 234],⟨areaIndex (2,5,8),false,(459807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[237, 250, 21, 266, 269, 6],⟨areaIndex (3,4,8),true,(126437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[238, 251, 22, 267, 17, 33],⟨areaIndex (4,8,9),true,(265263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[239, 252, 23, 268, 22, 234],⟨areaIndex (5,8,9),false,(429969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[240, 253, 24, 269, 21, 230, 249],⟨areaIndex (7,8,9),false,(199781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[239, 255, 18, 19, 288, 35, 286],⟨areaIndex (0,1,7),true,(6337/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[240, 255, 12, 6, 9, 13],⟨areaIndex (0,5,8),true,(85451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[6, 253, 263, 20, 6],⟨areaIndex (2,5,7),false,(273807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[239, 12, 5, 257, 239],⟨areaIndex (4,8,9),false,(108429/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(108429/250000)⟩, ⟨areaIndex (2,5,7),false,(273807/1000000)⟩, ⟨areaIndex (0,5,8),true,(85451/500000)⟩,
   ⟨areaIndex (0,1,7),true,(6337/50000)⟩, ⟨areaIndex (7,8,9),false,(199781/1000000)⟩, ⟨areaIndex (5,8,9),false,(429969/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(265263/1000000)⟩, ⟨areaIndex (3,4,8),true,(126437/1000000)⟩, ⟨areaIndex (2,5,8),false,(459807/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(253639/1000000)⟩, ⟨areaIndex (2,7,9),true,(106707/1000000)⟩, ⟨areaIndex (2,3,5),false,(171891/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[5, 17, 254, 255, 35, 37, 278],⟨areaIndex (1,2,7),true,(18383/100000)⟩⟩, .regular ⟨.polynomial 1,[257, 18],⟨areaIndex (4,5,9),true,(88081/125000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 287, 277],⟨areaIndex (0,1,4),true,(15637/50000)⟩⟩, .regular ⟨.polynomial 42,[287, 5, 261],⟨areaIndex (0,4,5),true,(178451/500000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 276, 269],⟨areaIndex (1,2,8),true,(36983/100000)⟩⟩, .regular ⟨.polynomial 44,[12, 266, 263],⟨areaIndex (3,4,5),true,(312437/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[298, 21, 18, 1, 201],⟨areaIndex (1,2,5),true,(224571/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 40, 294, 275, 258],⟨areaIndex (2,5,9),true,(27563/200000)⟩⟩,
   .regular ⟨.polynomial 47,[279, 0, 277, 276, 19],⟨areaIndex (2,4,9),true,(122743/1000000)⟩⟩, .regular ⟨.polynomial 55,[21, 267, 5, 24, 252],⟨areaIndex (0,5,8),true,(34223/200000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 268, 286, 25, 253],⟨areaIndex (1,5,8),true,(140927/500000)⟩⟩, .regular ⟨.polynomial 59,[6, 269, 285, 26, 248],⟨areaIndex (2,4,8),true,(15883/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(15883/62500)⟩, ⟨areaIndex (1,5,8),true,(140927/500000)⟩, ⟨areaIndex (0,5,8),true,(34223/200000)⟩,
   ⟨areaIndex (2,4,9),true,(122743/1000000)⟩, ⟨areaIndex (2,5,9),true,(27563/200000)⟩, ⟨areaIndex (1,2,5),true,(224571/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(312437/1000000)⟩, ⟨areaIndex (1,2,8),true,(36983/100000)⟩, ⟨areaIndex (0,4,5),true,(178451/500000)⟩,
   ⟨areaIndex (0,1,4),true,(15637/50000)⟩, ⟨areaIndex (4,5,9),true,(88081/125000)⟩, ⟨areaIndex (1,2,7),true,(18383/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[288, 299, 10, 304, 36, 24, 263],⟨areaIndex (1,5,9),true,(149947/500000)⟩⟩, .regular ⟨.polynomial 50,[267, 301, 23, 9, 5, 298, 260],⟨areaIndex (2,5,7),true,(131757/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 13, 6, 289, 5, 39, 257],⟨areaIndex (1,7,9),true,(12691/62500)⟩⟩, .regular ⟨.polynomial 21,[273, 0, 28, 290, 13, 287, 15],⟨areaIndex (1,5,7),true,(25699/100000)⟩⟩,
   .regular ⟨.polynomial 51,[292, 285, 14, 36, 3, 287, 27],⟨areaIndex (1,4,9),true,(82709/250000)⟩⟩, .regular ⟨.polynomial 22,[293, 282, 275, 16, 291, 3, 254],⟨areaIndex (2,4,7),true,(30581/125000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 272, 287, 2, 296, 280, 19],⟨areaIndex (1,3,9),true,(44147/250000)⟩⟩, .regular ⟨.polynomial 25,[288, 291, 0, 284, 297, 37, 23],⟨areaIndex (1,2,3),true,(17097/100000)⟩⟩,
   .regular ⟨.polynomial 27,[291, 275, 14, 285, 290, 276, 263],⟨areaIndex (3,7,8),true,(97689/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 286, 13, 277, 12, 276, 264],⟨areaIndex (7,8,9),true,(10487/100000)⟩⟩,
   .regular ⟨.polynomial 29,[306, 12, 280],⟨areaIndex (0,4,5),true,(71423/200000)⟩⟩, .regular ⟨.polynomial 34,[9, 288, 278],⟨areaIndex (2,5,8),true,(317757/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(317757/1000000)⟩, ⟨areaIndex (0,4,5),true,(71423/200000)⟩, ⟨areaIndex (7,8,9),true,(10487/100000)⟩,
   ⟨areaIndex (3,7,8),true,(97689/1000000)⟩, ⟨areaIndex (1,2,3),true,(17097/100000)⟩, ⟨areaIndex (1,3,9),true,(44147/250000)⟩,
   ⟨areaIndex (2,4,7),true,(30581/125000)⟩, ⟨areaIndex (1,4,9),true,(82709/250000)⟩, ⟨areaIndex (1,5,7),true,(25699/100000)⟩,
   ⟨areaIndex (1,7,9),true,(12691/62500)⟩, ⟨areaIndex (2,5,7),true,(131757/1000000)⟩, ⟨areaIndex (1,5,9),true,(149947/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[279, 278, 2],⟨areaIndex (5,8,9),true,(29087/100000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (0,2,5),true,(71423/200000)⟩⟩,
   .regular ⟨.polynomial 39,[20],⟨areaIndex (2,3,5),false,(687563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[272, 286, 11, 302, 305, 18, 19],⟨areaIndex (2,7,9),true,(106799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[273, 286, 17, 302, 21, 271],⟨areaIndex (2,5,8),false,(91911/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[274, 287, 18, 303, 12, 27],⟨areaIndex (4,8,9),true,(265627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[275, 288, 19, 304, 17, 270],⟨areaIndex (5,8,9),false,(429637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[276, 289, 20, 305, 16, 266, 285],⟨areaIndex (7,8,9),false,(199517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[275, 291, 18, 14, 324, 29, 322],⟨areaIndex (0,1,7),true,(15853/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[276, 291, 9, 21, 7, 10],⟨areaIndex (0,5,8),true,(171373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[5, 289, 299, 20, 5],⟨areaIndex (2,5,7),false,(54711/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[275, 10, 5, 293, 275],⟨areaIndex (4,8,9),false,(108411/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(108411/250000)⟩, ⟨areaIndex (2,5,7),false,(54711/200000)⟩, ⟨areaIndex (0,5,8),true,(171373/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15853/125000)⟩, ⟨areaIndex (7,8,9),false,(199517/1000000)⟩, ⟨areaIndex (5,8,9),false,(429637/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(265627/1000000)⟩, ⟨areaIndex (2,5,8),false,(91911/200000)⟩, ⟨areaIndex (2,7,9),true,(106799/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(687563/1000000)⟩, ⟨areaIndex (0,2,5),true,(71423/200000)⟩, ⟨areaIndex (5,8,9),true,(29087/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[5, 14, 290, 291, 29, 31, 314],⟨areaIndex (1,2,7),true,(92519/500000)⟩⟩, .regular ⟨.polynomial 1,[293, 15],⟨areaIndex (4,5,9),true,(8809/12500)⟩⟩,
   .regular ⟨.polynomial 40,[5, 323, 313],⟨areaIndex (0,1,4),true,(39103/125000)⟩⟩, .regular ⟨.polynomial 42,[323, 5, 297],⟨areaIndex (0,4,5),true,(357373/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 312, 305],⟨areaIndex (1,2,8),true,(185519/500000)⟩⟩, .regular ⟨.polynomial 54,[333, 17, 15, 0, 236],⟨areaIndex (1,2,5),true,(112803/500000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 33, 329, 310, 293],⟨areaIndex (2,5,9),true,(137963/1000000)⟩⟩, .regular ⟨.polynomial 47,[314, 0, 312, 311, 16],⟨areaIndex (2,4,9),true,(61387/500000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 302, 4, 20, 287],⟨areaIndex (0,5,8),true,(42867/250000)⟩⟩, .regular ⟨.polynomial 58,[3, 303, 321, 21, 288],⟨areaIndex (1,5,8),true,(141073/500000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 304, 320, 22, 283],⟨areaIndex (2,4,8),true,(31811/125000)⟩⟩, .regular ⟨.polynomial 57,[323, 334, 9, 339, 30, 21, 298],⟨areaIndex (1,5,9),true,(6027/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(6027/20000)⟩, ⟨areaIndex (2,4,8),true,(31811/125000)⟩, ⟨areaIndex (1,5,8),true,(141073/500000)⟩,
   ⟨areaIndex (0,5,8),true,(42867/250000)⟩, ⟨areaIndex (2,4,9),true,(61387/500000)⟩, ⟨areaIndex (2,5,9),true,(137963/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(112803/500000)⟩, ⟨areaIndex (1,2,8),true,(185519/500000)⟩, ⟨areaIndex (0,4,5),true,(357373/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(39103/125000)⟩, ⟨areaIndex (4,5,9),true,(8809/12500)⟩, ⟨areaIndex (1,2,7),true,(92519/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[302, 336, 20, 8, 5, 333, 295],⟨areaIndex (2,5,7),true,(131867/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 12, 6, 324, 5, 33, 292],⟨areaIndex (1,7,9),true,(40839/200000)⟩⟩,
   .regular ⟨.polynomial 21,[308, 0, 25, 325, 12, 322, 14],⟨areaIndex (1,5,7),true,(257307/1000000)⟩⟩, .regular ⟨.polynomial 51,[327, 320, 13, 31, 3, 322, 24],⟨areaIndex (1,4,9),true,(4153/12500)⟩⟩,
   .regular ⟨.polynomial 22,[328, 317, 310, 15, 326, 3, 289],⟨areaIndex (2,4,7),true,(244943/1000000)⟩⟩, .regular ⟨.polynomial 53,[33, 307, 322, 2, 331, 315, 18],⟨areaIndex (1,3,9),true,(177217/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[323, 326, 0, 319, 332, 33, 22],⟨areaIndex (1,2,3),true,(17149/100000)⟩⟩, .regular ⟨.polynomial 28,[17, 320, 12, 311, 11, 310, 298],⟨areaIndex (7,8,9),true,(104897/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[340, 11, 314],⟨areaIndex (0,4,5),true,(89367/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 322, 312],⟨areaIndex (2,5,8),true,(317867/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[313, 312, 2],⟨areaIndex (5,8,9),true,(290897/1000000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (0,2,5),true,(89367/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(89367/250000)⟩, ⟨areaIndex (5,8,9),true,(290897/1000000)⟩, ⟨areaIndex (2,5,8),true,(317867/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(89367/250000)⟩, ⟨areaIndex (7,8,9),true,(104897/1000000)⟩, ⟨areaIndex (1,2,3),true,(17149/100000)⟩,
   ⟨areaIndex (1,3,9),true,(177217/1000000)⟩, ⟨areaIndex (2,4,7),true,(244943/1000000)⟩, ⟨areaIndex (1,4,9),true,(4153/12500)⟩,
   ⟨areaIndex (1,5,7),true,(257307/1000000)⟩, ⟨areaIndex (1,7,9),true,(40839/200000)⟩, ⟨areaIndex (2,5,7),true,(131867/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[305, 319, 9, 335, 338, 16, 17],⟨areaIndex (2,7,9),true,(21367/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[306, 319, 15, 335, 9, 23],⟨areaIndex (4,8,9),true,(265803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[307, 320, 16, 336, 14, 302],⟨areaIndex (5,8,9),false,(429479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[306, 322, 14, 10, 355, 24, 353],⟨areaIndex (0,1,7),true,(25373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[307, 322, 6, 17, 4, 7],⟨areaIndex (0,5,8),true,(42897/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[305, 6, 3, 323, 305],⟨areaIndex (4,8,9),false,(433617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[3, 10, 320, 321, 24, 25, 344],⟨areaIndex (1,2,7),true,(92797/500000)⟩⟩, .regular ⟨.polynomial 1,[323, 11],⟨areaIndex (4,5,9),true,(704747/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 353, 343],⟨areaIndex (0,1,4),true,(62573/200000)⟩⟩, .regular ⟨.polynomial 42,[353, 4, 327],⟨areaIndex (0,4,5),true,(89397/250000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 342, 335],⟨areaIndex (1,2,8),true,(185797/500000)⟩⟩, .regular ⟨.polynomial 54,[363, 13, 11, 0, 266],⟨areaIndex (1,2,5),true,(226079/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(226079/1000000)⟩, ⟨areaIndex (1,2,8),true,(185797/500000)⟩, ⟨areaIndex (0,4,5),true,(89397/250000)⟩,
   ⟨areaIndex (0,1,4),true,(62573/200000)⟩, ⟨areaIndex (4,5,9),true,(704747/1000000)⟩, ⟨areaIndex (1,2,7),true,(92797/500000)⟩,
   ⟨areaIndex (4,8,9),false,(433617/1000000)⟩, ⟨areaIndex (0,5,8),true,(42897/250000)⟩, ⟨areaIndex (0,1,7),true,(25373/200000)⟩,
   ⟨areaIndex (5,8,9),false,(429479/1000000)⟩, ⟨areaIndex (4,8,9),true,(265803/1000000)⟩, ⟨areaIndex (2,7,9),true,(21367/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[12, 28, 359, 340, 323],⟨areaIndex (2,5,9),true,(69013/500000)⟩⟩, .regular ⟨.polynomial 47,[344, 0, 342, 341, 46],⟨areaIndex (2,4,9),true,(122787/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 332, 4, 16, 317],⟨areaIndex (0,5,8),true,(10727/62500)⟩⟩, .regular ⟨.polynomial 58,[3, 333, 351, 17, 318],⟨areaIndex (1,5,8),true,(282287/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 334, 350, 18, 313],⟨areaIndex (2,4,8),true,(127329/500000)⟩⟩, .regular ⟨.polynomial 57,[353, 364, 9, 369, 25, 17, 328],⟨areaIndex (1,5,9),true,(75519/250000)⟩⟩,
   .regular ⟨.polynomial 50,[332, 366, 17, 8, 5, 363, 325],⟨areaIndex (2,5,7),true,(26383/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 12, 6, 354, 5, 28, 322],⟨areaIndex (1,7,9),true,(40943/200000)⟩⟩,
   .regular ⟨.polynomial 21,[338, 0, 21, 355, 12, 352, 14],⟨areaIndex (1,5,7),true,(128723/500000)⟩⟩, .regular ⟨.polynomial 51,[357, 350, 13, 26, 3, 352, 54],⟨areaIndex (1,4,9),true,(83233/250000)⟩⟩,
   .regular ⟨.polynomial 22,[358, 347, 340, 15, 356, 3, 319],⟨areaIndex (2,4,7),true,(122539/500000)⟩⟩, .regular ⟨.polynomial 28,[15, 348, 10, 339, 9, 338, 326],⟨areaIndex (7,8,9),true,(26227/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(26227/250000)⟩, ⟨areaIndex (2,4,7),true,(122539/500000)⟩, ⟨areaIndex (1,4,9),true,(83233/250000)⟩,
   ⟨areaIndex (1,5,7),true,(128723/500000)⟩, ⟨areaIndex (1,7,9),true,(40943/200000)⟩, ⟨areaIndex (2,5,7),true,(26383/200000)⟩,
   ⟨areaIndex (1,5,9),true,(75519/250000)⟩, ⟨areaIndex (2,4,8),true,(127329/500000)⟩, ⟨areaIndex (1,5,8),true,(282287/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10727/62500)⟩, ⟨areaIndex (2,4,9),true,(122787/1000000)⟩, ⟨areaIndex (2,5,9),true,(69013/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[368, 9, 342],⟨areaIndex (0,4,5),true,(5588/15625)⟩⟩, .regular ⟨.polynomial 34,[6, 350, 340],⟨areaIndex (2,5,8),true,(63583/200000)⟩⟩,
   .regular ⟨.polynomial 36,[341, 340, 2],⟨areaIndex (5,8,9),true,(72727/250000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (0,2,5),true,(5588/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[333, 347, 7, 363, 366, 14, 15],⟨areaIndex (2,7,9),true,(106851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[334, 347, 13, 363, 7, 21],⟨areaIndex (4,8,9),true,(265887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[335, 348, 14, 364, 12, 330],⟨areaIndex (5,8,9),false,(2147/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[334, 350, 12, 8, 383, 22, 381],⟨areaIndex (0,1,7),true,(31721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[335, 350, 6, 15, 4, 7],⟨areaIndex (0,5,8),true,(171687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[333, 6, 3, 351, 333],⟨areaIndex (4,8,9),false,(216803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[3, 10, 348, 349, 22, 23, 372],⟨areaIndex (1,2,7),true,(185851/1000000)⟩⟩, .regular ⟨.polynomial 1,[351, 11],⟨areaIndex (4,5,9),true,(352379/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(352379/500000)⟩, ⟨areaIndex (1,2,7),true,(185851/1000000)⟩, ⟨areaIndex (4,8,9),false,(216803/500000)⟩,
   ⟨areaIndex (0,5,8),true,(171687/1000000)⟩, ⟨areaIndex (0,1,7),true,(31721/250000)⟩, ⟨areaIndex (5,8,9),false,(2147/5000)⟩,
   ⟨areaIndex (4,8,9),true,(265887/1000000)⟩, ⟨areaIndex (2,7,9),true,(106851/1000000)⟩, ⟨areaIndex (0,2,5),true,(5588/15625)⟩,
   ⟨areaIndex (5,8,9),true,(72727/250000)⟩, ⟨areaIndex (2,5,8),true,(63583/200000)⟩, ⟨areaIndex (0,4,5),true,(5588/15625)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[4, 381, 371],⟨areaIndex (0,1,4),true,(78221/250000)⟩⟩, .regular ⟨.polynomial 42,[381, 4, 355],⟨areaIndex (0,4,5),true,(357687/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 370, 363],⟨areaIndex (1,2,8),true,(371851/1000000)⟩⟩, .regular ⟨.polynomial 54,[391, 13, 11, 0, 294],⟨areaIndex (1,2,5),true,(113149/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 26, 387, 368, 351],⟨areaIndex (2,5,9),true,(27611/200000)⟩⟩, .regular ⟨.polynomial 47,[372, 0, 370, 369, 74],⟨areaIndex (2,4,9),true,(122793/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 360, 4, 16, 345],⟨areaIndex (0,5,8),true,(171707/1000000)⟩⟩, .regular ⟨.polynomial 58,[3, 361, 379, 17, 346],⟨areaIndex (1,5,8),true,(5647/20000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 362, 378, 18, 341],⟨areaIndex (2,4,8),true,(50947/200000)⟩⟩, .regular ⟨.polynomial 57,[381, 392, 9, 397, 23, 17, 356],⟨areaIndex (1,5,9),true,(30243/100000)⟩⟩,
   .regular ⟨.polynomial 50,[360, 394, 17, 8, 5, 391, 353],⟨areaIndex (2,5,7),true,(131937/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 12, 6, 382, 5, 26, 350],⟨areaIndex (1,7,9),true,(102477/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(102477/500000)⟩, ⟨areaIndex (2,5,7),true,(131937/1000000)⟩, ⟨areaIndex (1,5,9),true,(30243/100000)⟩,
   ⟨areaIndex (2,4,8),true,(50947/200000)⟩, ⟨areaIndex (1,5,8),true,(5647/20000)⟩, ⟨areaIndex (0,5,8),true,(171707/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(122793/1000000)⟩, ⟨areaIndex (2,5,9),true,(27611/200000)⟩, ⟨areaIndex (1,2,5),true,(113149/500000)⟩,
   ⟨areaIndex (1,2,8),true,(371851/1000000)⟩, ⟨areaIndex (0,4,5),true,(357687/1000000)⟩, ⟨areaIndex (0,1,4),true,(78221/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[366, 0, 21, 383, 12, 380, 14],⟨areaIndex (1,5,7),true,(257509/1000000)⟩⟩, .regular ⟨.polynomial 22,[385, 374, 367, 14, 383, 2, 346],⟨areaIndex (2,4,7),true,(12257/50000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 375, 9, 366, 8, 365, 353],⟨areaIndex (7,8,9),true,(104913/1000000)⟩⟩, .regular ⟨.polynomial 29,[395, 8, 369],⟨areaIndex (0,4,5),true,(357707/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 377, 367],⟨areaIndex (2,5,8),true,(317937/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (0,2,5),true,(357707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[359, 373, 5, 389, 392, 12, 13],⟨areaIndex (2,7,9),true,(53429/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[360, 373, 11, 389, 9, 355],⟨areaIndex (5,8,9),false,(429361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[359, 375, 9, 6, 408, 19, 406],⟨areaIndex (0,1,7),true,(31723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[360, 375, 4, 12, 3, 5],⟨areaIndex (0,5,8),true,(42933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[2, 7, 372, 373, 18, 19, 396],⟨areaIndex (1,2,7),true,(18597/100000)⟩⟩, .regular ⟨.polynomial 40,[2, 404, 394],⟨areaIndex (0,1,4),true,(78223/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(78223/250000)⟩, ⟨areaIndex (1,2,7),true,(18597/100000)⟩, ⟨areaIndex (0,5,8),true,(42933/250000)⟩,
   ⟨areaIndex (0,1,7),true,(31723/250000)⟩, ⟨areaIndex (5,8,9),false,(429361/1000000)⟩, ⟨areaIndex (2,7,9),true,(53429/500000)⟩,
   ⟨areaIndex (0,2,5),true,(357707/1000000)⟩, ⟨areaIndex (2,5,8),true,(317937/1000000)⟩, ⟨areaIndex (0,4,5),true,(357707/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(104913/1000000)⟩, ⟨areaIndex (2,4,7),true,(12257/50000)⟩, ⟨areaIndex (1,5,7),true,(257509/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 42,[404, 2, 378],⟨areaIndex (0,4,5),true,(89433/250000)⟩⟩, .regular ⟨.polynomial 43,[2, 393, 386],⟨areaIndex (1,2,8),true,(37197/100000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 20, 409, 390, 373],⟨areaIndex (2,5,9),true,(34517/250000)⟩⟩, .regular ⟨.polynomial 59,[1, 381, 397, 10, 360],⟨areaIndex (2,4,8),true,(254771/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[378, 412, 9, 3, 1, 409, 371],⟨areaIndex (2,5,7),true,(65973/500000)⟩⟩, .regular ⟨.polynomial 34,[0, 390, 380],⟨areaIndex (2,5,8),true,(158973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[369, 384, 0, 2, 418, 6, 416],⟨areaIndex (0,1,8),true,(174679/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(174679/1000000)⟩, ⟨areaIndex (2,5,8),true,(158973/500000)⟩, ⟨areaIndex (2,5,7),true,(65973/500000)⟩,
   ⟨areaIndex (2,4,8),true,(254771/1000000)⟩, ⟨areaIndex (2,5,9),true,(34517/250000)⟩, ⟨areaIndex (1,2,8),true,(37197/100000)⟩,
   ⟨areaIndex (0,4,5),true,(89433/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(174679/1000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(749813/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(312437/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmpmStage0
