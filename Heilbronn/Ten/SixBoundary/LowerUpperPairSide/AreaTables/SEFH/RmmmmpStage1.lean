module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30169/100000),(7689/10000)), ((16513/125000),(201211/500000)), ((60079/100000),(881213/1000000)), ((207109/250000),(907/1000)), ((367911/1000000),(175953/250000)), ((207109/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((561663/1000000),(426507/500000)), ((76413/250000),(567361/1000000)), ((349643/1000000),(595839/1000000)), ((16553/31250),(379093/500000)), ((757941/1000000),(1)), ((124087/1000000),(198427/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(366433248561/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(805424487/1000000000)⟩, ⟨areaIndex (3,4,9),false,(517382182257/1000000000000)⟩,
   ⟨areaIndex (3,4,5),false,(42891/250000)⟩, ⟨areaIndex (2,3,4),false,(610431253/1000000000)⟩, ⟨areaIndex (1,4,5),false,(175953/250000)⟩,
   ⟨areaIndex (1,3,9),false,(84935882631/125000000000)⟩, ⟨areaIndex (1,3,5),false,(123464291/125000000)⟩, ⟨areaIndex (1,2,3),false,(679441863/1000000000)⟩,
   ⟨areaIndex (0,4,9),false,(205827280659/250000000000)⟩, ⟨areaIndex (0,4,7),false,(297105271479/500000000000)⟩, ⟨areaIndex (0,3,9),false,(782913/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(2905246167/5000000000)⟩, ⟨areaIndex (0,2,3),false,(8905955153/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(294907524003/1000000000000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(367911/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(207109/250000)⟩,
   ⟨areaIndex (1,5,9),true,(172230038499/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(207109/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(385043457003/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(334758907/2500000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(4912245807/31250000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (366433248561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (805424487/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (517382182257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (42891/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (610431253/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (175953/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (84935882631/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123464291/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (679441863/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (205827280659/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (297105271479/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (782913/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (2905246167/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8905955153/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (294907524003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (367911/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (207109/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (172230038499/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (207109/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (385043457003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (334758907/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (4912245807/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 5 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 3 0 4 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 3 4 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 0 2 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 0 2 3 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 0 2 3 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 9 1 2 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 2 3 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,4,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,3,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,3,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 3 2 4 7 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 3 2 5 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 4 3 5 7 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 5 7 0 3 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 8 2 3 4 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 8 9 0 2 3 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,5,7,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 15],⟨areaIndex (0,7,8),false,(183063/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 46, 23],⟨areaIndex (0,7,9),false,(410913/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 45, 51, 48, 16],⟨areaIndex (0,5,9),true,(96013/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 0, 46, 45, 12],⟨areaIndex (0,3,5),true,(94009/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 34, 48, 36, 17],⟨areaIndex (3,5,8),true,(115959/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 34, 48, 36, 18],⟨areaIndex (3,7,9),true,(20321/200000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 30, 48, 41, 11],⟨areaIndex (0,3,5),true,(30439/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 30, 0, 40, 14],⟨areaIndex (0,5,9),true,(53903/500000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 25, 49, 2, 6],⟨areaIndex (3,4,7),true,(33033/250000)⟩⟩, .regular ⟨.polynomial 9,[49, 25, 47, 27, 8],⟨areaIndex (4,5,8),true,(23623/250000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 25, 31, 26, 10],⟨areaIndex (3,7,8),true,(100239/1000000)⟩⟩, .regular ⟨.polynomial 11,[60, 40, 54, 47, 17],⟨areaIndex (0,2,9),true,(233/2000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(233/2000)⟩, ⟨areaIndex (3,7,8),true,(100239/1000000)⟩, ⟨areaIndex (4,5,8),true,(23623/250000)⟩,
   ⟨areaIndex (3,4,7),true,(33033/250000)⟩, ⟨areaIndex (0,5,9),true,(53903/500000)⟩, ⟨areaIndex (0,3,5),true,(30439/250000)⟩,
   ⟨areaIndex (3,7,9),true,(20321/200000)⟩, ⟨areaIndex (3,5,8),true,(115959/1000000)⟩, ⟨areaIndex (0,3,5),true,(94009/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(96013/1000000)⟩, ⟨areaIndex (0,7,9),false,(410913/1000000)⟩, ⟨areaIndex (0,7,8),false,(183063/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 29, 51, 38, 10],⟨areaIndex (2,4,9),true,(113511/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 36, 46, 42, 19],⟨areaIndex (2,5,9),true,(142131/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 31, 8, 33, 16],⟨areaIndex (5,7,9),true,(91331/500000)⟩⟩, .regular ⟨.polynomial 15,[42, 58, 40, 62, 2, 59, 28],⟨areaIndex (4,8,9),true,(49153/500000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 59, 31, 9, 1, 60, 28],⟨areaIndex (5,8,9),true,(79901/500000)⟩⟩, .regular ⟨.polynomial 17,[58, 46, 34, 65, 56, 48, 21],⟨areaIndex (0,7,9),true,(206899/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 47, 35, 50, 37, 49, 22],⟨areaIndex (5,7,9),true,(13353/62500)⟩⟩, .regular ⟨.polynomial 19,[51, 36, 5, 10, 48, 39, 20],⟨areaIndex (2,4,7),true,(151189/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 37, 51, 59, 65, 7, 22],⟨areaIndex (0,2,7),true,(25517/100000)⟩⟩, .regular ⟨.polynomial 21,[69, 4, 50, 59, 9, 16, 32],⟨areaIndex (2,5,8),true,(42489/250000)⟩⟩,
   .regular ⟨.polynomial 22,[70, 5, 52, 14, 66, 8, 23],⟨areaIndex (0,2,8),true,(3829/20000)⟩⟩, .regular ⟨.polynomial 23,[60, 4, 54, 56, 57, 9, 24],⟨areaIndex (1,2,7),true,(130193/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(130193/1000000)⟩, ⟨areaIndex (0,2,8),true,(3829/20000)⟩, ⟨areaIndex (2,5,8),true,(42489/250000)⟩,
   ⟨areaIndex (0,2,7),true,(25517/100000)⟩, ⟨areaIndex (2,4,7),true,(151189/1000000)⟩, ⟨areaIndex (5,7,9),true,(13353/62500)⟩,
   ⟨areaIndex (0,7,9),true,(206899/1000000)⟩, ⟨areaIndex (5,8,9),true,(79901/500000)⟩, ⟨areaIndex (4,8,9),true,(49153/500000)⟩,
   ⟨areaIndex (5,7,9),true,(91331/500000)⟩, ⟨areaIndex (2,5,9),true,(142131/1000000)⟩, ⟨areaIndex (2,4,9),true,(113511/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 39, 16, 13, 67, 40, 25],⟨areaIndex (0,7,8),true,(107609/1000000)⟩⟩, .regular ⟨.polynomial 25,[57, 40, 11, 14, 54, 41, 26],⟨areaIndex (2,7,8),true,(31021/250000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 1, 15],⟨areaIndex (0,3,7),true,(18803/62500)⟩⟩, .regular ⟨.polynomial 27,[38, 9, 21],⟨areaIndex (0,3,7),false,(474409/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 62, 59],⟨areaIndex (1,2,3),true,(316193/1000000)⟩⟩, .regular ⟨.polynomial 29,[60, 9, 20],⟨areaIndex (2,3,4),true,(376321/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 4, 19],⟨areaIndex (2,3,8),true,(317323/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 25, 48],⟨areaIndex (3,4,9),true,(326737/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 21, 48],⟨areaIndex (3,5,7),true,(154599/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 27, 48],⟨areaIndex (3,8,9),true,(73711/250000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 52, 50],⟨areaIndex (4,5,7),true,(70123/250000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (1,2,5),true,(316193/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(316193/1000000)⟩, ⟨areaIndex (4,5,7),true,(70123/250000)⟩, ⟨areaIndex (3,8,9),true,(73711/250000)⟩,
   ⟨areaIndex (3,5,7),true,(154599/500000)⟩, ⟨areaIndex (3,4,9),true,(326737/1000000)⟩, ⟨areaIndex (2,3,8),true,(317323/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(376321/1000000)⟩, ⟨areaIndex (1,2,3),true,(316193/1000000)⟩, ⟨areaIndex (0,3,7),false,(474409/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(18803/62500)⟩, ⟨areaIndex (2,7,8),true,(31021/250000)⟩, ⟨areaIndex (0,7,8),true,(107609/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(623679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[51, 69, 11, 17, 81, 67],⟨areaIndex (3,7,9),true,(51943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[52, 8, 83, 16, 32, 71],⟨areaIndex (3,5,8),true,(129891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[12, 29, 15, 84, 82, 64, 5],⟨areaIndex (4,5,8),true,(64877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[52, 2, 23, 14, 88, 9],⟨areaIndex (3,4,7),true,(71661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, true⟩,[53, 3, 24, 15, 34, 43],⟨areaIndex (5,7,9),false,(374749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[53, 61, 18, 83, 31, 30, 69],⟨areaIndex (2,8,9),true,(12549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[48, 2, 24, 75, 6, 47],⟨areaIndex (4,5,7),false,(416683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[7, 4, 23, 72, 7],⟨areaIndex (2,5,8),false,(16037/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 5, 24, 73, 72, 63, 27],⟨areaIndex (7,8,9),true,(11099/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,3, false⟩,[49, 64, 8, 5, 94, 58],⟨areaIndex (0,3,7),false,(91619/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(91619/200000)⟩, ⟨areaIndex (7,8,9),true,(11099/100000)⟩, ⟨areaIndex (2,5,8),false,(16037/40000)⟩,
   ⟨areaIndex (4,5,7),false,(416683/1000000)⟩, ⟨areaIndex (2,8,9),true,(12549/125000)⟩, ⟨areaIndex (5,7,9),false,(374749/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(71661/500000)⟩, ⟨areaIndex (4,5,8),true,(64877/500000)⟩, ⟨areaIndex (3,5,8),true,(129891/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51943/500000)⟩, ⟨areaIndex (2,4,5),false,(623679/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[50, 65, 9, 6, 80, 76, 34],⟨areaIndex (2,5,7),true,(310829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[51, 66, 10, 7, 18, 76, 5],⟨areaIndex (2,7,8),true,(135369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[52, 67, 11, 8, 74, 51],⟨areaIndex (3,5,7),false,(480253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[0, 67, 40, 11, 94, 43, 33],⟨areaIndex (0,8,9),true,(124061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 68, 41, 12, 84, 3],⟨areaIndex (2,5,8),true,(61123/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 69, 42, 13, 76, 34],⟨areaIndex (5,8,9),true,(7687/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[55, 0, 20, 14, 55],⟨areaIndex (3,8,9),false,(483359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 8, 16, 44, 87, 2, 41],⟨areaIndex (2,5,7),true,(321721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[11, 72, 74, 15, 43, 42, 82],⟨areaIndex (2,8,9),true,(108543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[12, 73, 75, 16, 15, 24],⟨areaIndex (3,7,8),true,(50499/500000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 8],⟨areaIndex (0,2,3),true,(187457/250000)⟩⟩, .regular ⟨.polynomial 0,[34, 12],⟨areaIndex (0,3,9),true,(725449/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(725449/1000000)⟩, ⟨areaIndex (0,2,3),true,(187457/250000)⟩, ⟨areaIndex (3,7,8),true,(50499/500000)⟩,
   ⟨areaIndex (2,8,9),true,(108543/1000000)⟩, ⟨areaIndex (2,5,7),true,(321721/1000000)⟩, ⟨areaIndex (3,8,9),false,(483359/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(7687/40000)⟩, ⟨areaIndex (2,5,8),true,(61123/250000)⟩, ⟨areaIndex (0,8,9),true,(124061/500000)⟩,
   ⟨areaIndex (3,5,7),false,(480253/1000000)⟩, ⟨areaIndex (2,7,8),true,(135369/1000000)⟩, ⟨areaIndex (2,5,7),true,(310829/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[76, 13],⟨areaIndex (3,5,9),true,(17771/25000)⟩⟩, .regular ⟨.polynomial 40,[105, 36, 3],⟨areaIndex (0,3,7),true,(301607/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[73, 106, 10],⟨areaIndex (3,8,9),false,(441791/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 24, 80],⟨areaIndex (3,4,9),true,(21263/62500)⟩⟩,
   .regular ⟨.polynomial 43,[24, 6, 80],⟨areaIndex (3,5,7),true,(323889/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 26, 18],⟨areaIndex (3,8,9),true,(157937/500000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 84, 82],⟨areaIndex (4,5,7),true,(157877/500000)⟩⟩, .regular ⟨.polynomial 46,[26, 51, 13],⟨areaIndex (4,5,9),true,(84047/200000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 97, 104, 100, 76],⟨areaIndex (2,5,9),true,(156673/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 98, 9, 100, 82],⟨areaIndex (3,7,9),true,(107249/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[63, 6, 10, 94, 71],⟨areaIndex (0,3,4),true,(67597/500000)⟩⟩, .regular ⟨.polynomial 49,[64, 5, 115, 10, 82],⟨areaIndex (3,5,8),true,(66781/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(66781/500000)⟩, ⟨areaIndex (0,3,4),true,(67597/500000)⟩, ⟨areaIndex (3,7,9),true,(107249/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(156673/1000000)⟩, ⟨areaIndex (4,5,9),true,(84047/200000)⟩, ⟨areaIndex (4,5,7),true,(157877/500000)⟩,
   ⟨areaIndex (3,8,9),true,(157937/500000)⟩, ⟨areaIndex (3,5,7),true,(323889/1000000)⟩, ⟨areaIndex (3,4,9),true,(21263/62500)⟩,
   ⟨areaIndex (3,8,9),false,(441791/1000000)⟩, ⟨areaIndex (0,3,7),true,(301607/1000000)⟩, ⟨areaIndex (3,5,9),true,(17771/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[122, 104, 65, 36, 79],⟨areaIndex (0,2,5),true,(5849/50000)⟩⟩, .regular ⟨.polynomial 51,[0, 97, 115, 105, 35],⟨areaIndex (0,3,5),true,(5639/40000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 13, 0, 5, 37],⟨areaIndex (0,5,9),true,(1813/15625)⟩⟩, .regular ⟨.polynomial 53,[2, 8, 117, 19, 37],⟨areaIndex (0,5,7),true,(107197/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 93, 6, 9, 33],⟨areaIndex (3,4,7),true,(170743/1000000)⟩⟩, .regular ⟨.polynomial 55,[17, 30, 25, 7, 14],⟨areaIndex (0,7,9),true,(121243/500000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 95, 104, 10, 35],⟨areaIndex (2,4,9),true,(143169/1000000)⟩⟩, .regular ⟨.polynomial 57,[96, 20, 105, 8, 0, 17, 90],⟨areaIndex (2,4,7),true,(160283/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 124, 96, 21, 30, 6, 32],⟨areaIndex (2,5,8),true,(129599/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 110, 98, 113, 13, 112, 85],⟨areaIndex (5,7,9),true,(119171/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 111, 99, 114, 14, 113, 39],⟨areaIndex (2,3,4),true,(388237/1000000)⟩⟩, .regular ⟨.polynomial 59,[18, 110, 99, 0, 11, 3, 45],⟨areaIndex (3,7,8),true,(140513/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(140513/1000000)⟩, ⟨areaIndex (2,3,4),true,(388237/1000000)⟩, ⟨areaIndex (5,7,9),true,(119171/500000)⟩,
   ⟨areaIndex (2,5,8),true,(129599/500000)⟩, ⟨areaIndex (2,4,7),true,(160283/1000000)⟩, ⟨areaIndex (2,4,9),true,(143169/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(121243/500000)⟩, ⟨areaIndex (3,4,7),true,(170743/1000000)⟩, ⟨areaIndex (0,5,7),true,(107197/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(1813/15625)⟩, ⟨areaIndex (0,3,5),true,(5639/40000)⟩, ⟨areaIndex (0,2,5),true,(5849/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[116, 101, 15, 7, 113, 17, 85],⟨areaIndex (2,4,7),true,(165329/1000000)⟩⟩, .regular ⟨.polynomial 60,[129, 3, 19, 9, 25, 101, 34],⟨areaIndex (0,8,9),true,(128571/500000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 102, 1, 14, 117, 45, 40],⟨areaIndex (3,4,7),true,(175231/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 40, 12, 3, 27, 103, 88],⟨areaIndex (0,7,8),true,(24687/200000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 41, 119, 2, 26, 31, 25],⟨areaIndex (0,2,7),true,(4947/15625)⟩⟩, .regular ⟨.polynomial 26,[133, 1, 5],⟨areaIndex (0,3,7),true,(89237/250000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 12, 20],⟨areaIndex (0,3,7),false,(216589/500000)⟩⟩, .regular ⟨.polynomial 29,[122, 6, 4],⟨areaIndex (2,3,4),true,(10839/25000)⟩⟩,
   .regular ⟨.polynomial 63,[119, 11, 51],⟨areaIndex (2,4,5),true,(15061/31250)⟩⟩, .regular ⟨.polynomial 31,[6, 23, 110],⟨areaIndex (3,4,9),true,(9387/25000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 10, 110],⟨areaIndex (3,5,7),true,(14683/40000)⟩⟩, .regular ⟨.polynomial 64,[0, 25, 13],⟨areaIndex (3,5,9),true,(356333/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(356333/500000)⟩, ⟨areaIndex (3,5,7),true,(14683/40000)⟩, ⟨areaIndex (3,4,9),true,(9387/25000)⟩,
   ⟨areaIndex (2,4,5),true,(15061/31250)⟩, ⟨areaIndex (2,3,4),true,(10839/25000)⟩, ⟨areaIndex (0,3,7),false,(216589/500000)⟩,
   ⟨areaIndex (0,3,7),true,(89237/250000)⟩, ⟨areaIndex (0,2,7),true,(4947/15625)⟩, ⟨areaIndex (0,7,8),true,(24687/200000)⟩,
   ⟨areaIndex (3,4,7),true,(175231/1000000)⟩, ⟨areaIndex (0,8,9),true,(128571/500000)⟩, ⟨areaIndex (2,4,7),true,(165329/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[12, 26, 49],⟨areaIndex (3,8,9),true,(11211/31250)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,5),false,(14161/25000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,4),false,(16189/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[112, 130, 9, 10, 39, 128],⟨areaIndex (3,7,9),true,(28257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[9, 16, 12, 144, 40, 22],⟨areaIndex (0,8,9),true,(129389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[10, 17, 13, 145, 143, 125, 34],⟨areaIndex (4,5,8),true,(140823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[113, 2, 24, 12, 31, 8],⟨areaIndex (3,4,7),true,(190707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, true⟩,[114, 3, 25, 13, 28, 104],⟨areaIndex (5,7,9),false,(9537/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[115, 7, 3, 148, 30, 8],⟨areaIndex (3,5,8),true,(74627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 2, 20, 136, 68, 129],⟨areaIndex (3,5,7),false,(219011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 4, 25, 133, 132, 123, 24],⟨areaIndex (7,8,9),true,(58431/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,7,9, false⟩,[1, 123, 23, 2, 7, 3],⟨areaIndex (7,8,9),false,(281/2500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(281/2500)⟩, ⟨areaIndex (7,8,9),true,(58431/500000)⟩, ⟨areaIndex (3,5,7),false,(219011/500000)⟩,
   ⟨areaIndex (3,5,8),true,(74627/500000)⟩, ⟨areaIndex (5,7,9),false,(9537/31250)⟩, ⟨areaIndex (3,4,7),true,(190707/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(140823/1000000)⟩, ⟨areaIndex (0,8,9),true,(129389/500000)⟩, ⟨areaIndex (3,7,9),true,(28257/250000)⟩,
   ⟨areaIndex (2,3,4),false,(16189/31250)⟩, ⟨areaIndex (2,4,5),false,(14161/25000)⟩, ⟨areaIndex (3,8,9),true,(11211/31250)⟩] ++ state7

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (7,8,9)) (low := (58431/500000))
    (high := (281/2500)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmmmpStage1
