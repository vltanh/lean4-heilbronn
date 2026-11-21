module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmmmpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((296167/1000000),(7689/10000)), ((132133/1000000),(201211/500000)), ((630391/1000000),(881203/1000000)), ((709087/1000000),(907/1000)), ((630391/1000000),(881203/1000000)), ((709087/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((195553/500000),(717249/1000000)), ((40873/250000),(501659/1000000)), ((102639/250000),(677861/1000000)), ((471241/1000000),(153907/200000)), ((391743/500000),(1)), ((15519/125000),(20621/40000))]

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
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(533929381851/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881203/1000000)⟩, ⟨areaIndex (2,3,5),false,(941373637/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881203/1000000)⟩, ⟨areaIndex (1,2,8),false,(11528711649/20000000000)⟩, ⟨areaIndex (1,2,4),false,(74907/100000)⟩,
   ⟨areaIndex (1,2,3),false,(67940649/100000000)⟩, ⟨areaIndex (0,2,4),false,(881203/1000000)⟩, ⟨areaIndex (0,2,3),false,(8905941343/10000000000)⟩,
   ⟨areaIndex (0,1,4),false,(7705567109/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(131119624769/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(709087/1000000)⟩, ⟨areaIndex (2,3,4),true,(118797/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(709087/1000000)⟩, ⟨areaIndex (1,3,4),true,(163323633/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(161649854303/1000000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1094058657/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(72363095847/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(8768183959/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (533929381851/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881203/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941373637/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881203/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (11528711649/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (74907/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (67940649/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881203/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8905941343/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7705567109/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (131119624769/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (709087/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118797/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (709087/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (163323633/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (161649854303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1094058657/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (72363095847/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (8768183959/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 2 1 3 4 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 3 1 2 4 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 0 2 3 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 1 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 8 0 2 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 0 1 3 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,3,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,1,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 8 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 1 3 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 8 9 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,3,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[58, 44, 56, 52, 9],⟨areaIndex (0,2,5),true,(11873/125000)⟩⟩, .regular ⟨.polynomial 1,[53, 26, 50, 29, 9],⟨areaIndex (2,4,9),true,(54843/500000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 23, 28, 25, 2],⟨areaIndex (2,3,7),true,(146347/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 18, 37, 25, 5],⟨areaIndex (1,5,8),true,(1809/8000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 54, 21, 62, 35, 57, 11],⟨areaIndex (1,3,8),true,(8423/62500)⟩⟩, .regular ⟨.polynomial 5,[45, 51, 36, 58, 42, 53, 15],⟨areaIndex (2,4,8),true,(18347/125000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 1, 27, 63, 56, 39, 12],⟨areaIndex (0,7,8),true,(104647/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 2, 28, 41, 29, 40, 13],⟨areaIndex (5,7,8),true,(153701/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 39, 54, 48, 58, 43, 17],⟨areaIndex (2,3,8),true,(22071/125000)⟩⟩, .regular ⟨.polynomial 9,[52, 7, 20, 61, 51, 3, 10],⟨areaIndex (0,8,9),true,(100309/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 32, 27, 9, 56, 34, 12],⟨areaIndex (0,4,8),true,(11037/100000)⟩⟩, .regular ⟨.polynomial 11,[46, 34, 29, 50, 44, 35, 13],⟨areaIndex (1,4,7),true,(50333/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(50333/500000)⟩, ⟨areaIndex (0,4,8),true,(11037/100000)⟩, ⟨areaIndex (0,8,9),true,(100309/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(22071/125000)⟩, ⟨areaIndex (5,7,8),true,(153701/1000000)⟩, ⟨areaIndex (0,7,8),true,(104647/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(18347/125000)⟩, ⟨areaIndex (1,3,8),true,(8423/62500)⟩, ⟨areaIndex (1,5,8),true,(1809/8000)⟩,
   ⟨areaIndex (2,3,7),true,(146347/1000000)⟩, ⟨areaIndex (2,4,9),true,(54843/500000)⟩, ⟨areaIndex (0,2,5),true,(11873/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 34, 29, 51, 43, 39, 13],⟨areaIndex (1,3,8),true,(28721/200000)⟩⟩, .regular ⟨.polynomial 13,[37, 59, 57, 4, 12, 30, 20],⟨areaIndex (3,5,8),true,(101901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 3, 59, 45, 68, 31, 24],⟨areaIndex (4,8,9),true,(10029/100000)⟩⟩, .regular ⟨.polynomial 15,[43, 7, 34, 36, 42, 27, 16],⟨areaIndex (3,7,8),true,(105371/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 57, 63, 45, 72, 30, 26],⟨areaIndex (5,7,9),true,(20193/200000)⟩⟩, .regular ⟨.polynomial 17,[72, 63, 4],⟨areaIndex (0,1,3),true,(381331/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 11, 39],⟨areaIndex (0,2,8),true,(290647/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 12, 31],⟨areaIndex (0,4,7),true,(308017/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 53, 17],⟨areaIndex (1,2,3),true,(332347/1000000)⟩⟩, .regular ⟨.polynomial 21,[44, 42, 13],⟨areaIndex (2,5,8),true,(339701/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 42, 5],⟨areaIndex (2,5,9),true,(57393/200000)⟩⟩, .regular ⟨.polynomial 23,[9, 7, 15],⟨areaIndex (3,5,7),true,(360973/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(360973/1000000)⟩, ⟨areaIndex (2,5,9),true,(57393/200000)⟩, ⟨areaIndex (2,5,8),true,(339701/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(332347/1000000)⟩, ⟨areaIndex (0,4,7),true,(308017/1000000)⟩, ⟨areaIndex (0,2,8),true,(290647/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(381331/1000000)⟩, ⟨areaIndex (5,7,9),true,(20193/200000)⟩, ⟨areaIndex (3,7,8),true,(105371/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(10029/100000)⟩, ⟨areaIndex (3,5,8),true,(101901/1000000)⟩, ⟨areaIndex (1,3,8),true,(28721/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[10, 37, 35],⟨areaIndex (3,5,9),true,(287901/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (4,5,9),false,(142607/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(332347/1000000)⟩⟩, .regular ⟨.polynomial 27,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[37, 59, 17, 83, 81, 7, 56],⟨areaIndex (2,3,8),true,(218807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[37, 0, 75, 10, 37],⟨areaIndex (0,2,8),false,(144697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[38, 1, 76, 11, 74, 54, 49],⟨areaIndex (4,5,8),true,(155759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[1, 52, 24, 82, 84, 2],⟨areaIndex (2,3,7),true,(14667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[38, 0, 65, 70, 63, 26, 49],⟨areaIndex (4,7,8),true,(100361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[37, 54, 63, 71, 89, 32, 76],⟨areaIndex (0,5,7),true,(2333/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[38, 55, 64, 72, 69, 62, 51],⟨areaIndex (3,4,7),true,(108507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[38, 4, 31, 66, 14, 63, 62],⟨areaIndex (2,3,8),true,(218841/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(218841/1000000)⟩, ⟨areaIndex (3,4,7),true,(108507/1000000)⟩, ⟨areaIndex (0,5,7),true,(2333/25000)⟩,
   ⟨areaIndex (4,7,8),true,(100361/1000000)⟩, ⟨areaIndex (2,3,7),true,(14667/100000)⟩, ⟨areaIndex (4,5,8),true,(155759/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(144697/250000)⟩, ⟨areaIndex (2,3,8),true,(218807/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(332347/1000000)⟩, ⟨areaIndex (4,5,9),false,(142607/200000)⟩, ⟨areaIndex (3,5,9),true,(287901/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[39, 5, 32, 67, 69, 1, 12],⟨areaIndex (3,7,8),true,(6263/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[40, 6, 33, 68, 69, 53, 12],⟨areaIndex (3,8,9),true,(73223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 14, 61, 6, 96, 20, 94],⟨areaIndex (0,1,7),true,(30641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 25, 17, 3, 97, 21, 95],⟨areaIndex (0,1,8),true,(200989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[12, 26, 18, 4, 13, 74],⟨areaIndex (1,5,8),true,(60583/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[42, 10, 19, 35, 42],⟨areaIndex (4,5,8),false,(197363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[42, 34, 63, 65, 15, 79],⟨areaIndex (1,2,7),true,(26621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[43, 35, 64, 66, 70, 7],⟨areaIndex (2,3,7),true,(80813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[44, 36, 65, 67, 68, 38],⟨areaIndex (2,4,7),true,(73223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[45, 37, 66, 68, 70, 20, 7],⟨areaIndex (3,7,9),true,(136257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[46, 38, 67, 69, 47, 4],⟨areaIndex (4,5,7),false,(642981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 39, 14, 16, 75, 74, 3],⟨areaIndex (2,3,8),true,(55327/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(55327/250000)⟩, ⟨areaIndex (4,5,7),false,(642981/1000000)⟩, ⟨areaIndex (3,7,9),true,(136257/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(73223/500000)⟩, ⟨areaIndex (2,3,7),true,(80813/500000)⟩, ⟨areaIndex (1,2,7),true,(26621/250000)⟩,
   ⟨areaIndex (4,5,8),false,(197363/500000)⟩, ⟨areaIndex (1,5,8),true,(60583/200000)⟩, ⟨areaIndex (0,1,8),true,(200989/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30641/250000)⟩, ⟨areaIndex (3,8,9),true,(73223/500000)⟩, ⟨areaIndex (3,7,8),true,(6263/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 59, 33, 17, 28, 14, 89],⟨areaIndex (0,7,8),true,(121089/1000000)⟩⟩, .regular ⟨.polynomial 28,[70, 12],⟨areaIndex (0,2,3),true,(72511/100000)⟩⟩,
   .regular ⟨.polynomial 29,[71, 13],⟨areaIndex (2,3,5),true,(72511/100000)⟩⟩, .regular ⟨.polynomial 30,[72, 18],⟨areaIndex (2,4,5),true,(700211/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 98, 39],⟨areaIndex (0,1,3),true,(218797/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 94, 82],⟨areaIndex (0,1,9),true,(77141/250000)⟩⟩,
   .regular ⟨.polynomial 33,[105, 5, 75],⟨areaIndex (0,2,8),true,(307089/1000000)⟩⟩, .regular ⟨.polynomial 34,[101, 45, 17],⟨areaIndex (0,3,9),true,(67951/200000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 44, 11],⟨areaIndex (1,2,4),true,(88399/250000)⟩⟩, .regular ⟨.polynomial 36,[14, 87, 78],⟨areaIndex (1,2,8),true,(73121/250000)⟩⟩,
   .regular ⟨.polynomial 37,[91, 87, 12],⟨areaIndex (1,3,9),true,(322257/1000000)⟩⟩, .regular ⟨.polynomial 38,[32, 80, 1, 82, 59],⟨areaIndex (1,2,7),true,(108833/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(108833/1000000)⟩, ⟨areaIndex (1,3,9),true,(322257/1000000)⟩, ⟨areaIndex (1,2,8),true,(73121/250000)⟩,
   ⟨areaIndex (1,2,4),true,(88399/250000)⟩, ⟨areaIndex (0,3,9),true,(67951/200000)⟩, ⟨areaIndex (0,2,8),true,(307089/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(77141/250000)⟩, ⟨areaIndex (0,1,3),true,(218797/500000)⟩, ⟨areaIndex (2,4,5),true,(700211/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(72511/100000)⟩, ⟨areaIndex (0,2,3),true,(72511/100000)⟩, ⟨areaIndex (0,7,8),true,(121089/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[9, 81, 12, 83, 60],⟨areaIndex (2,3,7),true,(164847/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 82, 55, 84, 61],⟨areaIndex (2,4,7),true,(18441/125000)⟩⟩,
   .regular ⟨.polynomial 40,[118, 10, 106, 35, 65],⟨areaIndex (0,2,5),true,(108973/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 109, 94, 13, 5, 111, 73],⟨areaIndex (2,4,8),true,(160489/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[115, 51, 85, 11, 9, 97, 70],⟨areaIndex (0,7,8),true,(15199/125000)⟩⟩, .regular ⟨.polynomial 7,[88, 52, 86, 99, 43, 98, 71],⟨areaIndex (5,7,8),true,(163219/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[94, 25, 85, 8, 15, 97, 67],⟨areaIndex (1,3,8),true,(148231/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 45, 0, 4, 113, 40, 39],⟨areaIndex (0,1,8),true,(10789/50000)⟩⟩,
   .regular ⟨.polynomial 10,[116, 46, 85, 5, 114, 16, 40],⟨areaIndex (0,4,8),true,(61973/500000)⟩⟩, .regular ⟨.polynomial 11,[104, 92, 34, 42, 102, 17, 41],⟨areaIndex (1,4,7),true,(64151/500000)⟩⟩,
   .regular ⟨.polynomial 12,[105, 48, 87, 43, 101, 19, 71],⟨areaIndex (1,3,8),true,(87281/500000)⟩⟩, .regular ⟨.polynomial 43,[104, 49, 34, 44, 0, 94, 43],⟨areaIndex (1,7,8),true,(24657/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24657/250000)⟩, ⟨areaIndex (1,3,8),true,(87281/500000)⟩, ⟨areaIndex (1,4,7),true,(64151/500000)⟩,
   ⟨areaIndex (0,4,8),true,(61973/500000)⟩, ⟨areaIndex (0,1,8),true,(10789/50000)⟩, ⟨areaIndex (1,3,8),true,(148231/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(163219/1000000)⟩, ⟨areaIndex (0,7,8),true,(15199/125000)⟩, ⟨areaIndex (2,4,8),true,(160489/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(108973/1000000)⟩, ⟨areaIndex (2,4,7),true,(18441/125000)⟩, ⟨areaIndex (2,3,7),true,(164847/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[20, 118, 116, 24, 9, 89, 79],⟨areaIndex (3,5,8),true,(21751/200000)⟩⟩, .regular ⟨.polynomial 14,[14, 4, 17, 104, 19, 90, 83],⟨areaIndex (4,8,9),true,(4863/40000)⟩⟩,
   .regular ⟨.polynomial 16,[108, 115, 121, 103, 130, 28, 84],⟨areaIndex (5,7,9),true,(26461/250000)⟩⟩, .regular ⟨.polynomial 17,[7, 121, 4],⟨areaIndex (0,1,3),true,(241671/500000)⟩⟩,
   .regular ⟨.polynomial 18,[127, 11, 97],⟨areaIndex (0,2,8),true,(38449/125000)⟩⟩, .regular ⟨.polynomial 19,[8, 12, 44],⟨areaIndex (0,4,7),true,(345899/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 111, 17],⟨areaIndex (1,2,3),true,(9167/25000)⟩⟩, .regular ⟨.polynomial 44,[19, 7, 100],⟨areaIndex (1,2,8),true,(300461/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[103, 101, 14],⟨areaIndex (2,5,8),true,(349219/1000000)⟩⟩, .regular ⟨.polynomial 22,[104, 101, 6],⟨areaIndex (2,5,9),true,(72961/250000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 45, 16],⟨areaIndex (3,5,7),true,(198617/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 45, 94],⟨areaIndex (3,5,9),true,(348201/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(348201/1000000)⟩, ⟨areaIndex (3,5,7),true,(198617/500000)⟩, ⟨areaIndex (2,5,9),true,(72961/250000)⟩,
   ⟨areaIndex (2,5,8),true,(349219/1000000)⟩, ⟨areaIndex (1,2,8),true,(300461/1000000)⟩, ⟨areaIndex (1,2,3),true,(9167/25000)⟩,
   ⟨areaIndex (0,4,7),true,(345899/1000000)⟩, ⟨areaIndex (0,2,8),true,(38449/125000)⟩, ⟨areaIndex (0,1,3),true,(241671/500000)⟩,
   ⟨areaIndex (5,7,9),true,(26461/250000)⟩, ⟨areaIndex (4,8,9),true,(4863/40000)⟩, ⟨areaIndex (3,5,8),true,(21751/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[2],⟨areaIndex (4,5,9),false,(177039/250000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (1,2,5),true,(9167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[95, 117, 17, 18, 36, 7, 114],⟨areaIndex (2,3,8),true,(115923/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[95, 0, 133, 10, 131, 35, 106],⟨areaIndex (4,5,8),true,(156407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[94, 27, 121, 28, 119, 24, 105],⟨areaIndex (4,7,8),true,(51119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[94, 27, 19, 29, 145, 26, 133],⟨areaIndex (0,5,7),true,(19147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[94, 111, 18, 30, 125, 118, 107],⟨areaIndex (3,4,7),true,(108759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[94, 3, 50, 122, 124, 0, 8],⟨areaIndex (3,7,8),true,(5221/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[95, 4, 51, 123, 33, 108, 8],⟨areaIndex (3,8,9),true,(10039/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[65, 10, 116, 32, 43, 30],⟨areaIndex (0,2,7),true,(18831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[66, 21, 13, 7, 152, 18, 150],⟨areaIndex (0,1,8),true,(243291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[67, 22, 14, 8, 9, 129],⟨areaIndex (1,5,8),true,(39623/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(39623/125000)⟩, ⟨areaIndex (0,1,8),true,(243291/1000000)⟩, ⟨areaIndex (0,2,7),true,(18831/200000)⟩,
   ⟨areaIndex (3,8,9),true,(10039/62500)⟩, ⟨areaIndex (3,7,8),true,(5221/40000)⟩, ⟨areaIndex (3,4,7),true,(108759/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19147/200000)⟩, ⟨areaIndex (4,7,8),true,(51119/500000)⟩, ⟨areaIndex (4,5,8),true,(156407/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(115923/500000)⟩, ⟨areaIndex (1,2,5),true,(9167/25000)⟩, ⟨areaIndex (4,5,9),false,(177039/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[68, 23, 15, 9, 68],⟨areaIndex (3,5,8),false,(65187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[97, 31, 118, 120, 11, 17],⟨areaIndex (1,2,7),true,(58101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[98, 32, 119, 121, 47, 11],⟨areaIndex (2,3,7),true,(83341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[99, 33, 120, 122, 47, 35],⟨areaIndex (2,4,7),true,(149917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[100, 34, 121, 123, 72, 3],⟨areaIndex (3,5,7),false,(647809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[101, 35, 122, 124, 126, 17, 8],⟨areaIndex (3,7,9),true,(149229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 36, 10, 29, 127, 20, 122],⟨areaIndex (2,8,9),true,(16633/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 114, 29, 15, 25, 13, 144],⟨areaIndex (0,7,8),true,(63341/500000)⟩⟩,
   .regular ⟨.polynomial 28,[125, 12],⟨areaIndex (0,2,3),true,(5843/8000)⟩⟩, .regular ⟨.polynomial 29,[126, 13],⟨areaIndex (2,3,5),true,(5843/8000)⟩⟩,
   .regular ⟨.polynomial 30,[127, 17],⟨areaIndex (2,4,5),true,(87761/125000)⟩⟩, .regular ⟨.polynomial 31,[12, 153, 36],⟨areaIndex (0,1,3),true,(510853/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(510853/1000000)⟩, ⟨areaIndex (2,4,5),true,(87761/125000)⟩, ⟨areaIndex (2,3,5),true,(5843/8000)⟩,
   ⟨areaIndex (0,2,3),true,(5843/8000)⟩, ⟨areaIndex (0,7,8),true,(63341/500000)⟩, ⟨areaIndex (2,8,9),true,(16633/125000)⟩,
   ⟨areaIndex (3,7,9),true,(149229/1000000)⟩, ⟨areaIndex (3,5,7),false,(647809/1000000)⟩, ⟨areaIndex (2,4,7),true,(149917/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(83341/500000)⟩, ⟨areaIndex (1,2,7),true,(58101/500000)⟩, ⟨areaIndex (3,5,8),false,(65187/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[14, 4, 129],⟨areaIndex (0,2,8),true,(313837/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 39, 9],⟨areaIndex (1,2,4),true,(394421/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 38, 131],⟨areaIndex (1,2,8),true,(30783/100000)⟩⟩, .regular ⟨.polynomial 37,[144, 140, 9],⟨areaIndex (1,3,9),true,(335229/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 135, 49, 13, 84],⟨areaIndex (0,2,7),true,(18983/200000)⟩⟩, .regular ⟨.polynomial 38,[27, 134, 2, 136, 113],⟨areaIndex (1,2,7),true,(58743/500000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 135, 27, 137, 114],⟨areaIndex (2,3,7),true,(167599/1000000)⟩⟩, .regular ⟨.polynomial 40,[171, 8, 159, 29, 118],⟨areaIndex (0,2,5),true,(22559/200000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 162, 147, 11, 5, 164, 126],⟨areaIndex (2,4,8),true,(41931/250000)⟩⟩, .regular ⟨.polynomial 6,[4, 46, 138, 9, 8, 150, 123],⟨areaIndex (0,7,8),true,(137273/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[141, 47, 139, 152, 37, 151, 124],⟨areaIndex (5,7,8),true,(4219/25000)⟩⟩, .regular ⟨.polynomial 42,[11, 38, 48, 3, 165, 33, 91],⟨areaIndex (0,1,8),true,(127999/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(127999/500000)⟩, ⟨areaIndex (5,7,8),true,(4219/25000)⟩, ⟨areaIndex (0,7,8),true,(137273/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(41931/250000)⟩, ⟨areaIndex (0,2,5),true,(22559/200000)⟩, ⟨areaIndex (2,3,7),true,(167599/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(58743/500000)⟩, ⟨areaIndex (0,2,7),true,(18983/200000)⟩, ⟨areaIndex (1,3,9),true,(335229/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(30783/100000)⟩, ⟨areaIndex (1,2,4),true,(394421/1000000)⟩, ⟨areaIndex (0,2,8),true,(313837/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[168, 39, 137, 4, 166, 13, 92],⟨areaIndex (0,4,8),true,(62839/500000)⟩⟩, .regular ⟨.polynomial 11,[156, 144, 30, 35, 154, 14, 93],⟨areaIndex (1,4,7),true,(4147/31250)⟩⟩,
   .regular ⟨.polynomial 12,[157, 41, 139, 36, 153, 16, 123],⟨areaIndex (1,3,8),true,(36101/200000)⟩⟩, .regular ⟨.polynomial 43,[156, 42, 31, 37, 0, 146, 95],⟨areaIndex (1,7,8),true,(26771/250000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 170, 168, 37, 8, 141, 131],⟨areaIndex (3,5,8),true,(110469/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 136, 172, 22, 9, 32, 97],⟨areaIndex (0,8,9),true,(27127/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 172, 3],⟨areaIndex (0,1,3),true,(529503/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 9, 148],⟨areaIndex (0,2,8),true,(81297/250000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 169, 148],⟨areaIndex (0,2,9),true,(56183/200000)⟩⟩, .regular ⟨.polynomial 48,[175, 3, 36],⟨areaIndex (0,3,9),true,(90533/250000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 163, 15],⟨areaIndex (1,2,3),true,(75617/200000)⟩⟩, .regular ⟨.polynomial 44,[17, 7, 152],⟨areaIndex (1,2,8),true,(31757/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(31757/100000)⟩, ⟨areaIndex (1,2,3),true,(75617/200000)⟩, ⟨areaIndex (0,3,9),true,(90533/250000)⟩,
   ⟨areaIndex (0,2,9),true,(56183/200000)⟩, ⟨areaIndex (0,2,8),true,(81297/250000)⟩, ⟨areaIndex (0,1,3),true,(529503/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(27127/250000)⟩, ⟨areaIndex (3,5,8),true,(110469/1000000)⟩, ⟨areaIndex (1,7,8),true,(26771/250000)⟩,
   ⟨areaIndex (1,3,8),true,(36101/200000)⟩, ⟨areaIndex (1,4,7),true,(4147/31250)⟩, ⟨areaIndex (0,4,8),true,(62839/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[155, 153, 13],⟨areaIndex (2,5,8),true,(8869/25000)⟩⟩, .regular ⟨.polynomial 23,[8, 41, 14],⟨areaIndex (3,5,7),true,(204877/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 41, 145],⟨areaIndex (3,5,9),true,(364093/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(75617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[146, 13, 182, 16, 7, 172, 161],⟨areaIndex (2,8,9),true,(6707/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[146, 168, 16, 17, 32, 6, 165],⟨areaIndex (2,3,8),true,(234899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[147, 169, 17, 18, 8, 26, 154],⟨areaIndex (3,8,9),true,(164989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[147, 1, 185, 11, 183, 32, 158],⟨areaIndex (4,5,8),true,(156603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[146, 25, 173, 26, 171, 23, 157],⟨areaIndex (4,7,8),true,(25807/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[145, 162, 17, 27, 176, 169, 158],⟨areaIndex (3,4,7),true,(54569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[145, 2, 46, 173, 175, 0, 8],⟨areaIndex (3,7,8),true,(66117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[115, 9, 166, 28, 38, 27],⟨areaIndex (0,2,7),true,(23933/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23933/250000)⟩, ⟨areaIndex (3,7,8),true,(66117/500000)⟩, ⟨areaIndex (3,4,7),true,(54569/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25807/250000)⟩, ⟨areaIndex (4,5,8),true,(156603/1000000)⟩, ⟨areaIndex (3,8,9),true,(164989/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(234899/1000000)⟩, ⟨areaIndex (2,8,9),true,(6707/50000)⟩, ⟨areaIndex (1,2,5),true,(75617/200000)⟩,
   ⟨areaIndex (3,5,9),true,(364093/1000000)⟩, ⟨areaIndex (3,5,7),true,(204877/500000)⟩, ⟨areaIndex (2,5,8),true,(8869/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[116, 19, 11, 6, 202, 17, 200],⟨areaIndex (0,1,8),true,(263731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[117, 20, 12, 7, 9, 179],⟨areaIndex (1,5,8),true,(161699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[146, 27, 167, 169, 10, 14],⟨areaIndex (1,2,7),true,(121169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[147, 28, 168, 170, 41, 9],⟨areaIndex (2,3,7),true,(168131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[148, 29, 169, 171, 41, 31],⟨areaIndex (2,4,7),true,(9469/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[149, 30, 170, 172, 174, 14, 10],⟨areaIndex (3,7,9),true,(76379/500000)⟩⟩,
   .regular ⟨.polynomial 28,[171, 7],⟨areaIndex (0,2,3),true,(183021/250000)⟩⟩, .regular ⟨.polynomial 29,[172, 8],⟨areaIndex (2,3,5),true,(183021/250000)⟩⟩,
   .regular ⟨.polynomial 30,[173, 11],⟨areaIndex (2,4,5),true,(351539/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 199, 30],⟨areaIndex (0,1,3),true,(134309/250000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 36, 175],⟨areaIndex (0,2,8),true,(65201/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 33, 6],⟨areaIndex (1,2,4),true,(405377/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(405377/1000000)⟩, ⟨areaIndex (0,2,8),true,(65201/200000)⟩, ⟨areaIndex (0,1,3),true,(134309/250000)⟩,
   ⟨areaIndex (2,4,5),true,(351539/500000)⟩, ⟨areaIndex (2,3,5),true,(183021/250000)⟩, ⟨areaIndex (0,2,3),true,(183021/250000)⟩,
   ⟨areaIndex (3,7,9),true,(76379/500000)⟩, ⟨areaIndex (2,4,7),true,(9469/62500)⟩, ⟨areaIndex (2,3,7),true,(168131/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121169/1000000)⟩, ⟨areaIndex (1,5,8),true,(161699/500000)⟩, ⟨areaIndex (0,1,8),true,(263731/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[9, 32, 177],⟨areaIndex (1,2,8),true,(321253/1000000)⟩⟩, .regular ⟨.polynomial 37,[190, 186, 7],⟨areaIndex (1,3,9),true,(169379/500000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 181, 42, 10, 130],⟨areaIndex (0,2,7),true,(95973/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 180, 2, 182, 159],⟨areaIndex (1,2,7),true,(12181/100000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 181, 22, 183, 160],⟨areaIndex (2,3,7),true,(168429/1000000)⟩⟩, .regular ⟨.polynomial 40,[217, 8, 205, 25, 164],⟨areaIndex (0,2,5),true,(114103/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 208, 193, 11, 5, 210, 172],⟨areaIndex (2,4,8),true,(85467/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 40, 184, 9, 8, 196, 169],⟨areaIndex (0,7,8),true,(71831/500000)⟩⟩,
   .regular ⟨.polynomial 7,[187, 41, 185, 198, 31, 197, 170],⟨areaIndex (5,7,8),true,(42583/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 32, 42, 3, 211, 29, 137],⟨areaIndex (0,1,8),true,(271607/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[214, 33, 183, 4, 212, 13, 138],⟨areaIndex (0,4,8),true,(63291/500000)⟩⟩, .regular ⟨.polynomial 11,[202, 190, 25, 31, 200, 14, 139],⟨areaIndex (1,4,7),true,(134331/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(134331/1000000)⟩, ⟨areaIndex (0,4,8),true,(63291/500000)⟩, ⟨areaIndex (0,1,8),true,(271607/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(42583/250000)⟩, ⟨areaIndex (0,7,8),true,(71831/500000)⟩, ⟨areaIndex (2,4,8),true,(85467/500000)⟩,
   ⟨areaIndex (0,2,5),true,(114103/1000000)⟩, ⟨areaIndex (2,3,7),true,(168429/1000000)⟩, ⟨areaIndex (1,2,7),true,(12181/100000)⟩,
   ⟨areaIndex (0,2,7),true,(95973/1000000)⟩, ⟨areaIndex (1,3,9),true,(169379/500000)⟩, ⟨areaIndex (1,2,8),true,(321253/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[203, 35, 185, 32, 199, 16, 169],⟨areaIndex (1,3,8),true,(45729/250000)⟩⟩, .regular ⟨.polynomial 43,[202, 36, 26, 33, 0, 192, 141],⟨areaIndex (1,7,8),true,(110253/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 216, 214, 32, 8, 187, 177],⟨areaIndex (3,5,8),true,(111033/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 182, 218, 34, 9, 32, 143],⟨areaIndex (0,8,9),true,(4383/40000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 218, 3],⟨areaIndex (0,1,3),true,(547523/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 9, 194],⟨areaIndex (0,2,8),true,(66527/200000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 215, 194],⟨areaIndex (0,2,9),true,(281973/1000000)⟩⟩, .regular ⟨.polynomial 48,[221, 3, 36],⟨areaIndex (0,3,9),true,(91891/250000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 209, 15],⟨areaIndex (1,2,3),true,(383239/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 7, 198],⟨areaIndex (1,2,8),true,(325063/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[201, 199, 13],⟨areaIndex (2,5,8),true,(89083/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 36, 14],⟨areaIndex (3,5,7),true,(413599/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(413599/1000000)⟩, ⟨areaIndex (2,5,8),true,(89083/250000)⟩, ⟨areaIndex (1,2,8),true,(325063/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(383239/1000000)⟩, ⟨areaIndex (0,3,9),true,(91891/250000)⟩, ⟨areaIndex (0,2,9),true,(281973/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(66527/200000)⟩, ⟨areaIndex (0,1,3),true,(547523/1000000)⟩, ⟨areaIndex (0,8,9),true,(4383/40000)⟩,
   ⟨areaIndex (3,5,8),true,(111033/1000000)⟩, ⟨areaIndex (1,7,8),true,(110253/1000000)⟩, ⟨areaIndex (1,3,8),true,(45729/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[9, 41, 191],⟨areaIndex (3,5,9),true,(184511/500000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(383239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[192, 13, 228, 16, 7, 218, 207],⟨areaIndex (2,8,9),true,(5397/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[192, 214, 16, 17, 32, 6, 211],⟨areaIndex (2,3,8),true,(7383/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[193, 215, 17, 18, 8, 26, 200],⟨areaIndex (3,8,9),true,(166509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[193, 1, 231, 11, 229, 32, 204],⟨areaIndex (4,5,8),true,(156707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[192, 25, 219, 26, 217, 23, 203],⟨areaIndex (4,7,8),true,(103667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[191, 208, 17, 27, 222, 215, 204],⟨areaIndex (3,4,7),true,(109279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[191, 2, 42, 219, 221, 0, 8],⟨areaIndex (3,7,8),true,(132809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[161, 9, 212, 28, 38, 27],⟨areaIndex (0,2,7),true,(96253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[162, 19, 11, 6, 8, 224],⟨areaIndex (1,5,8),true,(325493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[191, 26, 212, 214, 9, 13],⟨areaIndex (1,2,7),true,(30843/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30843/250000)⟩, ⟨areaIndex (1,5,8),true,(325493/1000000)⟩, ⟨areaIndex (0,2,7),true,(96253/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(132809/1000000)⟩, ⟨areaIndex (3,4,7),true,(109279/1000000)⟩, ⟨areaIndex (4,7,8),true,(103667/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(156707/1000000)⟩, ⟨areaIndex (3,8,9),true,(166509/1000000)⟩, ⟨areaIndex (2,3,8),true,(7383/31250)⟩,
   ⟨areaIndex (2,8,9),true,(5397/40000)⟩, ⟨areaIndex (1,2,5),true,(383239/1000000)⟩, ⟨areaIndex (3,5,9),true,(184511/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[192, 27, 213, 215, 40, 8],⟨areaIndex (2,3,7),true,(33733/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[193, 28, 214, 216, 40, 30],⟨areaIndex (2,4,7),true,(30447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[194, 29, 215, 217, 219, 13, 9],⟨areaIndex (3,7,9),true,(153881/1000000)⟩⟩, .regular ⟨.polynomial 28,[216, 6],⟨areaIndex (0,2,3),true,(732659/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[217, 7],⟨areaIndex (2,3,5),true,(732659/1000000)⟩⟩, .regular ⟨.polynomial 30,[218, 10],⟨areaIndex (2,4,5),true,(703517/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 34, 219],⟨areaIndex (0,2,8),true,(66583/200000)⟩⟩, .regular ⟨.polynomial 35,[7, 31, 5],⟨areaIndex (1,2,4),true,(204969/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 30, 221],⟨areaIndex (1,2,8),true,(2613/8000)⟩⟩, .regular ⟨.polynomial 37,[234, 230, 6],⟨areaIndex (1,3,9),true,(339881/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 225, 40, 9, 174],⟨areaIndex (0,2,7),true,(48171/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 224, 2, 226, 203],⟨areaIndex (1,2,7),true,(30911/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30911/250000)⟩, ⟨areaIndex (0,2,7),true,(48171/500000)⟩, ⟨areaIndex (1,3,9),true,(339881/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(2613/8000)⟩, ⟨areaIndex (1,2,4),true,(204969/500000)⟩, ⟨areaIndex (0,2,8),true,(66583/200000)⟩,
   ⟨areaIndex (2,4,5),true,(703517/1000000)⟩, ⟨areaIndex (2,3,5),true,(732659/1000000)⟩, ⟨areaIndex (0,2,3),true,(732659/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(153881/1000000)⟩, ⟨areaIndex (2,4,7),true,(30447/200000)⟩, ⟨areaIndex (2,3,7),true,(33733/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[7, 225, 20, 227, 204],⟨areaIndex (2,3,7),true,(33753/200000)⟩⟩, .regular ⟨.polynomial 40,[261, 7, 249, 23, 208],⟨areaIndex (0,2,5),true,(114693/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 252, 237, 10, 5, 254, 216],⟨areaIndex (2,4,8),true,(86113/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 38, 228, 34, 8, 240, 213],⟨areaIndex (0,7,8),true,(18307/125000)⟩⟩,
   .regular ⟨.polynomial 7,[231, 39, 229, 242, 29, 241, 214],⟨areaIndex (5,7,8),true,(170877/1000000)⟩⟩, .regular ⟨.polynomial 42,[36, 30, 40, 3, 255, 27, 181],⟨areaIndex (0,1,8),true,(27753/100000)⟩⟩,
   .regular ⟨.polynomial 10,[258, 31, 227, 4, 256, 12, 182],⟨areaIndex (0,4,8),true,(126877/1000000)⟩⟩, .regular ⟨.polynomial 11,[246, 234, 23, 29, 244, 13, 183],⟨areaIndex (1,4,7),true,(8441/62500)⟩⟩,
   .regular ⟨.polynomial 12,[247, 33, 229, 30, 243, 15, 213],⟨areaIndex (1,3,8),true,(45953/250000)⟩⟩, .regular ⟨.polynomial 43,[246, 34, 24, 31, 0, 236, 185],⟨areaIndex (1,7,8),true,(223/2000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 260, 258, 30, 8, 231, 221],⟨areaIndex (3,5,8),true,(22257/200000)⟩⟩, .regular ⟨.polynomial 46,[19, 226, 262, 32, 9, 30, 187],⟨areaIndex (0,8,9),true,(55007/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(55007/500000)⟩, ⟨areaIndex (3,5,8),true,(22257/200000)⟩, ⟨areaIndex (1,7,8),true,(223/2000)⟩,
   ⟨areaIndex (1,3,8),true,(45953/250000)⟩, ⟨areaIndex (1,4,7),true,(8441/62500)⟩, ⟨areaIndex (0,4,8),true,(126877/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(27753/100000)⟩, ⟨areaIndex (5,7,8),true,(170877/1000000)⟩, ⟨areaIndex (0,7,8),true,(18307/125000)⟩,
   ⟨areaIndex (2,4,8),true,(86113/500000)⟩, ⟨areaIndex (0,2,5),true,(114693/1000000)⟩, ⟨areaIndex (2,3,7),true,(33753/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[6, 262, 3],⟨areaIndex (0,1,3),true,(277171/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 9, 238],⟨areaIndex (0,2,8),true,(167899/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 259, 238],⟨areaIndex (0,2,9),true,(141171/500000)⟩⟩, .regular ⟨.polynomial 48,[265, 3, 34],⟨areaIndex (0,3,9),true,(369523/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 253, 15],⟨areaIndex (1,2,3),true,(385409/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 7, 242],⟨areaIndex (1,2,8),true,(20509/62500)⟩⟩,
   .regular ⟨.polynomial 21,[245, 243, 13],⟨areaIndex (2,5,8),true,(356877/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 34, 14],⟨areaIndex (3,5,7),true,(414971/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 39, 235],⟨areaIndex (3,5,9),true,(185397/500000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(385409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[236, 13, 272, 16, 20, 0, 198],⟨areaIndex (2,5,8),false,(533437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[237, 14, 273, 17, 8, 263, 252],⟨areaIndex (2,8,9),true,(33803/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(33803/250000)⟩, ⟨areaIndex (2,5,8),false,(533437/1000000)⟩, ⟨areaIndex (1,2,5),true,(385409/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(185397/500000)⟩, ⟨areaIndex (3,5,7),true,(414971/1000000)⟩, ⟨areaIndex (2,5,8),true,(356877/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(20509/62500)⟩, ⟨areaIndex (1,2,3),true,(385409/1000000)⟩, ⟨areaIndex (0,3,9),true,(369523/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(141171/500000)⟩, ⟨areaIndex (0,2,8),true,(167899/500000)⟩, ⟨areaIndex (0,1,3),true,(277171/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[237, 259, 17, 18, 32, 7, 256],⟨areaIndex (2,3,8),true,(14799/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[238, 260, 18, 19, 9, 27, 245],⟨areaIndex (3,8,9),true,(10439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[238, 1, 276, 12, 274, 32, 249],⟨areaIndex (4,5,8),true,(156753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[237, 26, 264, 27, 262, 24, 248],⟨areaIndex (4,7,8),true,(25961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[236, 253, 18, 28, 267, 260, 249],⟨areaIndex (3,4,7),true,(21867/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[236, 2, 42, 264, 266, 0, 9],⟨areaIndex (3,7,8),true,(133013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[206, 10, 257, 29, 38, 28],⟨areaIndex (0,2,7),true,(6029/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[207, 20, 12, 6, 9, 269],⟨areaIndex (1,5,8),true,(81573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 27, 257, 259, 10, 14],⟨areaIndex (1,2,7),true,(124401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 28, 258, 260, 40, 8],⟨areaIndex (2,3,7),true,(169013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 29, 259, 261, 40, 31],⟨areaIndex (2,4,7),true,(76339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 30, 260, 262, 264, 14, 9],⟨areaIndex (3,7,9),true,(4823/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4823/31250)⟩, ⟨areaIndex (2,4,7),true,(76339/500000)⟩, ⟨areaIndex (2,3,7),true,(169013/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124401/1000000)⟩, ⟨areaIndex (1,5,8),true,(81573/250000)⟩, ⟨areaIndex (0,2,7),true,(6029/62500)⟩,
   ⟨areaIndex (3,7,8),true,(133013/1000000)⟩, ⟨areaIndex (3,4,7),true,(21867/200000)⟩, ⟨areaIndex (4,7,8),true,(25961/250000)⟩,
   ⟨areaIndex (4,5,8),true,(156753/1000000)⟩, ⟨areaIndex (3,8,9),true,(10439/62500)⟩, ⟨areaIndex (2,3,8),true,(14799/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[261, 6],⟨areaIndex (0,2,3),true,(732863/1000000)⟩⟩, .regular ⟨.polynomial 29,[262, 7],⟨areaIndex (2,3,5),true,(732863/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[263, 10],⟨areaIndex (2,4,5),true,(351847/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 35, 264],⟨areaIndex (0,2,8),true,(4199/12500)⟩⟩,
   .regular ⟨.polynomial 35,[7, 32, 5],⟨areaIndex (1,2,4),true,(82427/200000)⟩⟩, .regular ⟨.polynomial 36,[8, 31, 266],⟨areaIndex (1,2,8),true,(328901/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[279, 275, 6],⟨areaIndex (1,3,9),true,(21271/62500)⟩⟩, .regular ⟨.polynomial 45,[6, 270, 41, 9, 219],⟨areaIndex (0,2,7),true,(24129/250000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 269, 2, 271, 21],⟨areaIndex (1,2,7),true,(124533/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 270, 20, 272, 22],⟨areaIndex (2,3,7),true,(169049/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[306, 7, 294, 24, 253],⟨areaIndex (0,2,5),true,(114941/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 297, 282, 10, 5, 299, 261],⟨areaIndex (2,4,8),true,(172799/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(172799/1000000)⟩, ⟨areaIndex (0,2,5),true,(114941/1000000)⟩, ⟨areaIndex (2,3,7),true,(169049/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124533/1000000)⟩, ⟨areaIndex (0,2,7),true,(24129/250000)⟩, ⟨areaIndex (1,3,9),true,(21271/62500)⟩,
   ⟨areaIndex (1,2,8),true,(328901/1000000)⟩, ⟨areaIndex (1,2,4),true,(82427/200000)⟩, ⟨areaIndex (0,2,8),true,(4199/12500)⟩,
   ⟨areaIndex (2,4,5),true,(351847/500000)⟩, ⟨areaIndex (2,3,5),true,(732863/1000000)⟩, ⟨areaIndex (0,2,3),true,(732863/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 6,[4, 39, 273, 35, 8, 285, 258],⟨areaIndex (0,7,8),true,(73987/500000)⟩⟩, .regular ⟨.polynomial 7,[276, 40, 274, 287, 30, 286, 259],⟨areaIndex (5,7,8),true,(85537/500000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 31, 41, 3, 300, 28, 226],⟨areaIndex (0,1,8),true,(8779/31250)⟩⟩, .regular ⟨.polynomial 10,[303, 32, 272, 4, 301, 12, 227],⟨areaIndex (0,4,8),true,(126987/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[291, 279, 23, 30, 289, 13, 228],⟨areaIndex (1,4,7),true,(135359/1000000)⟩⟩, .regular ⟨.polynomial 12,[292, 34, 274, 31, 288, 15, 258],⟨areaIndex (1,3,8),true,(184163/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[291, 35, 24, 32, 0, 281, 230],⟨areaIndex (1,7,8),true,(27999/250000)⟩⟩, .regular ⟨.polynomial 13,[16, 305, 303, 30, 8, 276, 266],⟨areaIndex (3,5,8),true,(55693/500000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 271, 307, 32, 9, 30, 232],⟨areaIndex (0,8,9),true,(4407/40000)⟩⟩, .regular ⟨.polynomial 17,[6, 307, 3],⟨areaIndex (0,1,3),true,(558091/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 9, 283],⟨areaIndex (0,2,8),true,(33749/100000)⟩⟩, .regular ⟨.polynomial 47,[15, 304, 283],⟨areaIndex (0,2,9),true,(70629/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(70629/250000)⟩, ⟨areaIndex (0,2,8),true,(33749/100000)⟩, ⟨areaIndex (0,1,3),true,(558091/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(4407/40000)⟩, ⟨areaIndex (3,5,8),true,(55693/500000)⟩, ⟨areaIndex (1,7,8),true,(27999/250000)⟩,
   ⟨areaIndex (1,3,8),true,(184163/1000000)⟩, ⟨areaIndex (1,4,7),true,(135359/1000000)⟩, ⟨areaIndex (0,4,8),true,(126987/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(8779/31250)⟩, ⟨areaIndex (5,7,8),true,(85537/500000)⟩, ⟨areaIndex (0,7,8),true,(73987/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 48,[310, 3, 34],⟨areaIndex (0,3,9),true,(370199/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 298, 15],⟨areaIndex (1,2,3),true,(193291/500000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 7, 287],⟨areaIndex (1,2,8),true,(329529/1000000)⟩⟩, .regular ⟨.polynomial 21,[290, 288, 13],⟨areaIndex (2,5,8),true,(178537/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 34, 14],⟨areaIndex (3,5,7),true,(415473/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 39, 280],⟨areaIndex (3,5,9),true,(37141/100000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(193291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[281, 13, 317, 16, 20, 0, 243],⟨areaIndex (2,5,8),false,(266407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[282, 14, 318, 17, 8, 308, 297],⟨areaIndex (2,8,9),true,(33833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[282, 304, 17, 18, 32, 7, 301],⟨areaIndex (2,3,8),true,(2963/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[283, 305, 18, 19, 9, 27, 290],⟨areaIndex (3,8,9),true,(10451/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[283, 1, 321, 12, 319, 32, 294],⟨areaIndex (4,5,8),true,(156771/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(156771/1000000)⟩, ⟨areaIndex (3,8,9),true,(10451/62500)⟩, ⟨areaIndex (2,3,8),true,(2963/12500)⟩,
   ⟨areaIndex (2,8,9),true,(33833/250000)⟩, ⟨areaIndex (2,5,8),false,(266407/500000)⟩, ⟨areaIndex (1,2,5),true,(193291/500000)⟩,
   ⟨areaIndex (3,5,9),true,(37141/100000)⟩, ⟨areaIndex (3,5,7),true,(415473/1000000)⟩, ⟨areaIndex (2,5,8),true,(178537/500000)⟩,
   ⟨areaIndex (1,2,8),true,(329529/1000000)⟩, ⟨areaIndex (1,2,3),true,(193291/500000)⟩, ⟨areaIndex (0,3,9),true,(370199/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[282, 26, 309, 27, 307, 24, 293],⟨areaIndex (4,7,8),true,(103923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[281, 298, 18, 28, 312, 305, 294],⟨areaIndex (3,4,7),true,(109357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[281, 2, 42, 309, 311, 0, 9],⟨areaIndex (3,7,8),true,(133089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[251, 10, 302, 29, 38, 28],⟨areaIndex (0,2,7),true,(96567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[252, 20, 12, 6, 9, 314],⟨areaIndex (1,5,8),true,(326633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 27, 302, 304, 10, 14],⟨areaIndex (1,2,7),true,(124993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 28, 303, 305, 40, 8],⟨areaIndex (2,3,7),true,(169291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 29, 304, 306, 40, 31],⟨areaIndex (2,4,7),true,(152987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 30, 305, 307, 309, 14, 9],⟨areaIndex (3,7,9),true,(154549/1000000)⟩⟩, .regular ⟨.polynomial 28,[306, 6],⟨areaIndex (0,2,3),true,(732939/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[307, 7],⟨areaIndex (2,3,5),true,(732939/1000000)⟩⟩, .regular ⟨.polynomial 30,[308, 10],⟨areaIndex (2,4,5),true,(703773/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(703773/1000000)⟩, ⟨areaIndex (2,3,5),true,(732939/1000000)⟩, ⟨areaIndex (0,2,3),true,(732939/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(154549/1000000)⟩, ⟨areaIndex (2,4,7),true,(152987/1000000)⟩, ⟨areaIndex (2,3,7),true,(169291/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124993/1000000)⟩, ⟨areaIndex (1,5,8),true,(326633/1000000)⟩, ⟨areaIndex (0,2,7),true,(96567/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(133089/1000000)⟩, ⟨areaIndex (3,4,7),true,(109357/1000000)⟩, ⟨areaIndex (4,7,8),true,(103923/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[8, 35, 309],⟨areaIndex (0,2,8),true,(337541/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 32, 5],⟨areaIndex (1,2,4),true,(413339/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 31, 311],⟨areaIndex (1,2,8),true,(329989/1000000)⟩⟩, .regular ⟨.polynomial 37,[324, 320, 6],⟨areaIndex (1,3,9),true,(340549/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 315, 41, 9, 264],⟨areaIndex (0,2,7),true,(48303/500000)⟩⟩, .regular ⟨.polynomial 38,[22, 314, 2, 316, 21],⟨areaIndex (1,2,7),true,(125073/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 315, 20, 317, 22],⟨areaIndex (2,3,7),true,(21163/125000)⟩⟩, .regular ⟨.polynomial 40,[351, 7, 339, 24, 298],⟨areaIndex (0,2,5),true,(115073/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 342, 327, 10, 5, 344, 306],⟨areaIndex (2,4,8),true,(173087/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 39, 318, 35, 8, 330, 303],⟨areaIndex (0,7,8),true,(9299/62500)⟩⟩,
   .regular ⟨.polynomial 7,[321, 40, 319, 332, 30, 331, 304],⟨areaIndex (5,7,8),true,(171149/1000000)⟩⟩, .regular ⟨.polynomial 42,[37, 31, 41, 3, 345, 28, 271],⟨areaIndex (0,1,8),true,(70679/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(70679/250000)⟩, ⟨areaIndex (5,7,8),true,(171149/1000000)⟩, ⟨areaIndex (0,7,8),true,(9299/62500)⟩,
   ⟨areaIndex (2,4,8),true,(173087/1000000)⟩, ⟨areaIndex (0,2,5),true,(115073/1000000)⟩, ⟨areaIndex (2,3,7),true,(21163/125000)⟩,
   ⟨areaIndex (1,2,7),true,(125073/1000000)⟩, ⟨areaIndex (0,2,7),true,(48303/500000)⟩, ⟨areaIndex (1,3,9),true,(340549/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(329989/1000000)⟩, ⟨areaIndex (1,2,4),true,(413339/1000000)⟩, ⟨areaIndex (0,2,8),true,(337541/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 10,[348, 32, 317, 4, 346, 12, 272],⟨areaIndex (0,4,8),true,(15879/125000)⟩⟩, .regular ⟨.polynomial 11,[336, 324, 23, 30, 334, 13, 273],⟨areaIndex (1,4,7),true,(67759/500000)⟩⟩,
   .regular ⟨.polynomial 12,[337, 34, 319, 31, 333, 15, 303],⟨areaIndex (1,3,8),true,(46083/250000)⟩⟩, .regular ⟨.polynomial 43,[336, 35, 24, 32, 0, 326, 275],⟨areaIndex (1,7,8),true,(56119/500000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 350, 348, 30, 8, 321, 311],⟨areaIndex (3,5,8),true,(22287/200000)⟩⟩, .regular ⟨.polynomial 46,[19, 316, 352, 32, 9, 30, 277],⟨areaIndex (0,8,9),true,(110243/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 352, 3],⟨areaIndex (0,1,3),true,(35003/62500)⟩⟩, .regular ⟨.polynomial 18,[14, 9, 328],⟨areaIndex (0,2,8),true,(33839/100000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 349, 328],⟨areaIndex (0,2,9),true,(141303/500000)⟩⟩, .regular ⟨.polynomial 48,[355, 3, 34],⟨areaIndex (0,3,9),true,(370459/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 343, 15],⟨areaIndex (1,2,3),true,(387377/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 7, 332],⟨areaIndex (1,2,8),true,(330311/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(330311/1000000)⟩, ⟨areaIndex (1,2,3),true,(387377/1000000)⟩, ⟨areaIndex (0,3,9),true,(370459/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(141303/500000)⟩, ⟨areaIndex (0,2,8),true,(33839/100000)⟩, ⟨areaIndex (0,1,3),true,(35003/62500)⟩,
   ⟨areaIndex (0,8,9),true,(110243/1000000)⟩, ⟨areaIndex (3,5,8),true,(22287/200000)⟩, ⟨areaIndex (1,7,8),true,(56119/500000)⟩,
   ⟨areaIndex (1,3,8),true,(46083/250000)⟩, ⟨areaIndex (1,4,7),true,(67759/500000)⟩, ⟨areaIndex (0,4,8),true,(15879/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[335, 333, 13],⟨areaIndex (2,5,8),true,(357149/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 34, 14],⟨areaIndex (3,5,7),true,(415673/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 39, 325],⟨areaIndex (3,5,9),true,(371651/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(387377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[326, 13, 362, 16, 20, 0, 288],⟨areaIndex (2,5,8),false,(266243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[327, 14, 363, 17, 8, 353, 342],⟨areaIndex (2,8,9),true,(135391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[327, 349, 17, 18, 32, 7, 346],⟨areaIndex (2,3,8),true,(59299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[328, 350, 18, 19, 9, 27, 335],⟨areaIndex (3,8,9),true,(167297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[328, 1, 366, 12, 364, 32, 339],⟨areaIndex (4,5,8),true,(156779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[327, 26, 354, 27, 352, 24, 338],⟨areaIndex (4,7,8),true,(51981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[326, 343, 18, 28, 357, 350, 339],⟨areaIndex (3,4,7),true,(13671/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[326, 2, 42, 354, 356, 0, 9],⟨areaIndex (3,7,8),true,(133121/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(133121/1000000)⟩, ⟨areaIndex (3,4,7),true,(13671/125000)⟩, ⟨areaIndex (4,7,8),true,(51981/500000)⟩,
   ⟨areaIndex (4,5,8),true,(156779/1000000)⟩, ⟨areaIndex (3,8,9),true,(167297/1000000)⟩, ⟨areaIndex (2,3,8),true,(59299/250000)⟩,
   ⟨areaIndex (2,8,9),true,(135391/1000000)⟩, ⟨areaIndex (2,5,8),false,(266243/500000)⟩, ⟨areaIndex (1,2,5),true,(387377/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(371651/1000000)⟩, ⟨areaIndex (3,5,7),true,(415673/1000000)⟩, ⟨areaIndex (2,5,8),true,(357149/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[296, 10, 347, 29, 38, 28],⟨areaIndex (0,2,7),true,(12079/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[297, 20, 12, 6, 9, 359],⟨areaIndex (1,5,8),true,(32681/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 27, 347, 349, 10, 14],⟨areaIndex (1,2,7),true,(25069/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 28, 348, 350, 40, 8],⟨areaIndex (2,3,7),true,(42359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 29, 349, 351, 40, 31],⟨areaIndex (2,4,7),true,(30629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 30, 350, 352, 354, 14, 9],⟨areaIndex (3,7,9),true,(154643/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[351, 6],⟨areaIndex (0,2,3),true,(732971/1000000)⟩⟩, .regular ⟨.polynomial 29,[352, 7],⟨areaIndex (2,3,5),true,(732971/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[353, 10],⟨areaIndex (2,4,5),true,(175953/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 35, 354],⟨areaIndex (0,2,8),true,(21151/62500)⟩⟩,
   .regular ⟨.polynomial 35,[7, 32, 5],⟨areaIndex (1,2,4),true,(51751/125000)⟩⟩, .regular ⟨.polynomial 36,[8, 31, 356],⟨areaIndex (1,2,8),true,(330583/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(330583/1000000)⟩, ⟨areaIndex (1,2,4),true,(51751/125000)⟩, ⟨areaIndex (0,2,8),true,(21151/62500)⟩,
   ⟨areaIndex (2,4,5),true,(175953/250000)⟩, ⟨areaIndex (2,3,5),true,(732971/1000000)⟩, ⟨areaIndex (0,2,3),true,(732971/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(154643/1000000)⟩, ⟨areaIndex (2,4,7),true,(30629/200000)⟩, ⟨areaIndex (2,3,7),true,(42359/250000)⟩,
   ⟨areaIndex (1,2,7),true,(25069/200000)⟩, ⟨areaIndex (1,5,8),true,(32681/100000)⟩, ⟨areaIndex (0,2,7),true,(12079/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[369, 365, 6],⟨areaIndex (1,3,9),true,(340643/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 360, 41, 9, 309],⟨areaIndex (0,2,7),true,(24163/250000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 359, 2, 361, 21],⟨areaIndex (1,2,7),true,(125393/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 360, 20, 362, 22],⟨areaIndex (2,3,7),true,(84721/500000)⟩⟩,
   .regular ⟨.polynomial 40,[396, 7, 384, 24, 343],⟨areaIndex (0,2,5),true,(115161/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 387, 372, 10, 5, 389, 351],⟨areaIndex (2,4,8),true,(34649/200000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 39, 363, 35, 8, 375, 348],⟨areaIndex (0,7,8),true,(18651/125000)⟩⟩, .regular ⟨.polynomial 7,[366, 40, 364, 377, 30, 376, 349],⟨areaIndex (5,7,8),true,(85591/500000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 31, 41, 3, 390, 28, 316],⟨areaIndex (0,1,8),true,(141827/500000)⟩⟩, .regular ⟨.polynomial 10,[393, 32, 362, 4, 391, 12, 317],⟨areaIndex (0,4,8),true,(63527/500000)⟩⟩,
   .regular ⟨.polynomial 11,[381, 369, 23, 30, 379, 13, 318],⟨areaIndex (1,4,7),true,(135623/1000000)⟩⟩, .regular ⟨.polynomial 12,[382, 34, 364, 31, 378, 15, 348],⟨areaIndex (1,3,8),true,(184433/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(184433/1000000)⟩, ⟨areaIndex (1,4,7),true,(135623/1000000)⟩, ⟨areaIndex (0,4,8),true,(63527/500000)⟩,
   ⟨areaIndex (0,1,8),true,(141827/500000)⟩, ⟨areaIndex (5,7,8),true,(85591/500000)⟩, ⟨areaIndex (0,7,8),true,(18651/125000)⟩,
   ⟨areaIndex (2,4,8),true,(34649/200000)⟩, ⟨areaIndex (0,2,5),true,(115161/1000000)⟩, ⟨areaIndex (2,3,7),true,(84721/500000)⟩,
   ⟨areaIndex (1,2,7),true,(125393/1000000)⟩, ⟨areaIndex (0,2,7),true,(24163/250000)⟩, ⟨areaIndex (1,3,9),true,(340643/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[381, 35, 24, 32, 0, 371, 320],⟨areaIndex (1,7,8),true,(112387/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 395, 393, 30, 8, 366, 356],⟨areaIndex (3,5,8),true,(22293/200000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 361, 397, 32, 9, 30, 322],⟨areaIndex (0,8,9),true,(110279/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 397, 3],⟨areaIndex (0,1,3),true,(561087/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 9, 373],⟨areaIndex (0,2,8),true,(16943/50000)⟩⟩, .regular ⟨.polynomial 47,[15, 394, 373],⟨areaIndex (0,2,9),true,(70663/250000)⟩⟩,
   .regular ⟨.polynomial 48,[400, 3, 34],⟨areaIndex (0,3,9),true,(23161/62500)⟩⟩, .regular ⟨.polynomial 20,[16, 388, 15],⟨areaIndex (1,2,3),true,(77567/200000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 7, 377],⟨areaIndex (1,2,8),true,(16539/50000)⟩⟩, .regular ⟨.polynomial 21,[380, 378, 13],⟨areaIndex (2,5,8),true,(178591/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 34, 14],⟨areaIndex (3,5,7),true,(51971/125000)⟩⟩, .regular ⟨.polynomial 24,[9, 39, 370],⟨areaIndex (3,5,9),true,(185881/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(185881/500000)⟩, ⟨areaIndex (3,5,7),true,(51971/125000)⟩, ⟨areaIndex (2,5,8),true,(178591/500000)⟩,
   ⟨areaIndex (1,2,8),true,(16539/50000)⟩, ⟨areaIndex (1,2,3),true,(77567/200000)⟩, ⟨areaIndex (0,3,9),true,(23161/62500)⟩,
   ⟨areaIndex (0,2,9),true,(70663/250000)⟩, ⟨areaIndex (0,2,8),true,(16943/50000)⟩, ⟨areaIndex (0,1,3),true,(561087/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(110279/1000000)⟩, ⟨areaIndex (3,5,8),true,(22293/200000)⟩, ⟨areaIndex (1,7,8),true,(112387/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(77567/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[371, 13, 407, 16, 20, 0, 333],⟨areaIndex (2,5,8),false,(532289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[372, 14, 408, 17, 8, 398, 387],⟨areaIndex (2,8,9),true,(2116/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[372, 394, 17, 18, 32, 7, 391],⟨areaIndex (2,3,8),true,(237283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[373, 395, 18, 19, 9, 27, 380],⟨areaIndex (3,8,9),true,(83667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[373, 1, 411, 12, 409, 32, 384],⟨areaIndex (4,5,8),true,(156783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[372, 26, 399, 27, 397, 24, 383],⟨areaIndex (4,7,8),true,(6499/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[371, 388, 18, 28, 402, 395, 384],⟨areaIndex (3,4,7),true,(7/64)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[371, 2, 42, 399, 401, 0, 9],⟨areaIndex (3,7,8),true,(133137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[341, 10, 392, 29, 38, 28],⟨areaIndex (0,2,7),true,(96669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[342, 20, 12, 6, 9, 404],⟨areaIndex (1,5,8),true,(65381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 27, 392, 394, 10, 14],⟨areaIndex (1,2,7),true,(62777/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62777/500000)⟩, ⟨areaIndex (1,5,8),true,(65381/200000)⟩, ⟨areaIndex (0,2,7),true,(96669/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(133137/1000000)⟩, ⟨areaIndex (3,4,7),true,(7/64)⟩, ⟨areaIndex (4,7,8),true,(6499/62500)⟩,
   ⟨areaIndex (4,5,8),true,(156783/1000000)⟩, ⟨areaIndex (3,8,9),true,(83667/500000)⟩, ⟨areaIndex (2,3,8),true,(237283/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(2116/15625)⟩, ⟨areaIndex (2,5,8),false,(532289/1000000)⟩, ⟨areaIndex (1,2,5),true,(77567/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 28, 393, 395, 40, 8],⟨areaIndex (2,3,7),true,(169519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 29, 394, 396, 40, 31],⟨areaIndex (2,4,7),true,(38309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 30, 395, 397, 399, 14, 9],⟨areaIndex (3,7,9),true,(154691/1000000)⟩⟩, .regular ⟨.polynomial 28,[396, 6],⟨areaIndex (0,2,3),true,(732987/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[397, 7],⟨areaIndex (2,3,5),true,(732987/1000000)⟩⟩, .regular ⟨.polynomial 30,[398, 10],⟨areaIndex (2,4,5),true,(351917/500000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 35, 399],⟨areaIndex (0,2,8),true,(338877/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 32, 5],⟨areaIndex (1,2,4),true,(414413/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 31, 401],⟨areaIndex (1,2,8),true,(330941/1000000)⟩⟩, .regular ⟨.polynomial 37,[414, 410, 6],⟨areaIndex (1,3,9),true,(340691/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 405, 41, 9, 354],⟨areaIndex (0,2,7),true,(96681/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 404, 2, 406, 21],⟨areaIndex (1,2,7),true,(62791/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62791/500000)⟩, ⟨areaIndex (0,2,7),true,(96681/1000000)⟩, ⟨areaIndex (1,3,9),true,(340691/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(330941/1000000)⟩, ⟨areaIndex (1,2,4),true,(414413/1000000)⟩, ⟨areaIndex (0,2,8),true,(338877/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351917/500000)⟩, ⟨areaIndex (2,3,5),true,(732987/1000000)⟩, ⟨areaIndex (0,2,3),true,(732987/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(154691/1000000)⟩, ⟨areaIndex (2,4,7),true,(38309/250000)⟩, ⟨areaIndex (2,3,7),true,(169519/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 2,[7, 405, 20, 407, 22],⟨areaIndex (2,3,7),true,(84761/500000)⟩⟩, .regular ⟨.polynomial 40,[441, 7, 429, 24, 388],⟨areaIndex (0,2,5),true,(28803/250000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 432, 417, 10, 5, 434, 396],⟨areaIndex (2,4,8),true,(8667/50000)⟩⟩, .regular ⟨.polynomial 6,[4, 39, 408, 35, 8, 420, 393],⟨areaIndex (0,7,8),true,(37359/250000)⟩⟩,
   .regular ⟨.polynomial 7,[411, 40, 409, 422, 30, 421, 394],⟨areaIndex (5,7,8),true,(171201/1000000)⟩⟩, .regular ⟨.polynomial 42,[37, 31, 41, 3, 435, 28, 361],⟨areaIndex (0,1,8),true,(142077/500000)⟩⟩,
   .regular ⟨.polynomial 10,[438, 32, 407, 4, 436, 12, 362],⟨areaIndex (0,4,8),true,(63533/500000)⟩⟩, .regular ⟨.polynomial 12,[426, 33, 408, 30, 422, 14, 392],⟨areaIndex (1,3,8),true,(184489/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[425, 34, 23, 31, 0, 415, 364],⟨areaIndex (1,7,8),true,(11247/100000)⟩⟩, .regular ⟨.polynomial 13,[15, 439, 437, 29, 7, 410, 400],⟨areaIndex (3,5,8),true,(55741/500000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 405, 441, 31, 8, 29, 366],⟨areaIndex (0,8,9),true,(55149/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 441, 3],⟨areaIndex (0,1,3),true,(561643/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(561643/1000000)⟩, ⟨areaIndex (0,8,9),true,(55149/500000)⟩, ⟨areaIndex (3,5,8),true,(55741/500000)⟩,
   ⟨areaIndex (1,7,8),true,(11247/100000)⟩, ⟨areaIndex (1,3,8),true,(184489/1000000)⟩, ⟨areaIndex (0,4,8),true,(63533/500000)⟩,
   ⟨areaIndex (0,1,8),true,(142077/500000)⟩, ⟨areaIndex (5,7,8),true,(171201/1000000)⟩, ⟨areaIndex (0,7,8),true,(37359/250000)⟩,
   ⟨areaIndex (2,4,8),true,(8667/50000)⟩, ⟨areaIndex (0,2,5),true,(28803/250000)⟩, ⟨areaIndex (2,3,7),true,(84761/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 18,[13, 8, 417],⟨areaIndex (0,2,8),true,(339117/1000000)⟩⟩, .regular ⟨.polynomial 48,[443, 2, 32],⟨areaIndex (0,3,9),true,(46329/125000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 431, 13],⟨areaIndex (1,2,3),true,(48513/125000)⟩⟩, .regular ⟨.polynomial 44,[15, 6, 420],⟨areaIndex (1,2,8),true,(82763/250000)⟩⟩,
   .regular ⟨.polynomial 21,[423, 421, 11],⟨areaIndex (2,5,8),true,(357201/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 32, 12],⟨areaIndex (3,5,7),true,(20791/50000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 37, 413],⟨areaIndex (3,5,9),true,(46477/125000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(48513/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[414, 12, 450, 14, 18, 0, 376],⟨areaIndex (2,5,8),false,(266089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[414, 436, 14, 15, 29, 6, 433],⟨areaIndex (2,3,8),true,(237333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[415, 437, 15, 16, 8, 24, 422],⟨areaIndex (3,8,9),true,(20919/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[415, 1, 453, 10, 451, 29, 426],⟨areaIndex (4,5,8),true,(78393/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(78393/500000)⟩, ⟨areaIndex (3,8,9),true,(20919/125000)⟩, ⟨areaIndex (2,3,8),true,(237333/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(266089/500000)⟩, ⟨areaIndex (1,2,5),true,(48513/125000)⟩, ⟨areaIndex (3,5,9),true,(46477/125000)⟩,
   ⟨areaIndex (3,5,7),true,(20791/50000)⟩, ⟨areaIndex (2,5,8),true,(357201/1000000)⟩, ⟨areaIndex (1,2,8),true,(82763/250000)⟩,
   ⟨areaIndex (1,2,3),true,(48513/125000)⟩, ⟨areaIndex (0,3,9),true,(46329/125000)⟩, ⟨areaIndex (0,2,8),true,(339117/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[414, 23, 441, 24, 439, 21, 425],⟨areaIndex (4,7,8),true,(103997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[413, 430, 16, 25, 444, 437, 426],⟨areaIndex (3,4,7),true,(109379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[413, 2, 39, 441, 443, 0, 8],⟨areaIndex (3,7,8),true,(26629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[383, 9, 434, 26, 35, 25],⟨areaIndex (0,2,7),true,(96691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 23, 433, 435, 8, 12],⟨areaIndex (1,2,7),true,(5027/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 24, 434, 436, 36, 7],⟨areaIndex (2,3,7),true,(84783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 25, 435, 437, 439, 11, 7],⟨areaIndex (3,7,9),true,(154717/1000000)⟩⟩, .regular ⟨.polynomial 28,[436, 4],⟨areaIndex (0,2,3),true,(146599/200000)⟩⟩,
   .regular ⟨.polynomial 29,[437, 5],⟨areaIndex (2,3,5),true,(146599/200000)⟩⟩, .regular ⟨.polynomial 30,[438, 8],⟨areaIndex (2,4,5),true,(703847/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 30, 439],⟨areaIndex (0,2,8),true,(339127/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 26, 440],⟨areaIndex (1,2,8),true,(66229/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(66229/200000)⟩, ⟨areaIndex (0,2,8),true,(339127/1000000)⟩, ⟨areaIndex (2,4,5),true,(703847/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(146599/200000)⟩, ⟨areaIndex (0,2,3),true,(146599/200000)⟩, ⟨areaIndex (3,7,9),true,(154717/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(84783/500000)⟩, ⟨areaIndex (1,2,7),true,(5027/40000)⟩, ⟨areaIndex (0,2,7),true,(96691/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(26629/200000)⟩, ⟨areaIndex (3,4,7),true,(109379/1000000)⟩, ⟨areaIndex (4,7,8),true,(103997/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[453, 449, 5],⟨areaIndex (1,3,9),true,(340717/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 444, 35, 7, 393],⟨areaIndex (0,2,7),true,(96697/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 443, 2, 445, 17],⟨areaIndex (1,2,7),true,(125691/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 444, 17, 446, 18],⟨areaIndex (2,3,7),true,(5299/31250)⟩⟩,
   .regular ⟨.polynomial 40,[480, 6, 468, 20, 427],⟨areaIndex (0,2,5),true,(115241/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 33, 446, 29, 6, 458, 431],⟨areaIndex (0,7,8),true,(74779/500000)⟩⟩,
   .regular ⟨.polynomial 7,[449, 34, 447, 460, 25, 459, 432],⟨areaIndex (5,7,8),true,(171211/1000000)⟩⟩, .regular ⟨.polynomial 42,[31, 26, 35, 2, 473, 23, 399],⟨areaIndex (0,1,8),true,(11377/40000)⟩⟩,
   .regular ⟨.polynomial 12,[463, 27, 445, 24, 459, 11, 429],⟨areaIndex (1,3,8),true,(92261/500000)⟩⟩, .regular ⟨.polynomial 43,[462, 28, 18, 25, 0, 452, 401],⟨areaIndex (1,7,8),true,(56259/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 476, 1],⟨areaIndex (0,1,3),true,(561947/1000000)⟩⟩, .regular ⟨.polynomial 49,[477, 5, 20],⟨areaIndex (0,3,7),true,(375703/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(375703/1000000)⟩, ⟨areaIndex (0,1,3),true,(561947/1000000)⟩, ⟨areaIndex (1,7,8),true,(56259/500000)⟩,
   ⟨areaIndex (1,3,8),true,(92261/500000)⟩, ⟨areaIndex (0,1,8),true,(11377/40000)⟩, ⟨areaIndex (5,7,8),true,(171211/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(74779/500000)⟩, ⟨areaIndex (0,2,5),true,(115241/1000000)⟩, ⟨areaIndex (2,3,7),true,(5299/31250)⟩,
   ⟨areaIndex (1,2,7),true,(125691/1000000)⟩, ⟨areaIndex (0,2,7),true,(96697/1000000)⟩, ⟨areaIndex (1,3,9),true,(340717/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 20,[9, 465, 8],⟨areaIndex (1,2,3),true,(388259/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 3, 454],⟨areaIndex (1,2,8),true,(331209/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[457, 455, 7],⟨areaIndex (2,5,8),true,(357211/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(388259/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[18],⟨areaIndex (2,3,4),false,(296153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[447, 8, 483, 9, 12, 1, 409],⟨areaIndex (2,5,8),false,(532113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[0, 11, 459, 461, 2, 4],⟨areaIndex (1,2,7),true,(7859/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7859/62500)⟩, ⟨areaIndex (2,5,8),false,(532113/1000000)⟩, ⟨areaIndex (2,3,4),false,(296153/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(388259/1000000)⟩, ⟨areaIndex (2,5,8),true,(357211/1000000)⟩, ⟨areaIndex (1,2,8),true,(331209/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(388259/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(561947/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(146599/200000)⟩,
   ⟨areaIndex (0,3,7),true,(375703/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(7859/62500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(340717/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(296153/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(357211/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmpmmStage1
