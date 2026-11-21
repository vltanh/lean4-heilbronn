module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1874/15625),(833157/1000000)), ((105669/1000000),(146879/250000)), ((503101/1000000),(440531/500000)), ((415953/1000000),(112729/125000)), ((503101/1000000),(440531/500000)), ((415953/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105669/1000000),(278681/500000)), ((25799/200000),(362041/500000)), ((135083/500000),(197019/250000)), ((508953/1000000),(907/1000)), ((168071/250000),(1)), ((1874/15625),(657189/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422428165027/500000000000)⟩, ⟨areaIndex (3,4,5),false,(584047/1000000)⟩, ⟨areaIndex (2,4,9),false,(496899/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(440531/500000)⟩, ⟨areaIndex (2,3,5),false,(118826447629/125000000000)⟩, ⟨areaIndex (1,4,9),false,(13229134307/15625000000)⟩,
   ⟨areaIndex (1,4,5),false,(440531/500000)⟩, ⟨areaIndex (1,2,4),false,(775393/1000000)⟩, ⟨areaIndex (0,4,9),false,(13751/15625)⟩,
   ⟨areaIndex (0,3,9),false,(97737/125000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(440531/500000)⟩,
   ⟨areaIndex (0,2,3),false,(17873278657/20000000000)⟩, ⟨areaIndex (0,1,4),false,(416042952361/500000000000)⟩, ⟨areaIndex (0,1,3),false,(8735046613/10000000000)⟩,
   ⟨areaIndex (0,1,2),false,(646024105701/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415953/1000000)⟩, ⟨areaIndex (2,3,4),true,(59469/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415953/1000000)⟩, ⟨areaIndex (1,3,4),true,(9234676483/62500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422428165027/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584047/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (496899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118826447629/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (13229134307/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (775393/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (13751/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (97737/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (17873278657/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (416042952361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (8735046613/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (646024105701/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59469/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (9234676483/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 1 2 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 1 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 0 2 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 0 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 0 3 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 3 0 1 4 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 0 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 1 4 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 5 2 4 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 7 0 1 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 7 0 1 2 4

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 1 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨0,1,4,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨0,3,4,5,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,0,1,7,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 7 0 2 3 4

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 5 4 7 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 4 9 0 3 5 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 5 8 2 3 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,1,4,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,3,5,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,3,5,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (4,7,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def terms70 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms71 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-49/25),[(1,2,3)]), ((49/25),[(2,3,7)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 7) (e := 1) (by decide +kernel)
      have he0 := box_seed hbox hs (2,3,4) true true
          [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59469/500000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((43/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 7) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (43/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .fan (0,1,3) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (2,4,7) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (4,5,9) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 5 0 2 4 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 7 2 3 4 5

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 2 3 1 4 5 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,2,4,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,2,4,7)

def clause81 : Clause := [(relation81.index facts false).getD []]

def terms82 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation83 : Relation := .fan (4,7,9) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 9 0 2 4 5

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,2,3,8)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,4,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def terms88 : SignedPoly := [((1),[(1,4,7),(4,7,9)]), ((-1023/1000),[(1,4,7)]), ((-1023/1000),[(1,7,9)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 2) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation89 : Relation := .fan (0,8,9) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 0 7 1 2 3 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 0 7 2 3 4 5

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 1 9 2 3 4 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,2,4,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,2,8,9)

def clause96 : Clause := [(relation96.index facts true).getD []]

def terms97 : SignedPoly := [((1),[(3,4,7),(2,4,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,3,4)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 2) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation98 : Relation := .fan (0,1,8) 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (0,2,4) 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 2 3 0 1 4 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 4 8 2 3 5 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (3,4,7,8)

def clause107 : Clause := [(relation107.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   clause70_holds S hs,
   clause71_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   clause88_holds S hs,
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   clause97_holds S hs,
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 55, 46],⟨areaIndex (1,4,7),false,(323043/500000)⟩⟩, .regular ⟨.polynomial 1,[14, 46, 31],⟨areaIndex (0,1,8),false,(323043/500000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 46, 59, 54, 13],⟨areaIndex (0,1,9),true,(146509/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 47, 0, 50, 16],⟨areaIndex (0,5,9),true,(93941/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 44, 53, 48, 13],⟨areaIndex (0,4,7),true,(11573/100000)⟩⟩, .regular ⟨.polynomial 5,[63, 28, 59, 41, 12],⟨areaIndex (0,2,9),true,(11799/125000)⟩⟩,
   .regular ⟨.polynomial 5,[64, 29, 60, 42, 16],⟨areaIndex (1,2,4),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 6,[64, 30, 51, 0, 18],⟨areaIndex (1,4,9),true,(6253/40000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 39, 3, 40, 21],⟨areaIndex (4,5,7),true,(127707/1000000)⟩⟩, .regular ⟨.polynomial 8,[66, 25, 4, 39, 8],⟨areaIndex (0,4,8),true,(23311/200000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 26, 40, 1, 9],⟨areaIndex (4,5,8),true,(118279/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 30, 55, 38, 20],⟨areaIndex (2,4,9),true,(23443/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(23443/250000)⟩, ⟨areaIndex (4,5,8),true,(118279/1000000)⟩, ⟨areaIndex (0,4,8),true,(23311/200000)⟩,
   ⟨areaIndex (4,5,7),true,(127707/1000000)⟩, ⟨areaIndex (1,4,9),true,(6253/40000)⟩, ⟨areaIndex (1,2,4),true,(52731/500000)⟩,
   ⟨areaIndex (0,2,9),true,(11799/125000)⟩, ⟨areaIndex (0,4,7),true,(11573/100000)⟩, ⟨areaIndex (0,5,9),true,(93941/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(146509/1000000)⟩, ⟨areaIndex (0,1,8),false,(323043/500000)⟩, ⟨areaIndex (1,4,7),false,(323043/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[3, 70, 34, 69, 37, 68, 15],⟨areaIndex (0,1,7),true,(14523/125000)⟩⟩, .regular ⟨.polynomial 12,[51, 8, 35, 70, 50, 60, 24],⟨areaIndex (1,5,7),true,(95287/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 55, 0, 4, 45, 56, 12],⟨areaIndex (4,5,7),true,(157247/1000000)⟩⟩, .regular ⟨.polynomial 14,[68, 46, 37, 72, 58, 8, 21],⟨areaIndex (0,2,7),true,(28459/250000)⟩⟩,
   .regular ⟨.polynomial 15,[66, 47, 59, 51, 65, 48, 29],⟨areaIndex (3,5,7),true,(125263/1000000)⟩⟩, .regular ⟨.polynomial 16,[67, 47, 35, 74, 59, 52, 23],⟨areaIndex (0,3,8),true,(98667/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 10, 58, 53, 66, 49, 31],⟨areaIndex (3,7,9),true,(25507/200000)⟩⟩, .regular ⟨.polynomial 18,[76, 46, 63, 58, 16, 48, 31],⟨areaIndex (1,4,9),true,(81971/500000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 42, 41, 73, 69, 46, 24],⟨areaIndex (0,4,7),true,(24497/200000)⟩⟩, .regular ⟨.polynomial 20,[56, 43, 42, 59, 52, 49, 24],⟨areaIndex (1,3,7),true,(88381/500000)⟩⟩,
   .regular ⟨.polynomial 21,[53, 40, 38, 56, 52, 5, 23],⟨areaIndex (1,7,8),true,(65303/500000)⟩⟩, .regular ⟨.polynomial 22,[48, 41, 39, 51, 47, 6, 24],⟨areaIndex (2,7,8),true,(65303/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(65303/500000)⟩, ⟨areaIndex (1,7,8),true,(65303/500000)⟩, ⟨areaIndex (1,3,7),true,(88381/500000)⟩,
   ⟨areaIndex (0,4,7),true,(24497/200000)⟩, ⟨areaIndex (1,4,9),true,(81971/500000)⟩, ⟨areaIndex (3,7,9),true,(25507/200000)⟩,
   ⟨areaIndex (0,3,8),true,(98667/1000000)⟩, ⟨areaIndex (3,5,7),true,(125263/1000000)⟩, ⟨areaIndex (0,2,7),true,(28459/250000)⟩,
   ⟨areaIndex (4,5,7),true,(157247/1000000)⟩, ⟨areaIndex (1,5,7),true,(95287/1000000)⟩, ⟨areaIndex (0,1,7),true,(14523/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[56, 73, 71, 2, 80, 45, 37],⟨areaIndex (3,5,7),true,(25701/200000)⟩⟩, .regular ⟨.polynomial 24,[83, 10, 18, 68, 82, 47, 36],⟨areaIndex (1,5,7),true,(12623/125000)⟩⟩,
   .regular ⟨.polynomial 25,[58, 67, 73, 3, 82, 42, 39],⟨areaIndex (5,7,8),true,(51279/500000)⟩⟩, .regular ⟨.polynomial 26,[40, 17, 57],⟨areaIndex (0,1,8),false,(622531/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 69, 5],⟨areaIndex (0,1,8),true,(33979/100000)⟩⟩, .regular ⟨.polynomial 28,[78, 69, 10],⟨areaIndex (0,3,9),true,(62707/200000)⟩⟩,
   .regular ⟨.polynomial 29,[60, 7, 46],⟨areaIndex (1,4,7),true,(158303/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 8, 4],⟨areaIndex (1,5,8),true,(83537/250000)⟩⟩,
   .regular ⟨.polynomial 31,[56, 8, 48],⟨areaIndex (2,4,7),true,(158303/500000)⟩⟩, .regular ⟨.polynomial 32,[53, 51, 22],⟨areaIndex (3,4,5),true,(304279/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0],⟨areaIndex (2,3,5),false,(695721/1000000)⟩⟩, .regular ⟨.polynomial 34,[61],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(695721/1000000)⟩, ⟨areaIndex (3,4,5),true,(304279/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(158303/500000)⟩, ⟨areaIndex (1,5,8),true,(83537/250000)⟩, ⟨areaIndex (1,4,7),true,(158303/500000)⟩,
   ⟨areaIndex (0,3,9),true,(62707/200000)⟩, ⟨areaIndex (0,1,8),true,(33979/100000)⟩, ⟨areaIndex (0,1,8),false,(622531/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(51279/500000)⟩, ⟨areaIndex (1,5,7),true,(12623/125000)⟩, ⟨areaIndex (3,5,7),true,(25701/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[50, 14, 85, 23, 78, 4, 54],⟨areaIndex (5,7,8),true,(59337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[50, 6, 16, 24, 7, 70, 56],⟨areaIndex (3,7,9),true,(11057/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,4,9, true⟩,[51, 7, 17, 25, 82, 18],⟨areaIndex (4,7,9),true,(288197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[52, 69, 29, 10, 54, 46],⟨areaIndex (1,2,8),false,(652321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[53, 70, 30, 11, 84, 20],⟨areaIndex (4,8,9),true,(10053/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, true⟩,[13, 18, 82, 28, 98, 31],⟨areaIndex (0,4,7),true,(125429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,2, true⟩,[14, 19, 83, 29, 57, 2],⟨areaIndex (1,2,7),false,(11071/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[15, 20, 84, 30, 90, 75, 32],⟨areaIndex (4,5,7),true,(187501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[52, 5, 84, 2, 102, 37, 80],⟨areaIndex (1,2,7),true,(23579/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[51, 1, 19, 14, 84, 74, 73],⟨areaIndex (2,3,7),true,(26503/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[11, 21, 68, 0, 75, 49],⟨areaIndex (2,4,7),false,(584649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[12, 22, 69, 1, 11, 48],⟨areaIndex (3,4,7),false,(227309/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(227309/500000)⟩, ⟨areaIndex (2,4,7),false,(584649/1000000)⟩, ⟨areaIndex (2,3,7),true,(26503/125000)⟩,
   ⟨areaIndex (1,2,7),true,(23579/250000)⟩, ⟨areaIndex (4,5,7),true,(187501/1000000)⟩, ⟨areaIndex (1,2,7),false,(11071/20000)⟩,
   ⟨areaIndex (0,4,7),true,(125429/1000000)⟩, ⟨areaIndex (4,8,9),true,(10053/100000)⟩, ⟨areaIndex (1,2,8),false,(652321/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(288197/1000000)⟩, ⟨areaIndex (3,7,9),true,(11057/62500)⟩, ⟨areaIndex (5,7,8),true,(59337/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[13, 23, 70, 2, 50, 67, 48],⟨areaIndex (4,7,9),false,(655219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[52, 5, 71, 16, 107, 106, 105],⟨areaIndex (0,1,7),true,(78219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 66, 26, 74, 104, 8],⟨areaIndex (0,4,8),true,(65173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,1,2, true⟩,[4, 67, 27, 75, 58, 8],⟨areaIndex (1,2,8),false,(616763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[5, 68, 28, 76, 78, 8],⟨areaIndex (4,5,8),true,(7011/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[54, 0, 71, 73, 102, 11, 96],⟨areaIndex (0,7,8),true,(98163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[6, 70, 71, 74, 16, 15],⟨areaIndex (7,8,9),true,(47573/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 0, 14, 71, 102, 98, 51],⟨areaIndex (0,5,8),true,(93133/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 72],⟨areaIndex (0,1,4),true,(698013/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 73],⟨areaIndex (0,2,4),true,(698013/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 74],⟨areaIndex (0,4,9),true,(698013/1000000)⟩⟩, .regular ⟨.polynomial 38,[75, 22],⟨areaIndex (1,4,5),true,(179631/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(179631/250000)⟩, ⟨areaIndex (0,4,9),true,(698013/1000000)⟩, ⟨areaIndex (0,2,4),true,(698013/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(698013/1000000)⟩, ⟨areaIndex (0,5,8),true,(93133/1000000)⟩, ⟨areaIndex (7,8,9),true,(47573/500000)⟩,
   ⟨areaIndex (0,7,8),true,(98163/1000000)⟩, ⟨areaIndex (4,5,8),true,(7011/50000)⟩, ⟨areaIndex (1,2,8),false,(616763/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(65173/500000)⟩, ⟨areaIndex (0,1,7),true,(78219/500000)⟩, ⟨areaIndex (4,7,9),false,(655219/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[76, 23],⟨areaIndex (2,4,5),true,(179631/250000)⟩⟩, .regular ⟨.polynomial 0,[74, 11, 30],⟨areaIndex (0,4,7),false,(179521/500000)⟩⟩,
   .regular ⟨.polynomial 0,[75, 12, 20],⟨areaIndex (1,4,7),false,(550219/1000000)⟩⟩, .regular ⟨.polynomial 1,[76, 12, 93],⟨areaIndex (0,1,8),false,(30437/50000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 113, 18],⟨areaIndex (0,2,3),true,(20943/50000)⟩⟩, .regular ⟨.polynomial 41,[47, 14, 85],⟨areaIndex (0,3,4),true,(322013/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[115, 106, 28],⟨areaIndex (0,3,9),true,(11341/31250)⟩⟩, .regular ⟨.polynomial 43,[21, 89, 42],⟨areaIndex (2,3,5),true,(433529/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[90, 44, 31],⟨areaIndex (2,5,8),true,(8557/25000)⟩⟩, .regular ⟨.polynomial 45,[89, 87, 16],⟨areaIndex (3,4,5),true,(16311/50000)⟩⟩,
   .regular ⟨.polynomial 2,[128, 11, 13, 64, 81],⟨areaIndex (0,1,9),true,(148459/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 17, 21, 20, 7],⟨areaIndex (0,4,7),true,(29211/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(29211/200000)⟩, ⟨areaIndex (0,1,9),true,(148459/1000000)⟩, ⟨areaIndex (3,4,5),true,(16311/50000)⟩,
   ⟨areaIndex (2,5,8),true,(8557/25000)⟩, ⟨areaIndex (2,3,5),true,(433529/1000000)⟩, ⟨areaIndex (0,3,9),true,(11341/31250)⟩,
   ⟨areaIndex (0,3,4),true,(322013/1000000)⟩, ⟨areaIndex (0,2,3),true,(20943/50000)⟩, ⟨areaIndex (0,1,8),false,(30437/50000)⟩,
   ⟨areaIndex (1,4,7),false,(550219/1000000)⟩, ⟨areaIndex (0,4,7),false,(179521/500000)⟩, ⟨areaIndex (2,4,5),true,(179631/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[6, 115, 121, 119, 10],⟨areaIndex (0,3,5),true,(107497/1000000)⟩⟩, .regular ⟨.polynomial 48,[84, 38, 126, 102, 12],⟨areaIndex (0,2,3),false,(837707/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[113, 13, 112, 103, 39],⟨areaIndex (1,2,4),true,(111947/1000000)⟩⟩, .regular ⟨.polynomial 50,[113, 63, 111, 14, 82],⟨areaIndex (2,5,9),true,(48713/500000)⟩⟩,
   .regular ⟨.polynomial 51,[105, 0, 103, 15, 41],⟨areaIndex (2,4,9),true,(112703/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 96, 104, 7, 41],⟨areaIndex (3,5,9),true,(28863/125000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 108, 27, 3, 91],⟨areaIndex (2,4,8),true,(95551/1000000)⟩⟩, .regular ⟨.polynomial 6,[22, 2, 20, 4, 90],⟨areaIndex (1,4,9),true,(22247/125000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 96, 8, 110, 17],⟨areaIndex (0,4,8),true,(142667/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 1, 22, 50, 94],⟨areaIndex (4,7,9),true,(296831/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 2, 23, 112, 95],⟨areaIndex (4,8,9),true,(10853/100000)⟩⟩, .regular ⟨.polynomial 56,[23, 102, 3, 13, 83],⟨areaIndex (1,3,4),true,(73907/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(73907/500000)⟩, ⟨areaIndex (4,8,9),true,(10853/100000)⟩, ⟨areaIndex (4,7,9),true,(296831/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(142667/1000000)⟩, ⟨areaIndex (1,4,9),true,(22247/125000)⟩, ⟨areaIndex (2,4,8),true,(95551/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(28863/125000)⟩, ⟨areaIndex (2,4,9),true,(112703/1000000)⟩, ⟨areaIndex (2,5,9),true,(48713/500000)⟩,
   ⟨areaIndex (1,2,4),true,(111947/1000000)⟩, ⟨areaIndex (0,2,3),false,(837707/1000000)⟩, ⟨areaIndex (0,3,5),true,(107497/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[24, 100, 114, 40, 21],⟨areaIndex (4,5,8),true,(153139/1000000)⟩⟩, .regular ⟨.polynomial 57,[24, 104, 8, 15, 85],⟨areaIndex (2,3,4),true,(122611/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 9, 27, 122, 91],⟨areaIndex (0,2,9),true,(96433/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 33, 61, 6, 56, 31, 23],⟨areaIndex (4,5,7),true,(187971/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[141, 57, 110, 31, 131, 13, 94],⟨areaIndex (0,2,7),true,(59457/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 58, 132, 5, 138, 29, 102],⟨areaIndex (3,5,7),true,(13773/100000)⟩⟩,
   .regular ⟨.polynomial 59,[25, 59, 4, 40, 24, 45, 101],⟨areaIndex (1,3,7),true,(51689/250000)⟩⟩, .regular ⟨.polynomial 19,[25, 113, 112, 144, 140, 30, 56],⟨areaIndex (0,4,7),true,(44097/250000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 110, 108, 126, 122, 2, 93],⟨areaIndex (1,7,8),true,(138579/1000000)⟩⟩, .regular ⟨.polynomial 22,[60, 111, 109, 25, 14, 3, 94],⟨areaIndex (2,7,8),true,(141979/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[110, 16, 11, 4, 12, 112, 95],⟨areaIndex (7,8,9),true,(54813/500000)⟩⟩, .regular ⟨.polynomial 61,[22, 12, 113, 36, 39, 114, 95],⟨areaIndex (0,3,8),true,(3153/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3153/31250)⟩, ⟨areaIndex (7,8,9),true,(54813/500000)⟩, ⟨areaIndex (2,7,8),true,(141979/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(138579/1000000)⟩, ⟨areaIndex (0,4,7),true,(44097/250000)⟩, ⟨areaIndex (1,3,7),true,(51689/250000)⟩,
   ⟨areaIndex (3,5,7),true,(13773/100000)⟩, ⟨areaIndex (0,2,7),true,(59457/500000)⟩, ⟨areaIndex (4,5,7),true,(187971/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(96433/1000000)⟩, ⟨areaIndex (2,3,4),true,(122611/1000000)⟩, ⟨areaIndex (4,5,8),true,(153139/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[154, 8, 21, 139, 39, 118, 107],⟨areaIndex (1,5,7),true,(13167/125000)⟩⟩, .regular ⟨.polynomial 62,[116, 28, 20, 115, 124, 12, 61],⟨areaIndex (5,8,9),true,(184821/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[111, 48, 6],⟨areaIndex (1,4,7),false,(24963/50000)⟩⟩, .regular ⟨.polynomial 26,[112, 18, 129],⟨areaIndex (0,1,8),false,(596419/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[50, 46, 7],⟨areaIndex (0,1,8),true,(19659/50000)⟩⟩, .regular ⟨.polynomial 64,[12, 150, 55],⟨areaIndex (0,2,3),true,(211969/500000)⟩⟩,
   .regular ⟨.polynomial 65,[21, 110, 19],⟨areaIndex (0,8,9),false,(628867/1000000)⟩⟩, .regular ⟨.polynomial 66,[12, 6, 13],⟨areaIndex (1,3,5),true,(224911/500000)⟩⟩,
   .regular ⟨.polynomial 29,[134, 11, 120],⟨areaIndex (1,4,7),true,(324579/1000000)⟩⟩, .regular ⟨.polynomial 67,[59, 127, 15],⟨areaIndex (2,3,5),true,(221377/500000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 12, 122],⟨areaIndex (2,4,7),true,(33053/100000)⟩⟩, .regular ⟨.polynomial 68,[129, 13, 70],⟨areaIndex (2,5,8),true,(353653/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(353653/1000000)⟩, ⟨areaIndex (2,4,7),true,(33053/100000)⟩, ⟨areaIndex (2,3,5),true,(221377/500000)⟩,
   ⟨areaIndex (1,4,7),true,(324579/1000000)⟩, ⟨areaIndex (1,3,5),true,(224911/500000)⟩, ⟨areaIndex (0,8,9),false,(628867/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(211969/500000)⟩, ⟨areaIndex (0,1,8),true,(19659/50000)⟩, ⟨areaIndex (0,1,8),false,(596419/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(24963/50000)⟩, ⟨areaIndex (5,8,9),true,(184821/1000000)⟩, ⟨areaIndex (1,5,7),true,(13167/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[128, 126, 23],⟨areaIndex (3,4,5),true,(339139/1000000)⟩⟩, .regular ⟨.polynomial 69,[125, 26, 14],⟨areaIndex (4,7,9),true,(77789/250000)⟩⟩,
   .support 70 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 7] ⟨areaIndex (0,1,9),true,(151481/1000000)⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,5),false,(660861/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (3,4,5),false,(278623/500000)⟩⟩, .regular ⟨.polynomial 34,[27],⟨areaIndex (2,4,5),false,(877389/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[53],⟨areaIndex (2,3,4),false,(70369/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,9, true⟩,[128, 10, 23, 65, 4, 123],⟨areaIndex (0,7,9),false,(3181/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[129, 11, 24, 66, 14, 155, 30],⟨areaIndex (2,3,7),true,(113829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[130, 12, 25, 67, 50, 150, 136],⟨areaIndex (3,7,9),true,(99143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[131, 148, 37, 17, 60, 43],⟨areaIndex (2,4,8),true,(97209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,2, true⟩,[19, 26, 65, 69, 134, 67],⟨areaIndex (1,2,7),false,(266011/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(266011/500000)⟩, ⟨areaIndex (2,4,8),true,(97209/1000000)⟩, ⟨areaIndex (3,7,9),true,(99143/500000)⟩,
   ⟨areaIndex (2,3,7),true,(113829/500000)⟩, ⟨areaIndex (0,7,9),false,(3181/10000)⟩, ⟨areaIndex (2,3,4),false,(70369/250000)⟩,
   ⟨areaIndex (2,4,5),false,(877389/1000000)⟩, ⟨areaIndex (3,4,5),false,(278623/500000)⟩, ⟨areaIndex (2,3,5),false,(660861/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(151481/1000000)⟩, ⟨areaIndex (4,7,9),true,(77789/250000)⟩, ⟨areaIndex (3,4,5),true,(339139/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[20, 27, 66, 70, 167, 60, 35],⟨areaIndex (4,5,7),true,(211727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[47, 4, 170, 32, 65, 13, 139],⟨areaIndex (5,7,8),true,(121973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[130, 12, 162, 30, 180, 47, 158],⟨areaIndex (1,2,7),true,(47501/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,0,4, true⟩,[24, 139, 30, 153, 66, 31],⟨areaIndex (0,4,8),true,(162879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,7), 8,0,9, true⟩,[25, 140, 31, 154, 13, 132, 8],⟨areaIndex (0,8,9),false,(583233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,1,2, true⟩,[26, 141, 32, 155, 132, 5],⟨areaIndex (1,2,8),false,(585623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,7), 8,4,5, false⟩,[27, 142, 33, 156, 66, 5],⟨areaIndex (4,5,8),true,(173283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[15, 37, 149, 10, 15],⟨areaIndex (2,3,7),false,(430131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[16, 38, 150, 11, 42, 14],⟨areaIndex (2,4,7),false,(553807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[17, 39, 151, 12, 14, 16],⟨areaIndex (3,4,7),false,(84271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[16, 9, 152, 23, 188, 73, 186],⟨areaIndex (0,1,7),true,(157129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[18, 4, 149, 151, 180, 39, 174],⟨areaIndex (0,7,8),true,(26729/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26729/250000)⟩, ⟨areaIndex (0,1,7),true,(157129/1000000)⟩, ⟨areaIndex (3,4,7),false,(84271/200000)⟩,
   ⟨areaIndex (2,4,7),false,(553807/1000000)⟩, ⟨areaIndex (2,3,7),false,(430131/1000000)⟩, ⟨areaIndex (4,5,8),true,(173283/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(585623/1000000)⟩, ⟨areaIndex (0,8,9),false,(583233/1000000)⟩, ⟨areaIndex (0,4,8),true,(162879/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47501/500000)⟩, ⟨areaIndex (5,7,8),true,(121973/1000000)⟩, ⟨areaIndex (4,5,7),true,(211727/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 148, 149, 152, 59, 179, 175],⟨areaIndex (0,5,8),true,(96199/1000000)⟩⟩, .support 71 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (49/25)⟩ [5, 13] ⟨areaIndex (1,2,3),false,(118077/200000)⟩,
   .regular ⟨.polynomial 35,[2, 150],⟨areaIndex (0,1,4),true,(353383/500000)⟩⟩, .regular ⟨.polynomial 36,[3, 151],⟨areaIndex (0,2,4),true,(353383/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 152],⟨areaIndex (0,4,9),true,(353383/500000)⟩⟩, .regular ⟨.polynomial 38,[153, 15],⟨areaIndex (1,4,5),true,(721823/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[154, 16],⟨areaIndex (2,4,5),true,(721823/1000000)⟩⟩, .regular ⟨.polynomial 72,[8, 188, 48],⟨areaIndex (0,1,3),true,(91377/200000)⟩⟩,
   .regular ⟨.polynomial 0,[153, 9, 35],⟨areaIndex (0,4,7),false,(175189/500000)⟩⟩, .regular ⟨.polynomial 0,[154, 10, 49],⟨areaIndex (1,4,7),false,(498569/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[155, 18, 172],⟨areaIndex (0,1,8),false,(576207/1000000)⟩⟩, .regular ⟨.polynomial 41,[47, 19, 163],⟨areaIndex (0,3,4),true,(14271/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(14271/40000)⟩, ⟨areaIndex (0,1,8),false,(576207/1000000)⟩, ⟨areaIndex (1,4,7),false,(498569/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(175189/500000)⟩, ⟨areaIndex (0,1,3),true,(91377/200000)⟩, ⟨areaIndex (2,4,5),true,(721823/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(721823/1000000)⟩, ⟨areaIndex (0,4,9),true,(353383/500000)⟩, ⟨areaIndex (0,2,4),true,(353383/500000)⟩,
   ⟨areaIndex (0,1,4),true,(353383/500000)⟩, ⟨areaIndex (1,2,3),false,(118077/200000)⟩, ⟨areaIndex (0,5,8),true,(96199/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[193, 184, 26],⟨areaIndex (0,3,9),true,(192143/500000)⟩⟩, .regular ⟨.polynomial 43,[28, 167, 55],⟨areaIndex (2,3,5),true,(114597/250000)⟩⟩,
   .regular ⟨.polynomial 73,[27, 52, 162],⟨areaIndex (2,4,7),true,(83047/250000)⟩⟩, .regular ⟨.polynomial 44,[169, 53, 25],⟨areaIndex (2,5,8),true,(44619/125000)⟩⟩,
   .regular ⟨.polynomial 45,[168, 166, 21],⟨areaIndex (3,4,5),true,(359283/1000000)⟩⟩, .regular ⟨.polynomial 74,[22, 66, 51],⟨areaIndex (4,5,9),true,(233317/500000)⟩⟩,
   .regular ⟨.polynomial 2,[208, 13, 15, 63, 161],⟨areaIndex (0,1,9),true,(75979/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 194, 200, 198, 10],⟨areaIndex (0,3,5),true,(59691/500000)⟩⟩,
   .regular ⟨.polynomial 75,[210, 14, 208, 77, 165],⟨areaIndex (1,2,5),true,(23297/250000)⟩⟩, .regular ⟨.polynomial 48,[164, 41, 206, 67, 14],⟨areaIndex (0,2,3),false,(158171/200000)⟩⟩,
   .regular ⟨.polynomial 49,[193, 15, 1, 68, 42],⟨areaIndex (1,2,4),true,(29717/250000)⟩⟩, .regular ⟨.polynomial 50,[2, 78, 191, 16, 162],⟨areaIndex (2,5,9),true,(100119/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(100119/1000000)⟩, ⟨areaIndex (1,2,4),true,(29717/250000)⟩, ⟨areaIndex (0,2,3),false,(158171/200000)⟩,
   ⟨areaIndex (1,2,5),true,(23297/250000)⟩, ⟨areaIndex (0,3,5),true,(59691/500000)⟩, ⟨areaIndex (0,1,9),true,(75979/500000)⟩,
   ⟨areaIndex (4,5,9),true,(233317/500000)⟩, ⟨areaIndex (3,4,5),true,(359283/1000000)⟩, ⟨areaIndex (2,5,8),true,(44619/125000)⟩,
   ⟨areaIndex (2,4,7),true,(83047/250000)⟩, ⟨areaIndex (2,3,5),true,(114597/250000)⟩, ⟨areaIndex (0,3,9),true,(192143/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[70, 0, 183, 17, 44],⟨areaIndex (2,4,9),true,(60077/500000)⟩⟩, .regular ⟨.polynomial 76,[17, 184, 12, 196, 3],⟨areaIndex (1,3,9),true,(24729/250000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 177, 185, 9, 43],⟨areaIndex (3,5,9),true,(270159/1000000)⟩⟩, .regular ⟨.polynomial 53,[23, 189, 35, 4, 172],⟨areaIndex (2,4,8),true,(102261/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 3, 23, 5, 171],⟨areaIndex (1,4,9),true,(191737/1000000)⟩⟩, .regular ⟨.polynomial 8,[26, 177, 69, 191, 19],⟨areaIndex (0,4,8),true,(82369/500000)⟩⟩,
   .regular ⟨.polynomial 54,[70, 1, 25, 57, 175],⟨areaIndex (4,7,9),true,(316339/1000000)⟩⟩, .regular ⟨.polynomial 55,[1, 2, 26, 193, 176],⟨areaIndex (4,8,9),true,(116953/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 183, 3, 15, 164],⟨areaIndex (1,3,4),true,(80497/500000)⟩⟩, .regular ⟨.polynomial 9,[27, 181, 195, 44, 23],⟨areaIndex (4,5,8),true,(87069/500000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 185, 9, 17, 166],⟨areaIndex (2,3,4),true,(130553/1000000)⟩⟩, .regular ⟨.polynomial 57,[52, 167, 28, 186, 18],⟨areaIndex (2,4,9),false,(9501/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(9501/20000)⟩, ⟨areaIndex (2,3,4),true,(130553/1000000)⟩, ⟨areaIndex (4,5,8),true,(87069/500000)⟩,
   ⟨areaIndex (1,3,4),true,(80497/500000)⟩, ⟨areaIndex (4,8,9),true,(116953/1000000)⟩, ⟨areaIndex (4,7,9),true,(316339/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(82369/500000)⟩, ⟨areaIndex (1,4,9),true,(191737/1000000)⟩, ⟨areaIndex (2,4,8),true,(102261/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(270159/1000000)⟩, ⟨areaIndex (1,3,9),true,(24729/250000)⟩, ⟨areaIndex (2,4,9),true,(60077/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[17, 11, 31, 204, 173],⟨areaIndex (0,2,9),true,(49599/500000)⟩⟩, .regular ⟨.polynomial 13,[31, 37, 72, 7, 64, 36, 26],⟨areaIndex (4,5,7),true,(682/3125)⟩⟩,
   .regular ⟨.polynomial 14,[223, 65, 192, 35, 213, 15, 176],⟨areaIndex (0,2,7),true,(12141/100000)⟩⟩, .regular ⟨.polynomial 15,[19, 66, 214, 6, 220, 33, 184],⟨areaIndex (3,5,7),true,(72619/500000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 228, 35, 19, 3, 34, 183],⟨areaIndex (1,5,9),true,(33741/200000)⟩⟩, .regular ⟨.polynomial 78,[6, 76, 24, 50, 27, 68, 59],⟨areaIndex (1,3,7),true,(224151/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[36, 201, 24, 213, 1, 7, 62],⟨areaIndex (1,4,9),true,(200573/1000000)⟩⟩, .regular ⟨.polynomial 19,[31, 197, 196, 228, 224, 36, 63],⟨areaIndex (0,4,7),true,(23881/125000)⟩⟩,
   .regular ⟨.polynomial 21,[71, 194, 192, 72, 206, 4, 63],⟨areaIndex (1,7,8),true,(3837/25000)⟩⟩, .regular ⟨.polynomial 22,[30, 195, 193, 31, 17, 5, 64],⟨areaIndex (2,7,8),true,(158593/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[194, 19, 14, 6, 15, 196, 65],⟨areaIndex (7,8,9),true,(32091/250000)⟩⟩, .regular ⟨.polynomial 61,[27, 15, 197, 42, 46, 198, 179],⟨areaIndex (0,3,8),true,(52457/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(52457/500000)⟩, ⟨areaIndex (7,8,9),true,(32091/250000)⟩, ⟨areaIndex (2,7,8),true,(158593/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(3837/25000)⟩, ⟨areaIndex (0,4,7),true,(23881/125000)⟩, ⟨areaIndex (1,4,9),true,(200573/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(224151/1000000)⟩, ⟨areaIndex (1,5,9),true,(33741/200000)⟩, ⟨areaIndex (3,5,7),true,(72619/500000)⟩,
   ⟨areaIndex (0,2,7),true,(12141/100000)⟩, ⟨areaIndex (4,5,7),true,(682/3125)⟩, ⟨areaIndex (0,2,9),true,(49599/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[238, 10, 25, 223, 45, 202, 191],⟨areaIndex (1,5,7),true,(22037/200000)⟩⟩, .regular ⟨.polynomial 62,[200, 33, 24, 199, 208, 15, 66],⟨areaIndex (5,8,9),true,(215171/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[195, 51, 6],⟨areaIndex (1,4,7),false,(483909/1000000)⟩⟩, .regular ⟨.polynomial 26,[196, 21, 213],⟨areaIndex (0,1,8),false,(143587/250000)⟩⟩,
   .regular ⟨.polynomial 27,[53, 52, 7],⟨areaIndex (0,1,8),true,(16701/40000)⟩⟩, .regular ⟨.polynomial 64,[14, 234, 68],⟨areaIndex (0,2,3),true,(110517/250000)⟩⟩,
   .regular ⟨.polynomial 80,[197, 49, 18],⟨areaIndex (0,2,9),false,(324673/500000)⟩⟩, .regular ⟨.polynomial 81,[67, 82, 58],⟨areaIndex (1,2,4),false,(609/800)⟩⟩,
   .regular ⟨.polynomial 66,[14, 7, 16],⟨areaIndex (1,3,5),true,(239787/500000)⟩⟩, .regular ⟨.polynomial 29,[219, 12, 205],⟨areaIndex (1,4,7),true,(8487/25000)⟩⟩,
   .regular ⟨.polynomial 67,[73, 212, 18],⟨areaIndex (2,3,5),true,(58237/125000)⟩⟩, .regular ⟨.polynomial 31,[31, 13, 207],⟨areaIndex (2,4,7),true,(176927/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(176927/500000)⟩, ⟨areaIndex (2,3,5),true,(58237/125000)⟩, ⟨areaIndex (1,4,7),true,(8487/25000)⟩,
   ⟨areaIndex (1,3,5),true,(239787/500000)⟩, ⟨areaIndex (1,2,4),false,(609/800)⟩, ⟨areaIndex (0,2,9),false,(324673/500000)⟩,
   ⟨areaIndex (0,2,3),true,(110517/250000)⟩, ⟨areaIndex (0,1,8),true,(16701/40000)⟩, ⟨areaIndex (0,1,8),false,(143587/250000)⟩,
   ⟨areaIndex (1,4,7),false,(483909/1000000)⟩, ⟨areaIndex (5,8,9),true,(215171/1000000)⟩, ⟨areaIndex (1,5,7),true,(22037/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 68,[214, 14, 70],⟨areaIndex (2,5,8),true,(186783/500000)⟩⟩, .regular ⟨.polynomial 32,[213, 211, 27],⟨areaIndex (3,4,5),true,(180069/500000)⟩⟩,
   .regular ⟨.polynomial 69,[210, 30, 15],⟨areaIndex (4,7,9),true,(338317/1000000)⟩⟩, .support 70 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [10, 70] ⟨areaIndex (0,1,9),true,(35897/200000)⟩,
   .regular ⟨.polynomial 82,[62],⟨areaIndex (0,1,2),false,(118077/200000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,5),false,(319931/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (3,4,5),false,(66763/125000)⟩⟩, .regular ⟨.polynomial 34,[32],⟨areaIndex (2,4,5),false,(869447/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[61],⟨areaIndex (2,3,4),false,(278177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[214, 11, 25, 70, 259, 212],⟨areaIndex (0,2,7),false,(59591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[215, 12, 26, 71, 16, 241, 35],⟨areaIndex (2,3,7),true,(121253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[216, 13, 27, 72, 58, 45, 222],⟨areaIndex (3,7,9),true,(213199/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(213199/1000000)⟩, ⟨areaIndex (2,3,7),true,(121253/500000)⟩, ⟨areaIndex (0,2,7),false,(59591/200000)⟩,
   ⟨areaIndex (2,3,4),false,(278177/1000000)⟩, ⟨areaIndex (2,4,5),false,(869447/1000000)⟩, ⟨areaIndex (3,4,5),false,(66763/125000)⟩,
   ⟨areaIndex (2,3,5),false,(319931/500000)⟩, ⟨areaIndex (0,1,2),false,(118077/200000)⟩, ⟨areaIndex (0,1,9),true,(35897/200000)⟩,
   ⟨areaIndex (4,7,9),true,(338317/1000000)⟩, ⟨areaIndex (3,4,5),true,(180069/500000)⟩, ⟨areaIndex (2,5,8),true,(186783/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[217, 234, 42, 19, 68, 49],⟨areaIndex (2,4,8),true,(102527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[218, 235, 43, 20, 68, 30],⟨areaIndex (4,8,9),true,(118703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,2, true⟩,[22, 29, 74, 75, 9, 80],⟨areaIndex (1,2,7),false,(479181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[23, 30, 75, 76, 254, 69, 41],⟨areaIndex (4,5,7),true,(116127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[54, 5, 257, 37, 75, 15, 226],⟨areaIndex (5,7,8),true,(126973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[220, 17, 33, 38, 22, 41],⟨areaIndex (2,7,9),false,(19381/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[218, 15, 250, 34, 268, 55, 246],⟨areaIndex (1,2,7),true,(95733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,0,2, true⟩,[28, 227, 34, 241, 269, 222, 9],⟨areaIndex (0,2,8),false,(290899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,7), 8,0,4, true⟩,[29, 228, 35, 242, 77, 36],⟨areaIndex (0,4,8),true,(86273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,4,5, false⟩,[30, 229, 36, 243, 75, 5],⟨areaIndex (4,5,8),true,(183359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[16, 42, 236, 11, 16],⟨areaIndex (2,3,7),false,(50203/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[17, 43, 237, 12, 48, 15],⟨areaIndex (2,4,7),false,(263377/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(263377/500000)⟩, ⟨areaIndex (2,3,7),false,(50203/125000)⟩, ⟨areaIndex (4,5,8),true,(183359/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(86273/500000)⟩, ⟨areaIndex (0,2,8),false,(290899/500000)⟩, ⟨areaIndex (1,2,7),true,(95733/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(19381/40000)⟩, ⟨areaIndex (5,7,8),true,(126973/1000000)⟩, ⟨areaIndex (4,5,7),true,(116127/500000)⟩,
   ⟨areaIndex (1,2,7),false,(479181/1000000)⟩, ⟨areaIndex (4,8,9),true,(118703/1000000)⟩, ⟨areaIndex (2,4,8),true,(102527/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[18, 44, 238, 13, 15, 17],⟨areaIndex (3,4,7),false,(79677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[17, 9, 239, 25, 275, 82, 273],⟨areaIndex (0,1,7),true,(158651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,2,9, true⟩,[2, 234, 40, 13, 50, 8],⟨areaIndex (2,8,9),false,(12379/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[20, 5, 237, 239, 268, 43, 262],⟨areaIndex (0,7,8),true,(13759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 236, 237, 240, 68, 267, 263],⟨areaIndex (0,5,8),true,(49579/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[4, 237, 238, 241, 20, 6],⟨areaIndex (2,3,8),false,(279051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[5, 238, 239, 242, 18, 27],⟨areaIndex (7,8,9),true,(128747/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 239],⟨areaIndex (0,1,4),true,(354961/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 240],⟨areaIndex (0,2,4),true,(354961/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 241],⟨areaIndex (0,4,9),true,(354961/500000)⟩⟩,
   .regular ⟨.polynomial 38,[242, 17],⟨areaIndex (1,4,5),true,(726823/1000000)⟩⟩, .regular ⟨.polynomial 39,[243, 18],⟨areaIndex (2,4,5),true,(726823/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(726823/1000000)⟩, ⟨areaIndex (1,4,5),true,(726823/1000000)⟩, ⟨areaIndex (0,4,9),true,(354961/500000)⟩,
   ⟨areaIndex (0,2,4),true,(354961/500000)⟩, ⟨areaIndex (0,1,4),true,(354961/500000)⟩, ⟨areaIndex (7,8,9),true,(128747/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(279051/1000000)⟩, ⟨areaIndex (0,5,8),true,(49579/500000)⟩, ⟨areaIndex (0,7,8),true,(13759/125000)⟩,
   ⟨areaIndex (2,8,9),false,(12379/31250)⟩, ⟨areaIndex (0,1,7),true,(158651/1000000)⟩, ⟨areaIndex (3,4,7),false,(79677/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 0,[241, 10, 38],⟨areaIndex (0,4,7),false,(66791/200000)⟩⟩, .regular ⟨.polynomial 0,[242, 11, 53],⟨areaIndex (1,4,7),false,(482387/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[243, 17, 260],⟨areaIndex (0,1,8),false,(28327/50000)⟩⟩, .regular ⟨.polynomial 41,[51, 18, 251],⟨areaIndex (0,3,4),true,(18523/50000)⟩⟩,
   .regular ⟨.polynomial 42,[281, 272, 28],⟨areaIndex (0,3,9),true,(399199/1000000)⟩⟩, .regular ⟨.polynomial 43,[30, 255, 61],⟨areaIndex (2,3,5),true,(60093/125000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 56, 250],⟨areaIndex (2,4,7),true,(8853/25000)⟩⟩, .regular ⟨.polynomial 45,[255, 253, 21],⟨areaIndex (3,4,5),true,(369359/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[22, 30, 54],⟨areaIndex (4,5,9),true,(517233/1000000)⟩⟩, .regular ⟨.polynomial 83,[253, 31, 14],⟨areaIndex (4,7,9),true,(6809/20000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 281, 287, 285, 9],⟨areaIndex (0,3,5),true,(16133/125000)⟩⟩, .regular ⟨.polynomial 75,[297, 12, 295, 84, 252],⟨areaIndex (1,2,5),true,(2363/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(2363/25000)⟩, ⟨areaIndex (0,3,5),true,(16133/125000)⟩, ⟨areaIndex (4,7,9),true,(6809/20000)⟩,
   ⟨areaIndex (4,5,9),true,(517233/1000000)⟩, ⟨areaIndex (3,4,5),true,(369359/1000000)⟩, ⟨areaIndex (2,4,7),true,(8853/25000)⟩,
   ⟨areaIndex (2,3,5),true,(60093/125000)⟩, ⟨areaIndex (0,3,9),true,(399199/1000000)⟩, ⟨areaIndex (0,3,4),true,(18523/50000)⟩,
   ⟨areaIndex (0,1,8),false,(28327/50000)⟩, ⟨areaIndex (1,4,7),false,(482387/1000000)⟩, ⟨areaIndex (0,4,7),false,(66791/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[279, 12, 0, 73, 42],⟨areaIndex (1,2,4),true,(31231/250000)⟩⟩, .regular ⟨.polynomial 50,[1, 84, 277, 13, 53],⟨areaIndex (2,5,9),true,(3241/31250)⟩⟩,
   .regular ⟨.polynomial 51,[75, 0, 269, 14, 44],⟨areaIndex (2,4,9),true,(126799/1000000)⟩⟩, .regular ⟨.polynomial 84,[282, 84, 54, 270, 45],⟨areaIndex (1,3,9),true,(108969/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 263, 271, 8, 43],⟨areaIndex (3,5,9),true,(142103/500000)⟩⟩, .regular ⟨.polynomial 53,[20, 275, 32, 4, 258],⟨areaIndex (2,4,8),true,(105251/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[22, 3, 20, 5, 257],⟨areaIndex (1,4,9),true,(202827/1000000)⟩⟩, .regular ⟨.polynomial 8,[23, 263, 71, 277, 17],⟨areaIndex (0,4,8),true,(173699/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 1, 22, 278, 261],⟨areaIndex (4,8,9),true,(60843/500000)⟩⟩, .regular ⟨.polynomial 56,[22, 268, 2, 13, 249],⟨areaIndex (1,3,4),true,(4217/25000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 266, 280, 42, 20],⟨areaIndex (4,5,8),true,(184901/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 270, 8, 15, 251],⟨areaIndex (2,3,4),true,(135441/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(135441/1000000)⟩, ⟨areaIndex (4,5,8),true,(184901/1000000)⟩, ⟨areaIndex (1,3,4),true,(4217/25000)⟩,
   ⟨areaIndex (4,8,9),true,(60843/500000)⟩, ⟨areaIndex (0,4,8),true,(173699/1000000)⟩, ⟨areaIndex (1,4,9),true,(202827/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(105251/1000000)⟩, ⟨areaIndex (3,5,9),true,(142103/500000)⟩, ⟨areaIndex (1,3,9),true,(108969/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(126799/1000000)⟩, ⟨areaIndex (2,5,9),true,(3241/31250)⟩, ⟨areaIndex (1,2,4),true,(31231/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[51, 252, 24, 271, 16],⟨areaIndex (2,4,9),false,(226643/500000)⟩⟩, .regular ⟨.polynomial 13,[26, 33, 72, 5, 63, 32, 22],⟨areaIndex (4,5,7),true,(58603/250000)⟩⟩,
   .regular ⟨.polynomial 14,[307, 64, 276, 30, 297, 13, 260],⟨areaIndex (0,2,7),true,(24791/200000)⟩⟩, .regular ⟨.polynomial 15,[16, 65, 298, 5, 304, 28, 268],⟨areaIndex (3,5,7),true,(19093/125000)⟩⟩,
   .regular ⟨.polynomial 78,[4, 75, 20, 45, 22, 66, 56],⟨areaIndex (1,3,7),true,(122771/500000)⟩⟩, .regular ⟨.polynomial 85,[29, 61, 304, 293, 310, 10, 268],⟨areaIndex (1,5,9),true,(17929/100000)⟩⟩,
   .regular ⟨.polynomial 79,[31, 285, 21, 297, 0, 6, 60],⟨areaIndex (1,4,9),true,(109383/500000)⟩⟩, .regular ⟨.polynomial 19,[27, 281, 280, 312, 308, 31, 61],⟨areaIndex (0,4,7),true,(100017/500000)⟩⟩,
   .regular ⟨.polynomial 21,[70, 278, 276, 71, 290, 4, 61],⟨areaIndex (1,7,8),true,(42303/250000)⟩⟩, .regular ⟨.polynomial 22,[26, 279, 277, 27, 15, 5, 62],⟨areaIndex (2,7,8),true,(175469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[278, 17, 13, 6, 24, 280, 63],⟨areaIndex (7,8,9),true,(143567/1000000)⟩⟩, .regular ⟨.polynomial 61,[24, 14, 281, 37, 42, 282, 263],⟨areaIndex (0,3,8),true,(107651/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(107651/1000000)⟩, ⟨areaIndex (7,8,9),true,(143567/1000000)⟩, ⟨areaIndex (2,7,8),true,(175469/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(42303/250000)⟩, ⟨areaIndex (0,4,7),true,(100017/500000)⟩, ⟨areaIndex (1,4,9),true,(109383/500000)⟩,
   ⟨areaIndex (1,5,9),true,(17929/100000)⟩, ⟨areaIndex (1,3,7),true,(122771/500000)⟩, ⟨areaIndex (3,5,7),true,(19093/125000)⟩,
   ⟨areaIndex (0,2,7),true,(24791/200000)⟩, ⟨areaIndex (4,5,7),true,(58603/250000)⟩, ⟨areaIndex (2,4,9),false,(226643/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[322, 10, 23, 307, 40, 286, 275],⟨areaIndex (1,5,7),true,(3527/31250)⟩⟩, .regular ⟨.polynomial 63,[278, 47, 5],⟨areaIndex (1,4,7),false,(473401/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[279, 18, 296],⟨areaIndex (0,1,8),false,(565387/1000000)⟩⟩, .regular ⟨.polynomial 27,[49, 47, 6],⟨areaIndex (0,1,8),true,(87587/200000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 317, 65],⟨areaIndex (0,2,3),true,(459461/1000000)⟩⟩, .regular ⟨.polynomial 86,[57, 5, 47],⟨areaIndex (0,2,3),false,(376599/500000)⟩⟩,
   .regular ⟨.polynomial 80,[281, 44, 17],⟨areaIndex (0,2,9),false,(312213/500000)⟩⟩, .regular ⟨.polynomial 87,[11, 279, 311],⟨areaIndex (4,7,9),false,(58703/100000)⟩⟩,
   .regular ⟨.polynomial 81,[65, 82, 56],⟨areaIndex (1,2,4),false,(133291/200000)⟩⟩, .regular ⟨.polynomial 66,[16, 8, 17],⟨areaIndex (1,3,5),true,(10223/20000)⟩⟩,
   .regular ⟨.polynomial 29,[304, 13, 290],⟨areaIndex (1,4,7),true,(88803/250000)⟩⟩, .regular ⟨.polynomial 67,[72, 297, 19],⟨areaIndex (2,3,5),true,(1953/4000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(1953/4000)⟩, ⟨areaIndex (1,4,7),true,(88803/250000)⟩, ⟨areaIndex (1,3,5),true,(10223/20000)⟩,
   ⟨areaIndex (1,2,4),false,(133291/200000)⟩, ⟨areaIndex (4,7,9),false,(58703/100000)⟩, ⟨areaIndex (0,2,9),false,(312213/500000)⟩,
   ⟨areaIndex (0,2,3),false,(376599/500000)⟩, ⟨areaIndex (0,2,3),true,(459461/1000000)⟩, ⟨areaIndex (0,1,8),true,(87587/200000)⟩,
   ⟨areaIndex (0,1,8),false,(565387/1000000)⟩, ⟨areaIndex (1,4,7),false,(473401/1000000)⟩, ⟨areaIndex (1,5,7),true,(3527/31250)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[30, 14, 292],⟨areaIndex (2,4,7),true,(9343/25000)⟩⟩, .regular ⟨.polynomial 68,[299, 15, 68],⟨areaIndex (2,5,8),true,(197721/500000)⟩⟩,
   .regular ⟨.polynomial 32,[298, 296, 27],⟨areaIndex (3,4,5),true,(370901/1000000)⟩⟩, .regular ⟨.polynomial 69,[295, 30, 16],⟨areaIndex (4,7,9),true,(358253/1000000)⟩⟩,
   .support 88 ⟨areaIndex (1,4,7), areaIndex (4,7,9), areaIndex (1,7,9), (1023/1000)⟩ [5, 8] ⟨areaIndex (1,7,9),true,(7569/50000)⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,5),false,(629099/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (3,4,5),false,(2047/4000)⟩⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (2,4,5),false,(864559/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[56],⟨areaIndex (2,3,4),false,(273177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,1, true⟩,[298, 10, 25, 67, 298],⟨areaIndex (0,1,7),false,(6921/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[299, 11, 26, 68, 344, 297],⟨areaIndex (0,2,7),false,(135389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,5, false⟩,[300, 12, 27, 69, 343, 293],⟨areaIndex (1,5,7),false,(126717/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(126717/500000)⟩, ⟨areaIndex (0,2,7),false,(135389/500000)⟩, ⟨areaIndex (0,1,7),false,(6921/25000)⟩,
   ⟨areaIndex (2,3,4),false,(273177/1000000)⟩, ⟨areaIndex (2,4,5),false,(864559/1000000)⟩, ⟨areaIndex (3,4,5),false,(2047/4000)⟩,
   ⟨areaIndex (2,3,5),false,(629099/1000000)⟩, ⟨areaIndex (1,7,9),true,(7569/50000)⟩, ⟨areaIndex (4,7,9),true,(358253/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(370901/1000000)⟩, ⟨areaIndex (2,5,8),true,(197721/500000)⟩, ⟨areaIndex (2,4,7),true,(9343/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[301, 13, 28, 70, 19, 327, 36],⟨areaIndex (2,3,7),true,(257531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[302, 14, 29, 71, 56, 45, 308],⟨areaIndex (3,7,9),true,(227553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[303, 320, 42, 22, 348, 301],⟨areaIndex (0,2,8),false,(144813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[304, 321, 43, 23, 66, 50],⟨areaIndex (2,4,8),true,(6589/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[305, 322, 44, 24, 66, 33],⟨areaIndex (4,8,9),true,(125013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[26, 32, 73, 75, 340, 66, 42],⟨areaIndex (4,5,7),true,(242183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 5, 343, 39, 73, 16, 312],⟨areaIndex (5,7,8),true,(132449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,9, true⟩,[4, 33, 75, 40, 24, 76],⟨areaIndex (2,7,9),false,(456917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[304, 16, 336, 36, 354, 55, 332],⟨areaIndex (1,2,7),true,(96373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[303, 3, 32, 22, 336, 45, 21],⟨areaIndex (2,3,7),true,(257787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,7), 8,0,1, true⟩,[32, 314, 37, 328, 311, 12],⟨areaIndex (0,1,8),false,(69943/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,0,2, true⟩,[33, 315, 38, 329, 357, 310, 12],⟨areaIndex (0,2,8),false,(71227/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(71227/125000)⟩, ⟨areaIndex (0,1,8),false,(69943/125000)⟩, ⟨areaIndex (2,3,7),true,(257787/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(96373/1000000)⟩, ⟨areaIndex (2,7,9),false,(456917/1000000)⟩, ⟨areaIndex (5,7,8),true,(132449/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(242183/1000000)⟩, ⟨areaIndex (4,8,9),true,(125013/1000000)⟩, ⟨areaIndex (2,4,8),true,(6589/62500)⟩,
   ⟨areaIndex (0,2,8),false,(144813/250000)⟩, ⟨areaIndex (3,7,9),true,(227553/1000000)⟩, ⟨areaIndex (2,3,7),true,(257531/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,7), 8,0,4, true⟩,[34, 316, 39, 330, 76, 40],⟨areaIndex (0,4,8),true,(178761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,4,5, false⟩,[35, 317, 40, 331, 74, 7],⟨areaIndex (4,5,8),true,(190361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[20, 46, 324, 4, 20],⟨areaIndex (2,3,7),false,(76671/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[21, 47, 325, 5, 51, 19],⟨areaIndex (2,4,7),false,(7919/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[22, 48, 326, 6, 19, 21],⟨areaIndex (3,4,7),false,(378173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[21, 11, 327, 28, 363, 81, 361],⟨areaIndex (0,1,7),true,(159361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[22, 12, 328, 29, 22],⟨areaIndex (4,5,7),false,(397839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,2,9, true⟩,[3, 323, 45, 15, 54, 11],⟨areaIndex (2,8,9),false,(371817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[25, 6, 326, 328, 357, 48, 351],⟨areaIndex (0,7,8),true,(112451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 325, 326, 329, 70, 356, 352],⟨areaIndex (0,5,8),true,(25467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[5, 326, 327, 330, 25, 7],⟨areaIndex (2,3,8),false,(130993/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[6, 327, 328, 331, 21, 31],⟨areaIndex (7,8,9),true,(7203/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(7203/50000)⟩, ⟨areaIndex (2,3,8),false,(130993/500000)⟩, ⟨areaIndex (0,5,8),true,(25467/250000)⟩,
   ⟨areaIndex (0,7,8),true,(112451/1000000)⟩, ⟨areaIndex (2,8,9),false,(371817/1000000)⟩, ⟨areaIndex (4,5,7),false,(397839/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(159361/1000000)⟩, ⟨areaIndex (3,4,7),false,(378173/1000000)⟩, ⟨areaIndex (2,4,7),false,(7919/15625)⟩,
   ⟨areaIndex (2,3,7),false,(76671/200000)⟩, ⟨areaIndex (4,5,8),true,(190361/1000000)⟩, ⟨areaIndex (0,4,8),true,(178761/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[3, 328],⟨areaIndex (0,2,4),true,(712301/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 329],⟨areaIndex (0,4,9),true,(712301/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[330, 19],⟨areaIndex (1,4,5),true,(732299/1000000)⟩⟩, .regular ⟨.polynomial 39,[331, 20],⟨areaIndex (2,4,5),true,(732299/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 56, 41],⟨areaIndex (0,1,4),true,(714607/1000000)⟩⟩, .regular ⟨.polynomial 0,[330, 11, 42],⟨areaIndex (0,4,7),false,(317513/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[331, 12, 58],⟨areaIndex (1,4,7),false,(472691/1000000)⟩⟩, .regular ⟨.polynomial 41,[55, 18, 339],⟨areaIndex (0,3,4),true,(94853/250000)⟩⟩,
   .regular ⟨.polynomial 89,[11, 360, 8],⟨areaIndex (0,8,9),true,(349511/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 343, 65],⟨areaIndex (2,3,5),true,(503531/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[30, 60, 338],⟨areaIndex (2,4,7),true,(373893/1000000)⟩⟩, .regular ⟨.polynomial 45,[343, 341, 21],⟨areaIndex (3,4,5),true,(376361/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(376361/1000000)⟩, ⟨areaIndex (2,4,7),true,(373893/1000000)⟩, ⟨areaIndex (2,3,5),true,(503531/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(349511/1000000)⟩, ⟨areaIndex (0,3,4),true,(94853/250000)⟩, ⟨areaIndex (1,4,7),false,(472691/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(317513/1000000)⟩, ⟨areaIndex (0,1,4),true,(714607/1000000)⟩, ⟨areaIndex (2,4,5),true,(732299/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(732299/1000000)⟩, ⟨areaIndex (0,4,9),true,(712301/1000000)⟩, ⟨areaIndex (0,2,4),true,(712301/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 83,[340, 31, 12],⟨areaIndex (4,7,9),true,(362073/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 368, 374, 372, 7],⟨areaIndex (0,3,5),true,(13837/100000)⟩⟩,
   .regular ⟨.polynomial 75,[384, 11, 382, 85, 339],⟨areaIndex (1,2,5),true,(95809/1000000)⟩⟩, .regular ⟨.polynomial 49,[366, 11, 0, 75, 45],⟨areaIndex (1,2,4),true,(128883/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 85, 364, 12, 55],⟨areaIndex (2,5,9),true,(3763/31250)⟩⟩, .regular ⟨.polynomial 51,[77, 0, 356, 13, 47],⟨areaIndex (2,4,9),true,(6709/50000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 349, 357, 6, 45],⟨areaIndex (3,5,9),true,(299549/1000000)⟩⟩, .regular ⟨.polynomial 53,[18, 361, 30, 3, 344],⟨areaIndex (2,4,8),true,(1073/10000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 348, 72, 362, 13],⟨areaIndex (0,4,8),true,(179951/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 74, 19, 363, 346],⟨areaIndex (4,8,9),true,(126923/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 353, 75, 10, 334],⟨areaIndex (1,3,4),true,(11129/62500)⟩⟩, .regular ⟨.polynomial 9,[20, 351, 365, 41, 16],⟨areaIndex (4,5,8),true,(7669/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(7669/40000)⟩, ⟨areaIndex (1,3,4),true,(11129/62500)⟩, ⟨areaIndex (4,8,9),true,(126923/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(179951/1000000)⟩, ⟨areaIndex (2,4,8),true,(1073/10000)⟩, ⟨areaIndex (3,5,9),true,(299549/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6709/50000)⟩, ⟨areaIndex (2,5,9),true,(3763/31250)⟩, ⟨areaIndex (1,2,4),true,(128883/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(95809/1000000)⟩, ⟨areaIndex (0,3,5),true,(13837/100000)⟩, ⟨areaIndex (4,7,9),true,(362073/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 57,[20, 355, 6, 12, 336],⟨areaIndex (2,3,4),true,(140383/1000000)⟩⟩, .regular ⟨.polynomial 90,[77, 359, 380, 14, 30],⟨areaIndex (0,2,7),true,(67081/500000)⟩⟩,
   .regular ⟨.polynomial 91,[50, 34, 63, 360, 44],⟨areaIndex (1,2,7),false,(196979/500000)⟩⟩, .regular ⟨.polynomial 92,[378, 379, 366, 33, 375, 388, 52],⟨areaIndex (1,3,9),true,(23723/200000)⟩⟩,
   .regular ⟨.polynomial 93,[3, 383, 16, 2, 24, 389, 58],⟨areaIndex (0,4,7),true,(209271/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 32, 76, 8, 66, 31, 42],⟨areaIndex (4,5,7),true,(49627/200000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 67, 385, 7, 391, 27, 355],⟨areaIndex (3,5,7),true,(80409/500000)⟩⟩, .regular ⟨.polynomial 16,[17, 373, 361, 26, 33, 8, 349],⟨areaIndex (0,3,8),true,(110623/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[7, 79, 20, 47, 22, 69, 60],⟨areaIndex (1,3,7),true,(267159/1000000)⟩⟩, .regular ⟨.polynomial 94,[8, 64, 366, 381, 22, 5, 42],⟨areaIndex (1,4,9),true,(119403/500000)⟩⟩,
   .regular ⟨.polynomial 21,[71, 364, 362, 72, 376, 3, 63],⟨areaIndex (1,7,8),true,(46667/250000)⟩⟩, .regular ⟨.polynomial 22,[24, 365, 363, 25, 15, 4, 64],⟨areaIndex (2,7,8),true,(48293/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(48293/250000)⟩, ⟨areaIndex (1,7,8),true,(46667/250000)⟩, ⟨areaIndex (1,4,9),true,(119403/500000)⟩,
   ⟨areaIndex (1,3,7),true,(267159/1000000)⟩, ⟨areaIndex (0,3,8),true,(110623/1000000)⟩, ⟨areaIndex (3,5,7),true,(80409/500000)⟩,
   ⟨areaIndex (4,5,7),true,(49627/200000)⟩, ⟨areaIndex (0,4,7),true,(209271/1000000)⟩, ⟨areaIndex (1,3,9),true,(23723/200000)⟩,
   ⟨areaIndex (1,2,7),false,(196979/500000)⟩, ⟨areaIndex (0,2,7),true,(67081/500000)⟩, ⟨areaIndex (2,3,4),true,(140383/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 60,[364, 17, 14, 5, 23, 366, 65],⟨areaIndex (7,8,9),true,(160121/1000000)⟩⟩, .regular ⟨.polynomial 24,[407, 7, 21, 392, 32, 371, 360],⟨areaIndex (1,5,7),true,(4609/40000)⟩⟩,
   .regular ⟨.polynomial 63,[44, 9, 75],⟨areaIndex (0,1,4),true,(180961/250000)⟩⟩, .regular ⟨.polynomial 63,[364, 45, 10],⟨areaIndex (1,4,7),false,(231727/500000)⟩⟩,
   .regular ⟨.polynomial 26,[365, 19, 382],⟨areaIndex (0,1,8),false,(111827/200000)⟩⟩, .regular ⟨.polynomial 27,[47, 44, 6],⟨areaIndex (0,1,8),true,(5731/12500)⟩⟩,
   .regular ⟨.polynomial 64,[16, 403, 56],⟨areaIndex (0,2,3),true,(484949/1000000)⟩⟩, .regular ⟨.polynomial 86,[55, 11, 44],⟨areaIndex (0,2,3),false,(721179/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[18, 15, 33],⟨areaIndex (0,2,4),true,(358663/500000)⟩⟩, .regular ⟨.polynomial 96,[57, 36, 49],⟨areaIndex (0,2,9),false,(296061/500000)⟩⟩,
   .regular ⟨.polynomial 81,[19, 83, 54],⟨areaIndex (1,2,4),false,(272781/500000)⟩⟩, .regular ⟨.polynomial 66,[14, 9, 16],⟨areaIndex (1,3,5),true,(271601/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(271601/500000)⟩, ⟨areaIndex (1,2,4),false,(272781/500000)⟩, ⟨areaIndex (0,2,9),false,(296061/500000)⟩,
   ⟨areaIndex (0,2,4),true,(358663/500000)⟩, ⟨areaIndex (0,2,3),false,(721179/1000000)⟩, ⟨areaIndex (0,2,3),true,(484949/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(5731/12500)⟩, ⟨areaIndex (0,1,8),false,(111827/200000)⟩, ⟨areaIndex (1,4,7),false,(231727/500000)⟩,
   ⟨areaIndex (0,1,4),true,(180961/250000)⟩, ⟨areaIndex (1,5,7),true,(4609/40000)⟩, ⟨areaIndex (7,8,9),true,(160121/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 29,[390, 13, 376],⟨areaIndex (1,4,7),true,(93167/250000)⟩⟩, .regular ⟨.polynomial 67,[63, 383, 18],⟨areaIndex (2,3,5),true,(102321/200000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 14, 378],⟨areaIndex (2,4,7),true,(6148/15625)⟩⟩, .regular ⟨.polynomial 68,[385, 15, 68],⟨areaIndex (2,5,8),true,(418621/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[384, 382, 28],⟨areaIndex (3,4,5),true,(15109/40000)⟩⟩, .regular ⟨.polynomial 69,[381, 31, 16],⟨areaIndex (4,7,9),true,(95011/250000)⟩⟩,
   .support 97 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [387, 62] ⟨areaIndex (2,3,4),true,(140777/1000000)⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,5),false,(24891/40000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (3,4,5),false,(97679/200000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(859223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,1, true⟩,[383, 9, 29, 64, 383],⟨areaIndex (0,1,7),false,(250147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[384, 10, 30, 65, 16, 410, 4],⟨areaIndex (2,3,7),true,(277693/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(277693/1000000)⟩, ⟨areaIndex (0,1,7),false,(250147/1000000)⟩, ⟨areaIndex (2,4,5),false,(859223/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(97679/200000)⟩, ⟨areaIndex (2,3,5),false,(24891/40000)⟩, ⟨areaIndex (2,3,4),true,(140777/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(95011/250000)⟩, ⟨areaIndex (3,4,5),true,(15109/40000)⟩, ⟨areaIndex (2,5,8),true,(418621/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(6148/15625)⟩, ⟨areaIndex (2,3,5),true,(102321/200000)⟩, ⟨areaIndex (1,4,7),true,(93167/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[385, 402, 39, 18, 15, 44],⟨areaIndex (2,4,8),true,(54023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[20, 26, 64, 67, 420, 58, 37],⟨areaIndex (4,5,7),true,(249711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[18, 2, 423, 36, 64, 10, 392],⟨areaIndex (5,7,8),true,(27681/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[383, 9, 415, 34, 433, 47, 411],⟨areaIndex (1,2,7),true,(96791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,7), 8,0,1, true⟩,[24, 392, 29, 406, 389, 5],⟨areaIndex (0,1,8),false,(274169/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,0,4, true⟩,[25, 393, 30, 407, 26, 36],⟨areaIndex (0,4,8),true,(37449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,7), 8,4,5, false⟩,[26, 394, 31, 408, 63, 4],⟨areaIndex (4,5,8),true,(197057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[11, 36, 401, 7, 11],⟨areaIndex (2,3,7),false,(368457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[12, 37, 402, 8, 13, 10],⟨areaIndex (2,4,7),false,(243859/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 7, 403, 18, 439, 30, 437],⟨areaIndex (0,1,7),true,(504/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 8, 404, 19, 12],⟨areaIndex (4,5,7),false,(372751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 4, 401, 403, 432, 42, 426],⟨areaIndex (0,7,8),true,(5757/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5757/50000)⟩, ⟨areaIndex (4,5,7),false,(372751/1000000)⟩, ⟨areaIndex (0,1,7),true,(504/3125)⟩,
   ⟨areaIndex (2,4,7),false,(243859/500000)⟩, ⟨areaIndex (2,3,7),false,(368457/1000000)⟩, ⟨areaIndex (4,5,8),true,(197057/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(37449/200000)⟩, ⟨areaIndex (0,1,8),false,(274169/500000)⟩, ⟨areaIndex (1,2,7),true,(96791/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(27681/200000)⟩, ⟨areaIndex (4,5,7),true,(249711/1000000)⟩, ⟨areaIndex (2,4,8),true,(54023/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 38,[400, 9],⟨areaIndex (1,4,5),true,(147651/200000)⟩⟩, .regular ⟨.polynomial 39,[401, 10],⟨areaIndex (2,4,5),true,(147651/200000)⟩⟩,
   .regular ⟨.polynomial 0,[399, 4, 25],⟨areaIndex (0,4,7),false,(149069/500000)⟩⟩, .regular ⟨.polynomial 0,[400, 5, 46],⟨areaIndex (1,4,7),false,(92307/200000)⟩⟩,
   .regular ⟨.polynomial 98,[6, 4, 41],⟨areaIndex (0,1,8),true,(28943/62500)⟩⟩, .regular ⟨.polynomial 98,[12, 7, 5],⟨areaIndex (1,7,8),false,(135959/500000)⟩⟩,
   .regular ⟨.polynomial 40,[52, 439, 18],⟨areaIndex (0,2,3),true,(100971/200000)⟩⟩, .regular ⟨.polynomial 99,[53, 50, 28],⟨areaIndex (0,2,4),true,(147381/200000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 14, 412],⟨areaIndex (0,3,4),true,(97717/250000)⟩⟩, .regular ⟨.polynomial 43,[21, 415, 50],⟨areaIndex (2,3,5),true,(531511/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[21, 46, 410],⟨areaIndex (2,4,7),true,(197109/500000)⟩⟩, .regular ⟨.polynomial 45,[415, 413, 16],⟨areaIndex (3,4,5),true,(383057/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(383057/1000000)⟩, ⟨areaIndex (2,4,7),true,(197109/500000)⟩, ⟨areaIndex (2,3,5),true,(531511/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(97717/250000)⟩, ⟨areaIndex (0,2,4),true,(147381/200000)⟩, ⟨areaIndex (0,2,3),true,(100971/200000)⟩,
   ⟨areaIndex (1,7,8),false,(135959/500000)⟩, ⟨areaIndex (0,1,8),true,(28943/62500)⟩, ⟨areaIndex (1,4,7),false,(92307/200000)⟩,
   ⟨areaIndex (0,4,7),false,(149069/500000)⟩, ⟨areaIndex (2,4,5),true,(147651/200000)⟩, ⟨areaIndex (1,4,5),true,(147651/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[3, 439, 445, 443, 9],⟨areaIndex (0,3,5),true,(30187/200000)⟩⟩, .regular ⟨.polynomial 75,[455, 12, 453, 69, 410],⟨areaIndex (1,2,5),true,(96917/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[456, 425, 7, 434, 40],⟨areaIndex (1,2,3),true,(939/10000)⟩⟩, .regular ⟨.polynomial 101,[0, 4, 23, 32, 19],⟨areaIndex (1,2,4),true,(68723/500000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 70, 436, 14, 41],⟨areaIndex (2,5,9),true,(37421/250000)⟩⟩, .regular ⟨.polynomial 51,[34, 0, 428, 15, 33],⟨areaIndex (2,4,9),true,(36049/250000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 432, 24, 2, 415],⟨areaIndex (2,4,8),true,(113291/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 422, 57, 7, 403],⟨areaIndex (1,3,4),true,(189539/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[0, 420, 434, 425, 16],⟨areaIndex (3,4,8),true,(94411/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 424, 3, 9, 405],⟨areaIndex (2,3,4),true,(146643/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[24, 422, 22, 45, 16],⟨areaIndex (0,4,7),true,(212961/1000000)⟩⟩, .regular ⟨.polynomial 90,[0, 429, 450, 12, 24],⟨areaIndex (0,2,7),true,(2367/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2367/15625)⟩, ⟨areaIndex (0,4,7),true,(212961/1000000)⟩, ⟨areaIndex (2,3,4),true,(146643/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94411/1000000)⟩, ⟨areaIndex (1,3,4),true,(189539/1000000)⟩, ⟨areaIndex (2,4,8),true,(113291/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(36049/250000)⟩, ⟨areaIndex (2,5,9),true,(37421/250000)⟩, ⟨areaIndex (1,2,4),true,(68723/500000)⟩,
   ⟨areaIndex (1,2,3),true,(939/10000)⟩, ⟨areaIndex (1,2,5),true,(96917/1000000)⟩, ⟨areaIndex (0,3,5),true,(30187/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 104,[19, 424, 24, 438, 18],⟨areaIndex (0,4,8),true,(98881/500000)⟩⟩, .regular ⟨.polynomial 93,[3, 452, 13, 1, 23, 458, 41],⟨areaIndex (0,4,7),true,(225501/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 49, 453, 6, 459, 25, 423],⟨areaIndex (3,5,7),true,(5353/31250)⟩⟩, .regular ⟨.polynomial 105,[50, 20, 1, 12, 29, 5, 424],⟨areaIndex (2,3,7),true,(279981/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[51, 430, 428, 52, 442, 1, 43],⟨areaIndex (1,7,8),true,(207017/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 431, 429, 19, 10, 2, 44],⟨areaIndex (2,7,8),true,(216011/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[20, 430, 3, 11, 436, 9, 34],⟨areaIndex (4,5,8),true,(105327/500000)⟩⟩, .regular ⟨.polynomial 27,[33, 31, 2],⟨areaIndex (0,1,8),true,(483437/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 465, 4],⟨areaIndex (0,2,3),true,(524469/1000000)⟩⟩, .regular ⟨.polynomial 95,[9, 7, 22],⟨areaIndex (0,2,4),true,(771207/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[448, 5, 434],⟨areaIndex (1,4,7),true,(393017/1000000)⟩⟩, .regular ⟨.polynomial 67,[7, 441, 8],⟨areaIndex (2,3,5),true,(544277/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(544277/1000000)⟩, ⟨areaIndex (1,4,7),true,(393017/1000000)⟩, ⟨areaIndex (0,2,4),true,(771207/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(524469/1000000)⟩, ⟨areaIndex (0,1,8),true,(483437/1000000)⟩, ⟨areaIndex (4,5,8),true,(105327/500000)⟩,
   ⟨areaIndex (2,7,8),true,(216011/1000000)⟩, ⟨areaIndex (1,7,8),true,(207017/1000000)⟩, ⟨areaIndex (2,3,7),true,(279981/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(5353/31250)⟩, ⟨areaIndex (0,4,7),true,(225501/1000000)⟩, ⟨areaIndex (0,4,8),true,(98881/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 32,[15, 438, 5],⟨areaIndex (3,4,5),true,(79613/200000)⟩⟩, .regular ⟨.polynomial 107,[16, 438, 437],⟨areaIndex (3,4,7),true,(280411/1000000)⟩⟩,
   .support 97 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [0, 41] ⟨areaIndex (2,3,4),true,(36681/250000)⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,5),false,(120387/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (3,4,5),false,(455723/1000000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(213319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[439, 7, 16, 44, 9, 27, 3],⟨areaIndex (2,3,7),true,(76877/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[440, 457, 18, 11, 9, 27],⟨areaIndex (2,4,8),true,(59431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 17, 450, 1, 5, 2],⟨areaIndex (2,4,7),false,(455953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,5, false⟩,[0, 445, 15, 1, 9, 4, 18],⟨areaIndex (3,5,8),false,(44149/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(44149/500000)⟩, ⟨areaIndex (2,4,7),false,(455953/1000000)⟩, ⟨areaIndex (2,4,8),true,(59431/500000)⟩,
   ⟨areaIndex (2,3,7),true,(76877/250000)⟩, ⟨areaIndex (2,4,5),false,(213319/250000)⟩, ⟨areaIndex (3,4,5),false,(455723/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(120387/200000)⟩, ⟨areaIndex (2,3,4),true,(36681/250000)⟩, ⟨areaIndex (3,4,7),true,(280411/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(79613/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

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
  exact false_of_endpoints (l := 448) (u := 0)
    (index := areaIndex (3,5,8)) (low := (93/1000))
    (high := (44149/500000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmppStage0
