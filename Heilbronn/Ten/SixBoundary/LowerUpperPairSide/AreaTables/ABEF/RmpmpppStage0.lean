module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((189609/1000000),(610309/1000000)), ((114759/1000000),(285257/1000000)), ((93/250),(22041/25000)), ((6566/15625),(907/1000)), ((114759/1000000),(285257/1000000)), ((25069/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((151851/500000),(347999/500000)), ((6819/31250),(627027/1000000)), ((461031/1000000),(907/1000)), ((194459/500000),(858571/1000000)), ((584209/1000000),(1)), ((60633/500000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(129246007909/157000000000)⟩, ⟨areaIndex (2,3,4),false,(861317587/1000000000)⟩, ⟨areaIndex (1,4,9),false,(885241/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(285257/1000000)⟩, ⟨areaIndex (1,3,5),false,(989327413/1000000000)⟩, ⟨areaIndex (1,3,4),false,(885241/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(829886319151/1000000000000)⟩, ⟨areaIndex (0,3,4),false,(156785170643/200000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(102473697730159/157000000000000)⟩, ⟨areaIndex (0,1,4),false,(285257/1000000)⟩, ⟨areaIndex (0,1,3),false,(694942184587/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(714743/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(108841158087/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(215003502531/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(114759/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (129246007909/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (861317587/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (885241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (285257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989327413/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (885241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (829886319151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (156785170643/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (102473697730159/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (285257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (694942184587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (714743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (108841158087/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (215003502531/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (114759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 4 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 2 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 9 1 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 8 2 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 3 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 3 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 1 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 9 0 1 3 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 2 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 1 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,8) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,4,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,7,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨9,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 8 0 2 4 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 7 1 2 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 0 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 9 1 3 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 9 2 3 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 8 1 2 4 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((-1),[(1,4,8),(0,1,8)]), ((1023/1000),[(1,4,8)]), ((-1023/1000),[(0,4,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (0,1,3) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,1,9) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 7 0 1 4 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,1,3,4)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,4,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,2,4,7)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (1,4,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 4 0 3 8 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 7 0 4 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 4 0 7 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 3 7 2 4 8 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,1,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,2,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,4,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,4,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,3,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,3,4) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (2,3,4) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨2,1,7,8,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 1 4 0 3 7 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 1 8 2 3 4 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,1,3,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def terms91 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms92 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   clause91_holds S hs,
   clause92_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 39, 13],⟨areaIndex (0,4,9),true,(294841/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 22],⟨areaIndex (1,4,8),false,(699241/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 25, 15],⟨areaIndex (2,4,8),false,(637223/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 45, 53, 46, 13],⟨areaIndex (0,5,8),true,(31611/250000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 28, 52, 39, 12],⟨areaIndex (1,2,4),true,(121811/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 26, 50, 39, 12],⟨areaIndex (1,3,8),true,(117891/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 21, 49, 37, 9],⟨areaIndex (0,4,8),true,(64187/500000)⟩⟩, .regular ⟨.polynomial 7,[2, 21, 37, 33, 7],⟨areaIndex (1,4,7),true,(29921/250000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 21, 33, 28, 8],⟨areaIndex (3,4,8),true,(687/6250)⟩⟩, .regular ⟨.polynomial 9,[40, 53, 22, 63, 39, 54, 16],⟨areaIndex (1,8,9),true,(148529/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 56, 34, 55, 37, 3, 11],⟨areaIndex (0,8,9),true,(118919/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 0, 40, 10, 42, 51, 20],⟨areaIndex (4,7,8),true,(103569/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(103569/1000000)⟩, ⟨areaIndex (0,8,9),true,(118919/1000000)⟩, ⟨areaIndex (1,8,9),true,(148529/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(687/6250)⟩, ⟨areaIndex (1,4,7),true,(29921/250000)⟩, ⟨areaIndex (0,4,8),true,(64187/500000)⟩,
   ⟨areaIndex (1,3,8),true,(117891/1000000)⟩, ⟨areaIndex (1,2,4),true,(121811/1000000)⟩, ⟨areaIndex (0,5,8),true,(31611/250000)⟩,
   ⟨areaIndex (2,4,8),false,(637223/1000000)⟩, ⟨areaIndex (1,4,8),false,(699241/1000000)⟩, ⟨areaIndex (0,4,9),true,(294841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 2, 26, 48, 36, 41, 10],⟨areaIndex (2,7,9),true,(37291/250000)⟩⟩, .regular ⟨.polynomial 13,[30, 61, 53, 41, 57, 39, 13],⟨areaIndex (0,3,7),true,(28299/250000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 38, 30, 62, 58, 39, 15],⟨areaIndex (0,8,9),true,(128273/1000000)⟩⟩, .regular ⟨.polynomial 15,[33, 10, 44, 43, 9, 41, 12],⟨areaIndex (1,3,7),true,(136269/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 40, 28, 11, 6, 42, 13],⟨areaIndex (1,7,9),true,(140741/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 30, 62, 47, 67, 37, 23],⟨areaIndex (1,3,8),true,(140303/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 31, 63, 42, 64, 38, 24],⟨areaIndex (2,3,8),true,(140303/1000000)⟩⟩, .regular ⟨.polynomial 19,[57, 7, 47, 48, 14, 37, 24],⟨areaIndex (2,7,8),true,(48293/500000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 0, 44, 38, 47, 8, 21],⟨areaIndex (7,8,9),true,(19309/200000)⟩⟩, .regular ⟨.polynomial 21,[72, 61, 4],⟨areaIndex (0,1,9),true,(326741/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[69, 62, 9],⟨areaIndex (0,2,9),true,(83791/250000)⟩⟩, .regular ⟨.polynomial 23,[68, 19, 42],⟨areaIndex (0,3,5),true,(78111/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(78111/250000)⟩, ⟨areaIndex (0,2,9),true,(83791/250000)⟩, ⟨areaIndex (0,1,9),true,(326741/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(19309/200000)⟩, ⟨areaIndex (2,7,8),true,(48293/500000)⟩, ⟨areaIndex (2,3,8),true,(140303/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(140303/1000000)⟩, ⟨areaIndex (1,7,9),true,(140741/1000000)⟩, ⟨areaIndex (1,3,7),true,(136269/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(128273/1000000)⟩, ⟨areaIndex (0,3,7),true,(28299/250000)⟩, ⟨areaIndex (2,7,9),true,(37291/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 9, 37],⟨areaIndex (0,4,9),true,(349647/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 7, 16],⟨areaIndex (1,4,8),false,(317509/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 55, 14],⟨areaIndex (1,4,8),true,(316253/1000000)⟩⟩, .regular ⟨.polynomial 27,[53, 7, 15],⟨areaIndex (2,4,8),true,(58631/200000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 28, 41],⟨areaIndex (2,8,9),false,(109267/250000)⟩⟩, .regular ⟨.polynomial 29,[20, 47, 17],⟨areaIndex (3,4,7),true,(306489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 43, 9],⟨areaIndex (4,7,9),true,(146557/500000)⟩⟩, .regular ⟨.polynomial 31,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[41, 15, 72, 83, 77, 14, 48],⟨areaIndex (3,7,8),true,(99739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[40, 24, 26, 78, 11, 65, 63],⟨areaIndex (1,8,9),true,(197073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[41, 25, 27, 79, 11, 61, 58],⟨areaIndex (2,8,9),true,(99127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[42, 26, 28, 80, 75, 52, 4],⟨areaIndex (7,8,9),true,(5837/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(5837/50000)⟩, ⟨areaIndex (2,8,9),true,(99127/500000)⟩, ⟨areaIndex (1,8,9),true,(197073/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(99739/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,7,9),true,(146557/500000)⟩,
   ⟨areaIndex (3,4,7),true,(306489/1000000)⟩, ⟨areaIndex (2,8,9),false,(109267/250000)⟩, ⟨areaIndex (2,4,8),true,(58631/200000)⟩,
   ⟨areaIndex (1,4,8),true,(316253/1000000)⟩, ⟨areaIndex (1,4,8),false,(317509/500000)⟩, ⟨areaIndex (0,4,9),true,(349647/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 27, 9, 18, 88, 12, 79],⟨areaIndex (0,5,8),true,(42849/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[11, 25, 66, 29, 75, 65, 18],⟨areaIndex (2,3,7),true,(189933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[12, 26, 67, 30, 73, 62, 3],⟨areaIndex (2,7,9),true,(40171/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[41, 52, 5, 12, 49, 48],⟨areaIndex (0,1,8),false,(502329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[42, 53, 6, 13, 35, 40],⟨areaIndex (2,4,8),false,(21627/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[42, 11, 67, 3, 42],⟨areaIndex (3,4,7),false,(115677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[1, 30, 22, 68, 97, 95, 92],⟨areaIndex (0,1,7),true,(1611/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,4, true⟩,[43, 12, 4, 69, 38, 73],⟨areaIndex (1,4,7),true,(121773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[44, 13, 5, 70, 44],⟨areaIndex (4,7,9),false,(66171/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[45, 58, 10, 17, 93, 20],⟨areaIndex (0,4,8),true,(93/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[46, 59, 11, 18, 74, 66],⟨areaIndex (3,4,8),true,(111519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[5, 35, 14, 0, 81, 31],⟨areaIndex (1,3,8),true,(149527/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(149527/1000000)⟩, ⟨areaIndex (3,4,8),true,(111519/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/625)⟩,
   ⟨areaIndex (4,7,9),false,(66171/125000)⟩, ⟨areaIndex (1,4,7),true,(121773/1000000)⟩, ⟨areaIndex (0,1,7),true,(1611/12500)⟩,
   ⟨areaIndex (3,4,7),false,(115677/200000)⟩, ⟨areaIndex (2,4,8),false,(21627/40000)⟩, ⟨areaIndex (0,1,8),false,(502329/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(40171/200000)⟩, ⟨areaIndex (2,3,7),true,(189933/1000000)⟩, ⟨areaIndex (0,5,8),true,(42849/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[6, 36, 15, 1, 80, 78, 31],⟨areaIndex (1,8,9),true,(205843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[7, 37, 16, 2, 76, 73, 10],⟨areaIndex (2,8,9),true,(108717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[5, 14, 63, 38, 45, 87, 85],⟨areaIndex (1,2,8),true,(99353/1000000)⟩⟩, .regular ⟨.polynomial 32,[80, 18],⟨areaIndex (1,3,5),true,(699589/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[81, 16],⟨areaIndex (1,4,9),true,(71659/100000)⟩⟩, .regular ⟨.polynomial 34,[33, 20],⟨areaIndex (2,3,4),true,(28127/40000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 21],⟨areaIndex (2,3,5),true,(28127/40000)⟩⟩, .regular ⟨.polynomial 36,[35, 19],⟨areaIndex (2,4,9),true,(45011/62500)⟩⟩,
   .regular ⟨.polynomial 37,[13, 97, 85],⟨areaIndex (0,1,8),true,(984/3125)⟩⟩, .regular ⟨.polynomial 38,[104, 43, 19],⟨areaIndex (0,2,3),true,(396129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[105, 98, 19],⟨areaIndex (0,2,9),true,(77371/200000)⟩⟩, .regular ⟨.polynomial 40,[104, 22, 78],⟨areaIndex (0,3,5),true,(89349/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(89349/250000)⟩, ⟨areaIndex (0,2,9),true,(77371/200000)⟩, ⟨areaIndex (0,2,3),true,(396129/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(984/3125)⟩, ⟨areaIndex (2,4,9),true,(45011/62500)⟩, ⟨areaIndex (2,3,5),true,(28127/40000)⟩,
   ⟨areaIndex (2,3,4),true,(28127/40000)⟩, ⟨areaIndex (1,4,9),true,(71659/100000)⟩, ⟨areaIndex (1,3,5),true,(699589/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(99353/1000000)⟩, ⟨areaIndex (2,8,9),true,(108717/500000)⟩, ⟨areaIndex (1,8,9),true,(205843/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[14, 45, 73],⟨areaIndex (0,4,9),true,(370073/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 90, 49],⟨areaIndex (1,4,8),true,(159171/500000)⟩⟩,
   .regular ⟨.polynomial 42,[64, 13, 75],⟨areaIndex (1,4,8),false,(293199/500000)⟩⟩, .regular ⟨.polynomial 2,[63, 13, 76],⟨areaIndex (2,4,8),false,(512789/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 31, 52],⟨areaIndex (3,4,7),true,(314827/1000000)⟩⟩, .regular ⟨.polynomial 44,[53, 78, 29],⟨areaIndex (4,7,9),true,(313309/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[121, 14, 118, 104, 77],⟨areaIndex (1,2,5),true,(106067/1000000)⟩⟩, .regular ⟨.polynomial 46,[101, 96, 19, 23, 4],⟨areaIndex (1,3,7),true,(72203/500000)⟩⟩,
   .regular ⟨.polynomial 4,[123, 12, 116, 103, 76],⟨areaIndex (1,2,4),true,(125319/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 96, 104, 15, 69],⟨areaIndex (1,2,3),true,(18719/200000)⟩⟩,
   .regular ⟨.polynomial 48,[104, 37, 2, 23, 28],⟨areaIndex (1,3,8),true,(18887/125000)⟩⟩, .regular ⟨.polynomial 49,[119, 5, 10, 97, 71],⟨areaIndex (0,4,7),true,(24727/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(24727/200000)⟩, ⟨areaIndex (1,3,8),true,(18887/125000)⟩, ⟨areaIndex (1,2,3),true,(18719/200000)⟩,
   ⟨areaIndex (1,2,4),true,(125319/1000000)⟩, ⟨areaIndex (1,3,7),true,(72203/500000)⟩, ⟨areaIndex (1,2,5),true,(106067/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(313309/1000000)⟩, ⟨areaIndex (3,4,7),true,(314827/1000000)⟩, ⟨areaIndex (2,4,8),false,(512789/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(293199/500000)⟩, ⟨areaIndex (1,4,8),true,(159171/500000)⟩, ⟨areaIndex (0,4,9),true,(370073/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[3, 6, 19, 98, 72],⟨areaIndex (1,4,7),true,(16081/125000)⟩⟩, .regular ⟨.polynomial 8,[19, 86, 45, 93, 73],⟨areaIndex (3,4,8),true,(28139/250000)⟩⟩,
   .regular ⟨.polynomial 50,[126, 19, 14, 7, 78],⟨areaIndex (0,2,5),true,(104417/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 91, 60, 102, 46],⟨areaIndex (0,3,9),true,(109609/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 61, 105, 15, 14, 116, 85],⟨areaIndex (4,7,8),true,(123371/1000000)⟩⟩, .regular ⟨.polynomial 52,[125, 106, 103, 20, 5, 26, 14],⟨areaIndex (0,2,7),true,(13123/125000)⟩⟩,
   .regular ⟨.polynomial 13,[95, 126, 118, 24, 2, 104, 78],⟨areaIndex (0,3,7),true,(116109/1000000)⟩⟩, .regular ⟨.polynomial 14,[124, 23, 95, 127, 3, 51, 80],⟨areaIndex (0,8,9),true,(138281/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 11, 109, 26, 9, 106, 16],⟨areaIndex (1,3,7),true,(89653/500000)⟩⟩, .regular ⟨.polynomial 16,[110, 25, 45, 12, 32, 107, 17],⟨areaIndex (1,7,9),true,(196473/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 99, 26, 1, 117, 17, 84],⟨areaIndex (2,3,7),true,(12007/62500)⟩⟩, .regular ⟨.polynomial 54,[25, 98, 23, 55, 8, 9, 51],⟨areaIndex (0,4,8),true,(16909/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(16909/100000)⟩, ⟨areaIndex (2,3,7),true,(12007/62500)⟩, ⟨areaIndex (1,7,9),true,(196473/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(89653/500000)⟩, ⟨areaIndex (0,8,9),true,(138281/1000000)⟩, ⟨areaIndex (0,3,7),true,(116109/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13123/125000)⟩, ⟨areaIndex (4,7,8),true,(123371/1000000)⟩, ⟨areaIndex (0,3,9),true,(109609/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(104417/1000000)⟩, ⟨areaIndex (3,4,8),true,(28139/250000)⟩, ⟨areaIndex (1,4,7),true,(16081/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[3, 97, 51, 31, 113, 104, 39],⟨areaIndex (1,3,8),true,(45713/250000)⟩⟩, .regular ⟨.polynomial 56,[2, 98, 52, 29, 65, 105, 40],⟨areaIndex (2,3,8),true,(23301/125000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 50, 30, 115, 121, 9, 88],⟨areaIndex (2,7,8),true,(52573/500000)⟩⟩, .regular ⟨.polynomial 21,[44, 127, 5],⟨areaIndex (0,1,9),true,(418353/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 8, 101],⟨areaIndex (0,4,9),true,(400371/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 118, 12],⟨areaIndex (1,4,8),true,(345019/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 3, 13],⟨areaIndex (2,4,8),true,(321517/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 91, 104],⟨areaIndex (2,8,9),false,(204353/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 59, 15],⟨areaIndex (3,4,7),true,(167833/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 106, 57],⟨areaIndex (4,7,9),true,(333111/1000000)⟩⟩,
   .support 58 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [4, 54] ⟨areaIndex (0,4,8),true,(87801/500000)⟩, .support 59 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [38, 32] ⟨areaIndex (0,1,4),true,(67193/500000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(67193/500000)⟩, ⟨areaIndex (0,4,8),true,(87801/500000)⟩, ⟨areaIndex (4,7,9),true,(333111/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(167833/500000)⟩, ⟨areaIndex (2,8,9),false,(204353/500000)⟩, ⟨areaIndex (2,4,8),true,(321517/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(345019/1000000)⟩, ⟨areaIndex (0,4,9),true,(400371/1000000)⟩, ⟨areaIndex (0,1,9),true,(418353/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52573/500000)⟩, ⟨areaIndex (2,3,8),true,(23301/125000)⟩, ⟨areaIndex (1,3,8),true,(45713/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[56, 125, 137, 53, 20, 128, 112],⟨areaIndex (3,7,9),true,(48037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[106, 15, 137, 54, 142, 12, 113],⟨areaIndex (3,7,8),true,(52901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[105, 24, 3, 143, 10, 130, 45],⟨areaIndex (1,8,9),true,(53423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[106, 25, 4, 144, 139, 2, 5],⟨areaIndex (7,8,9),true,(122173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[105, 26, 10, 15, 152, 40, 143],⟨areaIndex (0,5,8),true,(196047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[106, 27, 11, 16, 136, 128, 45],⟨areaIndex (2,8,9),true,(222547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 25, 131, 29, 32, 48, 16],⟨areaIndex (2,3,7),true,(210633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 26, 132, 30, 138, 47, 1],⟨areaIndex (2,7,9),true,(27611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[106, 117, 5, 14, 114, 113],⟨areaIndex (0,1,8),false,(495431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[106, 12, 131, 2, 106],⟨areaIndex (3,4,7),false,(111537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[42, 29, 19, 132, 161, 10, 49],⟨areaIndex (0,1,7),true,(70863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,4, true⟩,[107, 13, 3, 133, 38, 54],⟨areaIndex (1,4,7),true,(131663/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(131663/1000000)⟩, ⟨areaIndex (0,1,7),true,(70863/500000)⟩, ⟨areaIndex (3,4,7),false,(111537/200000)⟩,
   ⟨areaIndex (0,1,8),false,(495431/1000000)⟩, ⟨areaIndex (2,7,9),true,(27611/125000)⟩, ⟨areaIndex (2,3,7),true,(210633/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(222547/1000000)⟩, ⟨areaIndex (0,5,8),true,(196047/1000000)⟩, ⟨areaIndex (7,8,9),true,(122173/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(53423/250000)⟩, ⟨areaIndex (3,7,8),true,(52901/500000)⟩, ⟨areaIndex (3,7,9),true,(48037/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[108, 14, 4, 134, 108],⟨areaIndex (4,7,9),false,(101867/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[109, 122, 7, 18, 157, 20],⟨areaIndex (0,4,8),true,(180657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[110, 123, 8, 19, 56, 130],⟨areaIndex (3,4,8),true,(1447/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[5, 34, 13, 0, 143, 58, 29],⟨areaIndex (1,8,9),true,(232783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 35, 14, 1, 139, 56, 8],⟨areaIndex (2,8,9),true,(238531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[4, 13, 126, 36, 44, 150, 148],⟨areaIndex (1,2,8),true,(6297/62500)⟩⟩,
   .regular ⟨.polynomial 33,[143, 14],⟨areaIndex (1,4,9),true,(722023/1000000)⟩⟩, .regular ⟨.polynomial 34,[28, 17],⟨areaIndex (2,3,4),true,(358899/500000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 16],⟨areaIndex (2,4,9),true,(734169/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 38, 36],⟨areaIndex (0,1,3),true,(437141/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 159, 147],⟨areaIndex (0,1,8),true,(163863/500000)⟩⟩, .regular ⟨.polynomial 61,[12, 159, 37],⟨areaIndex (0,1,9),true,(431199/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(431199/1000000)⟩, ⟨areaIndex (0,1,8),true,(163863/500000)⟩, ⟨areaIndex (0,1,3),true,(437141/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(734169/1000000)⟩, ⟨areaIndex (2,3,4),true,(358899/500000)⟩, ⟨areaIndex (1,4,9),true,(722023/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(6297/62500)⟩, ⟨areaIndex (2,8,9),true,(238531/1000000)⟩, ⟨areaIndex (1,8,9),true,(232783/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1447/12500)⟩, ⟨areaIndex (0,4,8),true,(180657/1000000)⟩, ⟨areaIndex (4,7,9),false,(101867/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[42, 41, 17],⟨areaIndex (0,2,3),true,(215863/500000)⟩⟩, .regular ⟨.polynomial 39,[43, 161, 17],⟨areaIndex (0,2,9),true,(52359/125000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 21, 141],⟨areaIndex (0,3,5),true,(382047/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 43, 136],⟨areaIndex (0,4,9),true,(205969/500000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 153, 47],⟨areaIndex (1,4,8),true,(174017/500000)⟩⟩, .regular ⟨.polynomial 42,[127, 13, 138],⟨areaIndex (1,4,8),false,(279729/500000)⟩⟩,
   .regular ⟨.polynomial 2,[126, 13, 139],⟨areaIndex (2,4,8),false,(122923/250000)⟩⟩, .regular ⟨.polynomial 43,[16, 29, 50],⟨areaIndex (3,4,7),true,(344933/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[51, 141, 28],⟨areaIndex (4,7,9),true,(21159/62500)⟩⟩, .regular ⟨.polynomial 62,[184, 6, 181, 8, 140],⟨areaIndex (0,2,5),true,(54451/500000)⟩⟩,
   .regular ⟨.polynomial 4,[185, 13, 178, 165, 138],⟨areaIndex (1,2,4),true,(63597/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 158, 166, 15, 131],⟨areaIndex (1,2,3),true,(95459/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(95459/1000000)⟩, ⟨areaIndex (1,2,4),true,(63597/500000)⟩, ⟨areaIndex (0,2,5),true,(54451/500000)⟩,
   ⟨areaIndex (4,7,9),true,(21159/62500)⟩, ⟨areaIndex (3,4,7),true,(344933/1000000)⟩, ⟨areaIndex (2,4,8),false,(122923/250000)⟩,
   ⟨areaIndex (1,4,8),false,(279729/500000)⟩, ⟨areaIndex (1,4,8),true,(174017/500000)⟩, ⟨areaIndex (0,4,9),true,(205969/500000)⟩,
   ⟨areaIndex (0,3,5),true,(382047/1000000)⟩, ⟨areaIndex (0,2,9),true,(52359/125000)⟩, ⟨areaIndex (0,2,3),true,(215863/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 7,[1, 3, 17, 158, 132],⟨areaIndex (1,4,7),true,(66937/500000)⟩⟩, .regular ⟨.polynomial 8,[17, 146, 42, 153, 133],⟨areaIndex (3,4,8),true,(29353/250000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 150, 54, 161, 42],⟨areaIndex (0,3,9),true,(63389/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 55, 164, 11, 10, 175, 144],⟨areaIndex (4,7,8),true,(136647/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[162, 24, 7, 22, 19, 165, 10],⟨areaIndex (2,7,9),true,(110853/500000)⟩⟩, .regular ⟨.polynomial 13,[40, 185, 177, 21, 2, 163, 137],⟨areaIndex (0,3,7),true,(15063/125000)⟩⟩,
   .regular ⟨.polynomial 14,[183, 21, 154, 186, 3, 47, 139],⟨areaIndex (0,8,9),true,(14981/100000)⟩⟩, .regular ⟨.polynomial 15,[41, 8, 168, 23, 54, 165, 12],⟨areaIndex (1,3,7),true,(4943/25000)⟩⟩,
   .regular ⟨.polynomial 16,[169, 23, 40, 9, 28, 166, 13],⟨areaIndex (1,7,9),true,(6703/31250)⟩⟩, .regular ⟨.polynomial 63,[45, 4, 17, 178, 21, 167, 143],⟨areaIndex (0,2,7),true,(122233/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 45, 25, 2, 177, 14, 144],⟨areaIndex (2,3,7),true,(214019/1000000)⟩⟩, .regular ⟨.polynomial 54,[22, 158, 20, 52, 13, 9, 111],⟨areaIndex (0,4,8),true,(96897/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(96897/500000)⟩, ⟨areaIndex (2,3,7),true,(214019/1000000)⟩, ⟨areaIndex (0,2,7),true,(122233/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(6703/31250)⟩, ⟨areaIndex (1,3,7),true,(4943/25000)⟩, ⟨areaIndex (0,8,9),true,(14981/100000)⟩,
   ⟨areaIndex (0,3,7),true,(15063/125000)⟩, ⟨areaIndex (2,7,9),true,(110853/500000)⟩, ⟨areaIndex (4,7,8),true,(136647/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(63389/500000)⟩, ⟨areaIndex (3,4,8),true,(29353/250000)⟩, ⟨areaIndex (1,4,7),true,(66937/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[4, 157, 46, 29, 173, 164, 35],⟨areaIndex (1,3,8),true,(40613/200000)⟩⟩, .regular ⟨.polynomial 56,[2, 158, 47, 28, 58, 165, 36],⟨areaIndex (2,3,8),true,(105391/500000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 46, 29, 175, 181, 10, 148],⟨areaIndex (2,7,8),true,(54519/500000)⟩⟩, .regular ⟨.polynomial 64,[29, 157, 152],⟨areaIndex (0,3,4),false,(733357/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[158, 28, 150],⟨areaIndex (0,4,9),false,(739299/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 10, 162],⟨areaIndex (0,4,8),false,(496489/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 11, 163],⟨areaIndex (0,4,9),true,(109151/250000)⟩⟩, .regular ⟨.polynomial 26,[18, 180, 15],⟨areaIndex (1,4,8),true,(363521/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[178, 5, 16],⟨areaIndex (2,4,8),true,(67737/200000)⟩⟩, .regular ⟨.polynomial 28,[0, 153, 166],⟨areaIndex (2,8,9),false,(195769/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 56, 18],⟨areaIndex (3,4,7),true,(359861/1000000)⟩⟩, .regular ⟨.polynomial 30,[19, 168, 55],⟨areaIndex (4,7,9),true,(17591/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(17591/50000)⟩, ⟨areaIndex (3,4,7),true,(359861/1000000)⟩, ⟨areaIndex (2,8,9),false,(195769/500000)⟩,
   ⟨areaIndex (2,4,8),true,(67737/200000)⟩, ⟨areaIndex (1,4,8),true,(363521/1000000)⟩, ⟨areaIndex (0,4,9),true,(109151/250000)⟩,
   ⟨areaIndex (0,4,8),false,(496489/1000000)⟩, ⟨areaIndex (0,4,9),false,(739299/1000000)⟩, ⟨areaIndex (0,3,4),false,(733357/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(54519/500000)⟩, ⟨areaIndex (2,3,8),true,(105391/500000)⟩, ⟨areaIndex (1,3,8),true,(40613/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 59 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [37, 30] ⟨areaIndex (0,1,4),true,(148499/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 186, 198, 50, 22, 189, 173],⟨areaIndex (3,7,9),true,(4967/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[167, 17, 198, 51, 213, 166],⟨areaIndex (0,2,7),false,(88449/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[167, 22, 199, 17, 204, 13, 175],⟨areaIndex (3,7,8),true,(108783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 26, 16, 205, 200, 2, 4],⟨areaIndex (7,8,9),true,(127497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[166, 6, 28, 21, 196, 188, 44],⟨areaIndex (2,7,9),true,(118103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[167, 28, 10, 17, 214, 39, 205],⟨areaIndex (0,5,8),true,(13231/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[168, 29, 11, 18, 198, 190, 46],⟨areaIndex (2,8,9),true,(240077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[38, 28, 193, 31, 174, 14],⟨areaIndex (0,4,7),false,(90591/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 29, 194, 32, 33, 49, 19],⟨areaIndex (2,3,7),true,(226507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[168, 179, 54, 14, 176, 175],⟨areaIndex (0,1,8),false,(487507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[168, 12, 193, 1, 168],⟨areaIndex (3,4,7),false,(541811/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(541811/1000000)⟩, ⟨areaIndex (0,1,8),false,(487507/1000000)⟩, ⟨areaIndex (2,3,7),true,(226507/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(90591/250000)⟩, ⟨areaIndex (2,8,9),true,(240077/1000000)⟩, ⟨areaIndex (0,5,8),true,(13231/62500)⟩,
   ⟨areaIndex (2,7,9),true,(118103/500000)⟩, ⟨areaIndex (7,8,9),true,(127497/1000000)⟩, ⟨areaIndex (3,7,8),true,(108783/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(88449/250000)⟩, ⟨areaIndex (3,7,9),true,(4967/50000)⟩, ⟨areaIndex (0,1,4),true,(148499/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[41, 32, 21, 194, 223, 11, 49],⟨areaIndex (0,1,7),true,(18713/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,4, true⟩,[169, 13, 7, 195, 38, 54],⟨areaIndex (1,4,7),true,(67963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[170, 14, 8, 196, 170],⟨areaIndex (2,7,9),false,(378403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[171, 15, 9, 197, 171],⟨areaIndex (4,7,9),false,(494017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[172, 185, 8, 19, 220, 21],⟨areaIndex (0,4,8),true,(203913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[173, 186, 9, 20, 57, 193],⟨areaIndex (3,4,8),true,(119351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[6, 38, 14, 0, 206, 59, 33],⟨areaIndex (1,8,9),true,(30757/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[7, 39, 15, 1, 202, 58, 13],⟨areaIndex (2,8,9),true,(253277/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[205, 15],⟨areaIndex (1,4,9),true,(727347/1000000)⟩⟩, .regular ⟨.polynomial 34,[30, 17],⟨areaIndex (2,3,4),true,(724671/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[31, 17],⟨areaIndex (2,4,9),true,(148677/200000)⟩⟩, .regular ⟨.polynomial 60,[10, 41, 39],⟨areaIndex (0,1,3),true,(58491/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(58491/125000)⟩, ⟨areaIndex (2,4,9),true,(148677/200000)⟩, ⟨areaIndex (2,3,4),true,(724671/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(727347/1000000)⟩, ⟨areaIndex (2,8,9),true,(253277/1000000)⟩, ⟨areaIndex (1,8,9),true,(30757/125000)⟩,
   ⟨areaIndex (3,4,8),true,(119351/1000000)⟩, ⟨areaIndex (0,4,8),true,(203913/1000000)⟩, ⟨areaIndex (4,7,9),false,(494017/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(378403/1000000)⟩, ⟨areaIndex (1,4,7),true,(67963/500000)⟩, ⟨areaIndex (0,1,7),true,(18713/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[11, 221, 209],⟨areaIndex (0,1,8),true,(41963/125000)⟩⟩, .regular ⟨.polynomial 61,[12, 221, 40],⟨areaIndex (0,1,9),true,(1143/2500)⟩⟩,
   .regular ⟨.polynomial 38,[40, 44, 16],⟨areaIndex (0,2,3),true,(117311/250000)⟩⟩, .regular ⟨.polynomial 39,[41, 223, 21],⟨areaIndex (0,2,9),true,(451439/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[229, 21, 203],⟨areaIndex (0,3,5),true,(6214/15625)⟩⟩, .regular ⟨.polynomial 0,[12, 46, 198],⟨areaIndex (0,4,9),true,(446723/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 215, 50],⟨areaIndex (1,4,8),true,(365573/1000000)⟩⟩, .regular ⟨.polynomial 2,[187, 11, 200],⟨areaIndex (2,4,8),false,(238473/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 28, 52],⟨areaIndex (3,4,7),true,(364781/1000000)⟩⟩, .regular ⟨.polynomial 44,[53, 202, 28],⟨areaIndex (4,7,9),true,(44643/125000)⟩⟩,
   .regular ⟨.polynomial 62,[245, 5, 242, 7, 201],⟨areaIndex (0,2,5),true,(116017/1000000)⟩⟩, .regular ⟨.polynomial 4,[246, 12, 239, 226, 199],⟨areaIndex (1,2,4),true,(128429/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(128429/1000000)⟩, ⟨areaIndex (0,2,5),true,(116017/1000000)⟩, ⟨areaIndex (4,7,9),true,(44643/125000)⟩,
   ⟨areaIndex (3,4,7),true,(364781/1000000)⟩, ⟨areaIndex (2,4,8),false,(238473/500000)⟩, ⟨areaIndex (1,4,8),true,(365573/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(446723/1000000)⟩, ⟨areaIndex (0,3,5),true,(6214/15625)⟩, ⟨areaIndex (0,2,9),true,(451439/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(117311/250000)⟩, ⟨areaIndex (0,1,9),true,(1143/2500)⟩, ⟨areaIndex (0,1,8),true,(41963/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[0, 219, 227, 14, 192],⟨areaIndex (1,2,3),true,(771/8000)⟩⟩, .regular ⟨.polynomial 66,[230, 3, 52, 219, 22],⟨areaIndex (1,4,7),true,(140491/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 207, 41, 210, 40],⟨areaIndex (3,4,8),true,(8157/62500)⟩⟩, .regular ⟨.polynomial 51,[11, 211, 56, 222, 41],⟨areaIndex (0,3,9),true,(142811/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 57, 225, 10, 9, 236, 205],⟨areaIndex (4,7,8),true,(73993/500000)⟩⟩, .regular ⟨.polynomial 13,[39, 245, 237, 19, 1, 223, 197],⟨areaIndex (0,3,7),true,(15493/125000)⟩⟩,
   .regular ⟨.polynomial 14,[243, 19, 214, 246, 2, 45, 199],⟨areaIndex (0,8,9),true,(39909/250000)⟩⟩, .regular ⟨.polynomial 15,[39, 7, 228, 21, 54, 225, 11],⟨areaIndex (1,3,7),true,(13137/62500)⟩⟩,
   .regular ⟨.polynomial 16,[229, 21, 39, 8, 25, 226, 12],⟨areaIndex (1,7,9),true,(227263/1000000)⟩⟩, .regular ⟨.polynomial 63,[44, 39, 15, 238, 19, 227, 203],⟨areaIndex (0,2,7),true,(67293/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 44, 23, 2, 237, 13, 204],⟨areaIndex (2,3,7),true,(57311/250000)⟩⟩, .regular ⟨.polynomial 54,[20, 218, 18, 50, 12, 8, 171],⟨areaIndex (0,4,8),true,(213313/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(213313/1000000)⟩, ⟨areaIndex (2,3,7),true,(57311/250000)⟩, ⟨areaIndex (0,2,7),true,(67293/500000)⟩,
   ⟨areaIndex (1,7,9),true,(227263/1000000)⟩, ⟨areaIndex (1,3,7),true,(13137/62500)⟩, ⟨areaIndex (0,8,9),true,(39909/250000)⟩,
   ⟨areaIndex (0,3,7),true,(15493/125000)⟩, ⟨areaIndex (4,7,8),true,(73993/500000)⟩, ⟨areaIndex (0,3,9),true,(142811/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(8157/62500)⟩, ⟨areaIndex (1,4,7),true,(140491/1000000)⟩, ⟨areaIndex (1,2,3),true,(771/8000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 55,[4, 217, 44, 27, 233, 224, 32],⟨areaIndex (1,3,8),true,(217239/1000000)⟩⟩, .regular ⟨.polynomial 56,[2, 218, 45, 26, 58, 225, 33],⟨areaIndex (2,3,8),true,(14211/62500)⟩⟩,
   .regular ⟨.polynomial 57,[14, 45, 27, 235, 241, 9, 208],⟨areaIndex (2,7,8),true,(112141/1000000)⟩⟩, .regular ⟨.polynomial 64,[27, 217, 212],⟨areaIndex (0,3,4),false,(70257/100000)⟩⟩,
   .regular ⟨.polynomial 65,[218, 26, 210],⟨areaIndex (0,4,9),false,(356649/500000)⟩⟩, .regular ⟨.polynomial 68,[50, 44, 235],⟨areaIndex (0,2,4),false,(15579/25000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 11, 223],⟨areaIndex (0,4,9),true,(465949/1000000)⟩⟩, .regular ⟨.polynomial 25,[216, 6, 16],⟨areaIndex (1,4,8),false,(53749/100000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 241, 15],⟨areaIndex (1,4,8),true,(381477/1000000)⟩⟩, .regular ⟨.polynomial 27,[239, 6, 16],⟨areaIndex (2,4,8),true,(353127/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 214, 227],⟨areaIndex (2,8,9),false,(47137/125000)⟩⟩, .regular ⟨.polynomial 29,[20, 55, 18],⟨areaIndex (3,4,7),true,(387281/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(387281/1000000)⟩, ⟨areaIndex (2,8,9),false,(47137/125000)⟩, ⟨areaIndex (2,4,8),true,(353127/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(381477/1000000)⟩, ⟨areaIndex (1,4,8),false,(53749/100000)⟩, ⟨areaIndex (0,4,9),true,(465949/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(15579/25000)⟩, ⟨areaIndex (0,4,9),false,(356649/500000)⟩, ⟨areaIndex (0,3,4),false,(70257/100000)⟩,
   ⟨areaIndex (2,7,8),true,(112141/1000000)⟩, ⟨areaIndex (2,3,8),true,(14211/62500)⟩, ⟨areaIndex (1,3,8),true,(217239/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[19, 229, 55],⟨areaIndex (4,7,9),true,(368483/1000000)⟩⟩, .support 59 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 5] ⟨areaIndex (0,1,4),true,(159323/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 247, 259, 49, 22, 250, 234],⟨areaIndex (3,7,9),true,(51251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[227, 57, 259, 17, 264, 13, 235],⟨areaIndex (3,7,8),true,(111007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 25, 16, 265, 260, 1, 3],⟨areaIndex (7,8,9),true,(2647/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[12, 234, 22, 17, 11, 229],⟨areaIndex (0,2,8),false,(587663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[227, 6, 28, 22, 227],⟨areaIndex (1,4,7),false,(35971/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[228, 7, 29, 23, 258, 250, 44],⟨areaIndex (2,7,9),true,(247427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[12, 27, 253, 30, 31, 46, 18],⟨areaIndex (2,3,7),true,(7479/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[226, 9, 251, 0, 226],⟨areaIndex (3,4,7),false,(52899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[38, 29, 19, 252, 281, 8, 45],⟨areaIndex (0,1,7),true,(155919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[227, 10, 3, 253, 262, 229],⟨areaIndex (1,7,9),false,(69473/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(69473/200000)⟩, ⟨areaIndex (0,1,7),true,(155919/1000000)⟩, ⟨areaIndex (3,4,7),false,(52899/100000)⟩,
   ⟨areaIndex (2,3,7),true,(7479/31250)⟩, ⟨areaIndex (2,7,9),true,(247427/1000000)⟩, ⟨areaIndex (1,4,7),false,(35971/125000)⟩,
   ⟨areaIndex (0,2,8),false,(587663/1000000)⟩, ⟨areaIndex (7,8,9),true,(2647/20000)⟩, ⟨areaIndex (3,7,8),true,(111007/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51251/500000)⟩, ⟨areaIndex (0,1,4),true,(159323/1000000)⟩, ⟨areaIndex (4,7,9),true,(368483/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[228, 11, 4, 254, 228],⟨areaIndex (2,7,9),false,(18087/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[229, 12, 5, 255, 229],⟨areaIndex (4,7,9),false,(120699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[230, 243, 54, 16, 278, 19],⟨areaIndex (0,4,8),true,(224161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[5, 34, 11, 36, 263, 54, 30],⟨areaIndex (1,8,9),true,(259241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 35, 12, 37, 259, 53, 8],⟨areaIndex (2,8,9),true,(267581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[3, 12, 246, 36, 41, 270, 268],⟨areaIndex (1,2,8),true,(12839/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[4, 13, 247, 37, 11, 236],⟨areaIndex (1,4,8),false,(263739/500000)⟩⟩, .regular ⟨.polynomial 34,[28, 15],⟨areaIndex (2,3,4),true,(364999/500000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 15],⟨areaIndex (2,4,9),true,(751341/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 39, 37],⟨areaIndex (0,1,3),true,(98011/200000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 278, 37],⟨areaIndex (0,1,9),true,(238091/500000)⟩⟩, .regular ⟨.polynomial 39,[37, 279, 15],⟨areaIndex (0,2,9),true,(475013/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(475013/1000000)⟩, ⟨areaIndex (0,1,9),true,(238091/500000)⟩, ⟨areaIndex (0,1,3),true,(98011/200000)⟩,
   ⟨areaIndex (2,4,9),true,(751341/1000000)⟩, ⟨areaIndex (2,3,4),true,(364999/500000)⟩, ⟨areaIndex (1,4,8),false,(263739/500000)⟩,
   ⟨areaIndex (1,2,8),true,(12839/125000)⟩, ⟨areaIndex (2,8,9),true,(267581/1000000)⟩, ⟨areaIndex (1,8,9),true,(259241/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(224161/1000000)⟩, ⟨areaIndex (4,7,9),false,(120699/250000)⟩, ⟨areaIndex (2,7,9),false,(18087/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[9, 41, 253],⟨areaIndex (0,4,9),true,(476797/1000000)⟩⟩, .regular ⟨.polynomial 69,[47, 40, 24],⟨areaIndex (1,4,9),true,(736237/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[242, 9, 255],⟨areaIndex (2,4,8),false,(231321/500000)⟩⟩, .regular ⟨.polynomial 43,[48, 23, 46],⟨areaIndex (3,4,7),true,(77901/200000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 257, 23],⟨areaIndex (4,7,9),true,(46667/125000)⟩⟩, .regular ⟨.polynomial 4,[300, 8, 293, 280, 253],⟨areaIndex (1,2,4),true,(25899/200000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 273, 281, 10, 246],⟨areaIndex (1,2,3),true,(97097/1000000)⟩⟩, .regular ⟨.polynomial 66,[284, 2, 46, 273, 18],⟨areaIndex (1,4,7),true,(19301/125000)⟩⟩,
   .regular ⟨.polynomial 67,[42, 261, 34, 264, 33],⟨areaIndex (3,4,8),true,(35791/250000)⟩⟩, .regular ⟨.polynomial 51,[9, 265, 50, 276, 34],⟨areaIndex (0,3,9),true,(78259/500000)⟩⟩,
   .regular ⟨.polynomial 70,[285, 270, 8, 277, 250],⟨areaIndex (1,3,9),true,(93679/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 52, 280, 10, 38, 291, 260],⟨areaIndex (4,7,8),true,(20007/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20007/125000)⟩, ⟨areaIndex (1,3,9),true,(93679/1000000)⟩, ⟨areaIndex (0,3,9),true,(78259/500000)⟩,
   ⟨areaIndex (3,4,8),true,(35791/250000)⟩, ⟨areaIndex (1,4,7),true,(19301/125000)⟩, ⟨areaIndex (1,2,3),true,(97097/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(25899/200000)⟩, ⟨areaIndex (4,7,9),true,(46667/125000)⟩, ⟨areaIndex (3,4,7),true,(77901/200000)⟩,
   ⟨areaIndex (2,4,8),false,(231321/500000)⟩, ⟨areaIndex (1,4,9),true,(736237/1000000)⟩, ⟨areaIndex (0,4,9),true,(476797/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 71,[297, 10, 268, 34, 2, 39, 257],⟨areaIndex (0,8,9),true,(40383/250000)⟩⟩, .regular ⟨.polynomial 72,[266, 26, 0, 5, 12, 282, 25],⟨areaIndex (0,4,8),true,(241199/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[280, 22, 9, 20, 17, 283, 19],⟨areaIndex (2,7,9),true,(250873/1000000)⟩⟩, .regular ⟨.polynomial 14,[300, 18, 271, 303, 5, 41, 256],⟨areaIndex (0,8,9),true,(16851/100000)⟩⟩,
   .regular ⟨.polynomial 73,[35, 304, 0, 282, 296, 42, 256],⟨areaIndex (0,7,8),true,(18699/200000)⟩⟩, .regular ⟨.polynomial 15,[37, 11, 286, 21, 52, 283, 14],⟨areaIndex (1,3,7),true,(55371/250000)⟩⟩,
   .regular ⟨.polynomial 16,[287, 21, 37, 12, 26, 284, 15],⟨areaIndex (1,7,9),true,(240191/1000000)⟩⟩, .regular ⟨.polynomial 63,[41, 4, 18, 296, 20, 285, 261],⟨areaIndex (0,2,7),true,(145267/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 41, 23, 2, 295, 16, 262],⟨areaIndex (2,3,7),true,(30487/125000)⟩⟩, .regular ⟨.polynomial 74,[47, 42, 274, 0, 24, 41, 35],⟨areaIndex (2,8,9),true,(26897/100000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 275, 42, 20, 291, 282, 32],⟨areaIndex (1,3,8),true,(229857/1000000)⟩⟩, .regular ⟨.polynomial 56,[2, 276, 43, 26, 56, 283, 33],⟨areaIndex (2,3,8),true,(120667/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(120667/500000)⟩, ⟨areaIndex (1,3,8),true,(229857/1000000)⟩, ⟨areaIndex (2,8,9),true,(26897/100000)⟩,
   ⟨areaIndex (2,3,7),true,(30487/125000)⟩, ⟨areaIndex (0,2,7),true,(145267/1000000)⟩, ⟨areaIndex (1,7,9),true,(240191/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(55371/250000)⟩, ⟨areaIndex (0,7,8),true,(18699/200000)⟩, ⟨areaIndex (0,8,9),true,(16851/100000)⟩,
   ⟨areaIndex (2,7,9),true,(250873/1000000)⟩, ⟨areaIndex (0,4,8),true,(241199/1000000)⟩, ⟨areaIndex (0,8,9),true,(40383/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 57,[18, 43, 27, 293, 299, 12, 266],⟨areaIndex (2,7,8),true,(28777/250000)⟩⟩, .regular ⟨.polynomial 64,[27, 275, 270],⟨areaIndex (0,3,4),false,(680443/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[39, 9, 295],⟨areaIndex (0,1,8),true,(171207/500000)⟩⟩, .regular ⟨.polynomial 21,[40, 307, 8],⟨areaIndex (0,1,9),true,(48911/100000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 11, 3],⟨areaIndex (0,2,8),true,(35387/100000)⟩⟩, .regular ⟨.polynomial 24,[15, 13, 282],⟨areaIndex (0,4,9),true,(502709/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[275, 12, 22],⟨areaIndex (3,4,7),false,(509349/1000000)⟩⟩, .regular ⟨.polynomial 25,[276, 8, 22],⟨areaIndex (1,4,8),false,(25611/50000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 301, 20],⟨areaIndex (1,4,8),true,(50933/125000)⟩⟩, .regular ⟨.polynomial 78,[25, 14, 28],⟨areaIndex (1,4,9),true,(153587/200000)⟩⟩,
   .regular ⟨.polynomial 79,[10, 60, 25],⟨areaIndex (2,3,4),true,(5901/8000)⟩⟩, .regular ⟨.polynomial 27,[301, 10, 23],⟨areaIndex (2,4,8),true,(92041/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(92041/250000)⟩, ⟨areaIndex (2,3,4),true,(5901/8000)⟩, ⟨areaIndex (1,4,9),true,(153587/200000)⟩,
   ⟨areaIndex (1,4,8),true,(50933/125000)⟩, ⟨areaIndex (1,4,8),false,(25611/50000)⟩, ⟨areaIndex (3,4,7),false,(509349/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(502709/1000000)⟩, ⟨areaIndex (0,2,8),true,(35387/100000)⟩, ⟨areaIndex (0,1,9),true,(48911/100000)⟩,
   ⟨areaIndex (0,1,8),true,(171207/500000)⟩, ⟨areaIndex (0,3,4),false,(680443/1000000)⟩, ⟨areaIndex (2,7,8),true,(28777/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[0, 276, 289],⟨areaIndex (2,8,9),false,(362059/1000000)⟩⟩, .regular ⟨.polynomial 29,[28, 57, 25],⟨areaIndex (3,4,7),true,(414227/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 291, 57],⟨areaIndex (4,7,9),true,(192703/500000)⟩⟩, .support 59 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [12, 7] ⟨areaIndex (0,1,4),true,(85483/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[58, 15, 23, 20, 30, 307, 296],⟨areaIndex (3,7,9),true,(105441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[289, 26, 321, 21, 326, 17, 297],⟨areaIndex (3,7,8),true,(112877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[16, 33, 28, 327, 14, 31, 8],⟨areaIndex (1,8,9),true,(269031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 34, 29, 328, 323, 2, 4],⟨areaIndex (7,8,9),true,(68687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[289, 6, 36, 26, 289],⟨areaIndex (1,4,7),false,(24953/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[13, 33, 314, 37, 38, 10, 21],⟨areaIndex (2,3,7),true,(32109/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[14, 34, 315, 38, 321, 49, 24],⟨areaIndex (2,7,9),true,(33197/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[289, 300, 4, 14, 7, 17],⟨areaIndex (0,4,8),true,(4987/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(4987/20000)⟩, ⟨areaIndex (2,7,9),true,(33197/125000)⟩, ⟨areaIndex (2,3,7),true,(32109/125000)⟩,
   ⟨areaIndex (1,4,7),false,(24953/100000)⟩, ⟨areaIndex (7,8,9),true,(68687/500000)⟩, ⟨areaIndex (1,8,9),true,(269031/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(112877/1000000)⟩, ⟨areaIndex (3,7,9),true,(105441/1000000)⟩, ⟨areaIndex (0,1,4),true,(85483/500000)⟩,
   ⟨areaIndex (4,7,9),true,(192703/500000)⟩, ⟨areaIndex (3,4,7),true,(414227/1000000)⟩, ⟨areaIndex (2,8,9),false,(362059/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[288, 9, 1, 314, 343, 8, 20],⟨areaIndex (0,1,7),true,(162901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,3, true⟩,[289, 10, 2, 315, 42, 294, 38],⟨areaIndex (1,3,7),false,(157377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[290, 11, 3, 316, 325, 292],⟨areaIndex (1,7,9),false,(65451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[291, 12, 4, 317, 291],⟨areaIndex (2,7,9),false,(344817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[292, 13, 5, 318, 292],⟨areaIndex (4,7,9),false,(464647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[293, 306, 31, 17, 328, 295],⟨areaIndex (1,8,9),false,(378829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[294, 307, 32, 18, 295, 321],⟨areaIndex (2,3,8),false,(168611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[24, 43, 13, 46, 44, 21, 36],⟨areaIndex (1,8,9),true,(284281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[25, 44, 14, 47, 323, 59, 9],⟨areaIndex (2,8,9),true,(287401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[4, 13, 310, 45, 12, 299],⟨areaIndex (1,4,8),false,(496279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,7, true⟩,[5, 14, 311, 46, 5],⟨areaIndex (4,7,8),false,(234273/1000000)⟩⟩, .regular ⟨.polynomial 36,[34, 15],⟨areaIndex (2,4,9),true,(189833/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(189833/250000)⟩, ⟨areaIndex (4,7,8),false,(234273/1000000)⟩, ⟨areaIndex (1,4,8),false,(496279/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(287401/1000000)⟩, ⟨areaIndex (1,8,9),true,(284281/1000000)⟩, ⟨areaIndex (2,3,8),false,(168611/500000)⟩,
   ⟨areaIndex (1,8,9),false,(378829/1000000)⟩, ⟨areaIndex (4,7,9),false,(464647/1000000)⟩, ⟨areaIndex (2,7,9),false,(344817/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(65451/200000)⟩, ⟨areaIndex (1,3,7),false,(157377/500000)⟩, ⟨areaIndex (0,1,7),true,(162901/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[40, 340, 13],⟨areaIndex (0,2,9),true,(503843/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 45, 314],⟨areaIndex (0,4,9),true,(25543/50000)⟩⟩,
   .regular ⟨.polynomial 80,[44, 54, 24],⟨areaIndex (1,3,4),true,(790119/1000000)⟩⟩, .regular ⟨.polynomial 42,[30, 7, 316],⟨areaIndex (1,4,9),true,(156949/200000)⟩⟩,
   .regular ⟨.polynomial 81,[18, 330, 26],⟨areaIndex (2,3,4),true,(764099/1000000)⟩⟩, .regular ⟨.polynomial 2,[305, 8, 318],⟨areaIndex (2,4,8),false,(221411/500000)⟩⟩,
   .regular ⟨.polynomial 43,[57, 24, 54],⟨areaIndex (3,4,7),true,(416097/1000000)⟩⟩, .regular ⟨.polynomial 44,[55, 320, 23],⟨areaIndex (4,7,9),true,(39043/100000)⟩⟩,
   .regular ⟨.polynomial 82,[363, 4, 28, 343, 317],⟨areaIndex (1,2,4),true,(68087/500000)⟩⟩, .regular ⟨.polynomial 83,[346, 12, 344, 44, 17],⟨areaIndex (1,2,8),true,(1357/12500)⟩⟩,
   .regular ⟨.polynomial 66,[347, 2, 51, 336, 18],⟨areaIndex (1,4,7),true,(170083/1000000)⟩⟩, .regular ⟨.polynomial 84,[0, 29, 340, 4, 21],⟨areaIndex (4,7,8),true,(91969/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(91969/500000)⟩, ⟨areaIndex (1,4,7),true,(170083/1000000)⟩, ⟨areaIndex (1,2,8),true,(1357/12500)⟩,
   ⟨areaIndex (1,2,4),true,(68087/500000)⟩, ⟨areaIndex (4,7,9),true,(39043/100000)⟩, ⟨areaIndex (3,4,7),true,(416097/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(221411/500000)⟩, ⟨areaIndex (2,3,4),true,(764099/1000000)⟩, ⟨areaIndex (1,4,9),true,(156949/200000)⟩,
   ⟨areaIndex (1,3,4),true,(790119/1000000)⟩, ⟨areaIndex (0,4,9),true,(25543/50000)⟩, ⟨areaIndex (0,2,9),true,(503843/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 85,[43, 328, 357, 15, 17],⟨areaIndex (0,8,9),true,(176851/1000000)⟩⟩, .regular ⟨.polynomial 86,[40, 31, 342, 64, 14],⟨areaIndex (1,3,8),true,(50631/200000)⟩⟩,
   .regular ⟨.polynomial 87,[0, 327, 41, 330, 20],⟨areaIndex (3,4,8),true,(162177/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 331, 2, 342, 38],⟨areaIndex (0,3,9),true,(34969/200000)⟩⟩,
   .regular ⟨.polynomial 88,[35, 36, 356, 13, 0, 5, 318],⟨areaIndex (0,3,7),true,(136963/1000000)⟩⟩, .regular ⟨.polynomial 71,[362, 13, 333, 37, 1, 44, 322],⟨areaIndex (0,8,9),true,(90441/500000)⟩⟩,
   .regular ⟨.polynomial 72,[331, 29, 0, 7, 16, 347, 27],⟨areaIndex (0,4,8),true,(285479/1000000)⟩⟩, .regular ⟨.polynomial 89,[14, 348, 12, 9, 345, 5, 21],⟨areaIndex (2,3,7),true,(17603/62500)⟩⟩,
   .regular ⟨.polynomial 15,[38, 11, 349, 15, 6, 346, 14],⟨areaIndex (1,3,7),true,(248351/1000000)⟩⟩, .regular ⟨.polynomial 74,[45, 40, 334, 1, 21, 39, 44],⟨areaIndex (3,4,7),true,(52037/125000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 335, 40, 18, 351, 342, 29],⟨areaIndex (1,3,8),true,(3237/12500)⟩⟩, .regular ⟨.polynomial 90,[34, 6, 2],⟨areaIndex (0,1,3),true,(109643/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(109643/200000)⟩, ⟨areaIndex (1,3,8),true,(3237/12500)⟩, ⟨areaIndex (3,4,7),true,(52037/125000)⟩,
   ⟨areaIndex (1,3,7),true,(248351/1000000)⟩, ⟨areaIndex (2,3,7),true,(17603/62500)⟩, ⟨areaIndex (0,4,8),true,(285479/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(90441/500000)⟩, ⟨areaIndex (0,3,7),true,(136963/1000000)⟩, ⟨areaIndex (0,3,9),true,(34969/200000)⟩,
   ⟨areaIndex (3,4,8),true,(162177/1000000)⟩, ⟨areaIndex (1,3,8),true,(50631/200000)⟩, ⟨areaIndex (0,8,9),true,(176851/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 77,[3, 13, 2],⟨areaIndex (1,3,4),true,(83473/100000)⟩⟩, .regular ⟨.polynomial 77,[330, 4, 14],⟨areaIndex (3,4,7),false,(466807/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[331, 3, 11],⟨areaIndex (1,4,8),false,(58013/125000)⟩⟩, .regular ⟨.polynomial 26,[0, 356, 15],⟨areaIndex (1,4,7),false,(93583/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 46, 16],⟨areaIndex (3,4,7),true,(28687/62500)⟩⟩, .support 91 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [1, 339] ⟨areaIndex (0,4,7),false,(16221/62500)⟩,
   .support 92 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [4, 0] ⟨areaIndex (0,3,4),false,(78187/125000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[0, 16, 12, 376, 7, 6],⟨areaIndex (1,3,8),true,(266249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,8, true⟩,[337, 3, 21, 11, 0, 5],⟨areaIndex (1,7,8),false,(16629/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(16629/200000)⟩, ⟨areaIndex (1,3,8),true,(266249/1000000)⟩, ⟨areaIndex (0,3,4),false,(78187/125000)⟩,
   ⟨areaIndex (0,4,7),false,(16221/62500)⟩, ⟨areaIndex (3,4,7),true,(28687/62500)⟩, ⟨areaIndex (1,4,7),false,(93583/500000)⟩,
   ⟨areaIndex (1,4,8),false,(58013/125000)⟩, ⟨areaIndex (3,4,7),false,(466807/1000000)⟩, ⟨areaIndex (1,3,4),true,(83473/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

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
  exact false_of_endpoints (l := 362) (u := 0)
    (index := areaIndex (1,7,8)) (low := (93/1000))
    (high := (16629/200000)) hb28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpppStage0
