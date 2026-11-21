module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((122747/1000000),(303213/500000)), ((26503/250000),(26267/50000)), ((281153/500000),(107817/125000)), ((26007/62500),(797567/1000000)), ((281153/500000),(107817/125000)), ((516321/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((50813/200000),(192547/250000)), ((161071/500000),(331131/500000)), ((129649/1000000),(277817/500000)), ((552929/1000000),(446151/500000)), ((186129/250000),(1)), ((122771/1000000),(272759/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2057825107/2500000000)⟩, ⟨areaIndex (3,5,9),false,(181628598143/250000000000)⟩, ⟨areaIndex (3,4,5),false,(71264108753/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(295534011127/500000000000)⟩, ⟨areaIndex (2,4,5),false,(107817/125000)⟩, ⟨areaIndex (2,3,9),false,(36919270053/125000000000)⟩,
   ⟨areaIndex (1,4,5),false,(107817/125000)⟩, ⟨areaIndex (1,2,4),false,(189131/250000)⟩, ⟨areaIndex (0,4,9),false,(54827469041/62500000000)⟩,
   ⟨areaIndex (0,2,9),false,(209401521949/500000000000)⟩, ⟨areaIndex (0,2,4),false,(107817/125000)⟩, ⟨areaIndex (0,1,4),false,(91228052687/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(53735891247/125000000000)⟩,
   ⟨areaIndex (2,3,4),true,(17183/125000)⟩, ⟨areaIndex (1,5,9),true,(44415422159/250000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(23183860197/50000000000)⟩,
   ⟨areaIndex (1,3,4),true,(51430899467/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(281153/500000)⟩,
   ⟨areaIndex (0,2,3),true,(28770789969/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (2057825107/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (181628598143/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (71264108753/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (295534011127/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (107817/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (36919270053/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (107817/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (189131/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54827469041/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (209401521949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (107817/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (91228052687/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (53735891247/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (17183/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (44415422159/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (23183860197/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (51430899467/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (281153/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28770789969/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 3 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 5 4 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 1 4 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 2 4 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 2 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 1 2 4 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 8 9 1 4 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,7,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,7,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,3,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 2 1 4 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 3 1 4 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 3 5 2 4 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,4,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,4,8) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,8,9) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 4 2 3 5 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 5 0 2 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,3,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,2,4,7)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (2,3,5,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 7 2 3 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 7 3 4 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 3 5 2 4 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 3 8 0 2 4 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 4 7 0 1 2 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,5,7,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (2,3,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def terms76 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-1023/1000),[(1,2,3)]), ((1023/1000),[(2,3,7)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 4) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation77 : Relation := .fan (2,4,5) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (4,5,9) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨1,2,4,5,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 1 9 2 3 4 5

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 2 5 1 3 8 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 4 7 1 2 5 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 7 8 1 2 3 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (2,4,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (2,5,7,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (1,4,5) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   clause76_holds S hs,
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 35, 18],⟨areaIndex (1,4,8),false,(84567/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 19, 14],⟨areaIndex (4,8,9),false,(637131/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 20, 17],⟨areaIndex (5,8,9),false,(451131/1000000)⟩⟩, .regular ⟨.polynomial 2,[56, 40, 55, 45, 14],⟨areaIndex (1,2,5),true,(20057/200000)⟩⟩,
   .regular ⟨.polynomial 3,[57, 33, 54, 44, 13],⟨areaIndex (1,2,4),true,(72759/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 34, 45, 35, 12],⟨areaIndex (2,5,9),true,(97641/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 25, 42, 36, 12],⟨areaIndex (2,4,7),true,(60949/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 24, 44, 36, 11],⟨areaIndex (1,4,9),true,(23989/125000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 25, 0, 27, 14],⟨areaIndex (4,7,9),true,(17113/125000)⟩⟩, .regular ⟨.polynomial 8,[61, 39, 56, 5, 15],⟨areaIndex (0,2,5),true,(53633/500000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 28, 47, 33, 12],⟨areaIndex (1,5,8),true,(94423/500000)⟩⟩, .regular ⟨.polynomial 10,[43, 29, 41, 34, 13],⟨areaIndex (2,5,8),true,(91667/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(91667/500000)⟩, ⟨areaIndex (1,5,8),true,(94423/500000)⟩, ⟨areaIndex (0,2,5),true,(53633/500000)⟩,
   ⟨areaIndex (4,7,9),true,(17113/125000)⟩, ⟨areaIndex (1,4,9),true,(23989/125000)⟩, ⟨areaIndex (2,4,7),true,(60949/500000)⟩,
   ⟨areaIndex (2,5,9),true,(97641/1000000)⟩, ⟨areaIndex (1,2,4),true,(72759/500000)⟩, ⟨areaIndex (1,2,5),true,(20057/200000)⟩,
   ⟨areaIndex (5,8,9),false,(451131/1000000)⟩, ⟨areaIndex (4,8,9),false,(637131/1000000)⟩, ⟨areaIndex (1,4,8),false,(84567/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[35, 29, 34, 30, 14],⟨areaIndex (5,8,9),true,(158721/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 28, 33, 31, 10],⟨areaIndex (3,4,8),true,(11503/100000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 31, 8, 39, 15],⟨areaIndex (2,4,9),true,(12667/125000)⟩⟩, .regular ⟨.polynomial 14,[36, 7, 27, 54, 35, 51, 14],⟨areaIndex (3,7,9),true,(93013/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 8, 28, 53, 3, 52, 15],⟨areaIndex (5,7,9),true,(359/2500)⟩⟩, .regular ⟨.polynomial 16,[33, 51, 29, 54, 8, 6, 15],⟨areaIndex (1,5,7),true,(41953/250000)⟩⟩,
   .regular ⟨.polynomial 17,[51, 0, 44, 59, 50, 54, 22],⟨areaIndex (1,3,7),true,(103177/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 31, 53, 35, 11, 33, 19],⟨areaIndex (1,7,8),true,(60083/500000)⟩⟩,
   .regular ⟨.polynomial 19,[50, 32, 14, 36, 5, 34, 20],⟨areaIndex (2,7,8),true,(100891/1000000)⟩⟩, .regular ⟨.polynomial 20,[71, 4, 68, 49, 11, 12, 25],⟨areaIndex (0,7,9),true,(140723/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 9, 59, 49, 18, 37, 26],⟨areaIndex (1,8,9),true,(33511/250000)⟩⟩, .regular ⟨.polynomial 22,[60, 35, 42, 0, 59, 10, 21],⟨areaIndex (1,5,7),true,(91583/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(91583/500000)⟩, ⟨areaIndex (1,8,9),true,(33511/250000)⟩, ⟨areaIndex (0,7,9),true,(140723/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100891/1000000)⟩, ⟨areaIndex (1,7,8),true,(60083/500000)⟩, ⟨areaIndex (1,3,7),true,(103177/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(41953/250000)⟩, ⟨areaIndex (5,7,9),true,(359/2500)⟩, ⟨areaIndex (3,7,9),true,(93013/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(12667/125000)⟩, ⟨areaIndex (3,4,8),true,(11503/100000)⟩, ⟨areaIndex (5,8,9),true,(158721/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[60, 4, 40],⟨areaIndex (1,4,8),true,(153083/500000)⟩⟩, .regular ⟨.polynomial 24,[29, 13, 43],⟨areaIndex (2,4,8),false,(293101/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 5, 42],⟨areaIndex (2,4,8),true,(315789/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 50, 45],⟨areaIndex (3,4,5),true,(30103/100000)⟩⟩,
   .regular ⟨.polynomial 27,[52, 12, 11],⟨areaIndex (3,5,9),true,(329613/1000000)⟩⟩, .regular ⟨.polynomial 28,[50, 13, 41],⟨areaIndex (3,8,9),true,(279013/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 21, 13],⟨areaIndex (4,5,7),false,(542627/1000000)⟩⟩, .regular ⟨.polynomial 30,[47, 22, 43],⟨areaIndex (4,8,9),true,(40363/125000)⟩⟩,
   .regular ⟨.polynomial 31,[79],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,5),false,(69897/100000)⟩⟩,
   .regular ⟨.polynomial 33,[64],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[43, 26, 13, 81, 88, 30, 75],⟨areaIndex (1,2,7),true,(6339/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6339/62500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(69897/100000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(40363/125000)⟩, ⟨areaIndex (4,5,7),false,(542627/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(279013/1000000)⟩, ⟨areaIndex (3,5,9),true,(329613/1000000)⟩, ⟨areaIndex (3,4,5),true,(30103/100000)⟩,
   ⟨areaIndex (2,4,8),true,(315789/1000000)⟩, ⟨areaIndex (2,4,8),false,(293101/500000)⟩, ⟨areaIndex (1,4,8),true,(153083/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[42, 55, 12, 72, 79, 69, 68],⟨areaIndex (2,3,7),true,(27753/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[43, 55, 26, 12, 76, 9],⟨areaIndex (3,4,8),true,(25807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[12, 54, 17, 31, 5, 85, 82],⟨areaIndex (0,5,7),true,(3863/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 55, 18, 32, 70, 64, 9],⟨areaIndex (3,7,9),true,(823/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[42, 58, 63, 2, 79, 46],⟨areaIndex (1,4,8),false,(273787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[43, 59, 64, 3, 6, 7],⟨areaIndex (2,3,8),false,(520847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[44, 60, 65, 4, 75, 46],⟨areaIndex (2,4,8),false,(558709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[45, 61, 66, 5, 68, 43],⟨areaIndex (4,8,9),false,(539413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[46, 62, 67, 6, 15, 61],⟨areaIndex (5,8,9),true,(166977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[14, 59, 61, 63, 40, 41, 9],⟨areaIndex (1,2,8),true,(13529/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[46, 1, 14, 64, 46],⟨areaIndex (5,8,9),false,(407227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 59, 38, 63, 42, 1, 87],⟨areaIndex (1,2,7),true,(331/3125)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(331/3125)⟩, ⟨areaIndex (5,8,9),false,(407227/1000000)⟩, ⟨areaIndex (1,2,8),true,(13529/125000)⟩,
   ⟨areaIndex (5,8,9),true,(166977/1000000)⟩, ⟨areaIndex (4,8,9),false,(539413/1000000)⟩, ⟨areaIndex (2,4,8),false,(558709/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(520847/1000000)⟩, ⟨areaIndex (1,4,8),false,(273787/500000)⟩, ⟨areaIndex (3,7,9),true,(823/6250)⟩,
   ⟨areaIndex (0,5,7),true,(3863/25000)⟩, ⟨areaIndex (3,4,8),true,(25807/200000)⟩, ⟨areaIndex (2,3,7),true,(27753/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[4, 60, 39, 64, 85, 37, 82],⟨areaIndex (1,5,7),true,(269521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 61, 40, 65, 79, 37, 43],⟨areaIndex (2,5,7),true,(3472/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[6, 62, 41, 66, 67, 5],⟨areaIndex (5,7,9),true,(162031/1000000)⟩⟩, .regular ⟨.polynomial 34,[31, 65],⟨areaIndex (1,4,5),true,(45001/62500)⟩⟩,
   .regular ⟨.polynomial 35,[31, 66],⟨areaIndex (2,4,5),true,(700741/1000000)⟩⟩, .regular ⟨.polynomial 36,[101, 14, 77],⟨areaIndex (0,3,5),true,(8513/25000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 5, 78],⟨areaIndex (1,3,5),true,(232849/500000)⟩⟩, .regular ⟨.polynomial 38,[18, 5, 79],⟨areaIndex (2,3,5),true,(453973/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 79, 74],⟨areaIndex (3,4,5),true,(63007/200000)⟩⟩, .regular ⟨.polynomial 40,[81, 17, 6],⟨areaIndex (3,5,9),true,(386711/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[79, 18, 70],⟨areaIndex (3,8,9),true,(3971/12500)⟩⟩, .regular ⟨.polynomial 42,[112, 6, 26, 54, 69],⟨areaIndex (1,2,5),true,(1916/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(1916/15625)⟩, ⟨areaIndex (3,8,9),true,(3971/12500)⟩, ⟨areaIndex (3,5,9),true,(386711/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(63007/200000)⟩, ⟨areaIndex (2,3,5),true,(453973/1000000)⟩, ⟨areaIndex (1,3,5),true,(232849/500000)⟩,
   ⟨areaIndex (0,3,5),true,(8513/25000)⟩, ⟨areaIndex (2,4,5),true,(700741/1000000)⟩, ⟨areaIndex (1,4,5),true,(45001/62500)⟩,
   ⟨areaIndex (5,7,9),true,(162031/1000000)⟩, ⟨areaIndex (2,5,7),true,(3472/15625)⟩, ⟨areaIndex (1,5,7),true,(269521/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[113, 45, 110, 100, 69],⟨areaIndex (1,2,4),true,(147369/1000000)⟩⟩, .regular ⟨.polynomial 43,[28, 46, 110, 8, 71],⟨areaIndex (2,5,9),true,(108333/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[95, 0, 93, 9, 28],⟨areaIndex (2,4,9),true,(114541/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 82, 99, 10, 69],⟨areaIndex (2,4,7),true,(123223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 81, 12, 1, 68],⟨areaIndex (1,4,9),true,(53547/250000)⟩⟩, .regular ⟨.polynomial 7,[101, 82, 0, 84, 71],⟨areaIndex (4,7,9),true,(14411/100000)⟩⟩,
   .regular ⟨.polynomial 45,[31, 66, 3, 9, 13],⟨areaIndex (3,4,9),false,(307951/1000000)⟩⟩, .regular ⟨.polynomial 46,[34, 86, 114, 17, 71],⟨areaIndex (0,5,7),true,(162123/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 86, 115, 91, 70],⟨areaIndex (0,5,8),true,(101059/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 87, 17, 92, 71],⟨areaIndex (1,5,8),true,(9671/50000)⟩⟩,
   .regular ⟨.polynomial 11,[93, 87, 12, 88, 72],⟨areaIndex (5,8,9),true,(176291/1000000)⟩⟩, .regular ⟨.polynomial 12,[94, 39, 12, 89, 24],⟨areaIndex (3,4,8),true,(36573/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(36573/250000)⟩, ⟨areaIndex (5,8,9),true,(176291/1000000)⟩, ⟨areaIndex (1,5,8),true,(9671/50000)⟩,
   ⟨areaIndex (0,5,8),true,(101059/1000000)⟩, ⟨areaIndex (0,5,7),true,(162123/1000000)⟩, ⟨areaIndex (3,4,9),false,(307951/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14411/100000)⟩, ⟨areaIndex (1,4,9),true,(53547/250000)⟩, ⟨areaIndex (2,4,7),true,(123223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(114541/1000000)⟩, ⟨areaIndex (2,5,9),true,(108333/1000000)⟩, ⟨areaIndex (1,2,4),true,(147369/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[20, 121, 89, 125, 7, 39, 82],⟨areaIndex (1,5,9),true,(221743/1000000)⟩⟩, .regular ⟨.polynomial 15,[87, 8, 85, 21, 2, 109, 32],⟨areaIndex (5,7,9),true,(94303/500000)⟩⟩,
   .regular ⟨.polynomial 17,[107, 25, 17, 26, 18, 110, 78],⟨areaIndex (1,3,7),true,(32647/250000)⟩⟩, .regular ⟨.polynomial 49,[23, 106, 92, 118, 2, 108, 41],⟨areaIndex (1,4,9),true,(57937/250000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 99, 55, 19, 49, 100, 42],⟨areaIndex (4,7,8),true,(25971/250000)⟩⟩, .regular ⟨.polynomial 18,[25, 89, 4, 0, 1, 91, 77],⟨areaIndex (1,7,8),true,(67759/500000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 90, 16, 1, 15, 92, 78],⟨areaIndex (2,7,8),true,(21157/200000)⟩⟩, .regular ⟨.polynomial 51,[127, 11, 103],⟨areaIndex (0,3,5),true,(348123/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[125, 11, 98],⟨areaIndex (0,4,5),true,(287059/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 32, 105],⟨areaIndex (1,3,5),true,(493109/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[118, 4, 5],⟨areaIndex (1,4,8),true,(166201/500000)⟩⟩, .regular ⟨.polynomial 26,[11, 106, 101],⟨areaIndex (3,4,5),true,(83073/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(83073/250000)⟩, ⟨areaIndex (1,4,8),true,(166201/500000)⟩, ⟨areaIndex (1,3,5),true,(493109/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(287059/1000000)⟩, ⟨areaIndex (0,3,5),true,(348123/1000000)⟩, ⟨areaIndex (2,7,8),true,(21157/200000)⟩,
   ⟨areaIndex (1,7,8),true,(67759/500000)⟩, ⟨areaIndex (4,7,8),true,(25971/250000)⟩, ⟨areaIndex (1,4,9),true,(57937/250000)⟩,
   ⟨areaIndex (1,3,7),true,(32647/250000)⟩, ⟨areaIndex (5,7,9),true,(94303/500000)⟩, ⟨areaIndex (1,5,9),true,(221743/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[108, 44, 10],⟨areaIndex (3,5,9),true,(206643/500000)⟩⟩, .regular ⟨.polynomial 54,[103, 8, 99],⟨areaIndex (4,5,7),true,(72471/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 20, 98],⟨areaIndex (4,8,9),true,(170497/500000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (0,2,5),true,(287059/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,5),false,(166927/250000)⟩⟩, .regular ⟨.polynomial 32,[33],⟨areaIndex (3,4,5),false,(546027/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[37],⟨areaIndex (2,3,4),false,(299259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[97, 5, 42, 127, 97],⟨areaIndex (1,5,7),false,(119913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[98, 6, 43, 128, 135, 125, 36],⟨areaIndex (2,3,7),true,(72907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[99, 7, 44, 129, 32, 40],⟨areaIndex (2,4,7),true,(125083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[100, 8, 45, 130, 18, 111],⟨areaIndex (4,7,9),true,(76357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[101, 113, 25, 12, 134, 11],⟨areaIndex (3,4,8),true,(150239/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(150239/1000000)⟩, ⟨areaIndex (4,7,9),true,(76357/500000)⟩, ⟨areaIndex (2,4,7),true,(125083/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(72907/500000)⟩, ⟨areaIndex (1,5,7),false,(119913/250000)⟩, ⟨areaIndex (2,3,4),false,(299259/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(546027/1000000)⟩, ⟨areaIndex (2,3,5),false,(166927/250000)⟩, ⟨areaIndex (0,2,5),true,(287059/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(170497/500000)⟩, ⟨areaIndex (4,5,7),true,(72471/250000)⟩, ⟨areaIndex (3,5,9),true,(206643/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[54, 117, 17, 3, 8, 16, 27],⟨areaIndex (0,5,7),true,(184449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[54, 20, 18, 3, 128, 122, 38],⟨areaIndex (3,7,9),true,(143301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 116, 121, 2, 149, 148, 10],⟨areaIndex (0,2,8),true,(334049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[9, 117, 122, 3, 19, 18],⟨areaIndex (0,5,8),true,(13523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[10, 118, 123, 4, 139, 106],⟨areaIndex (1,4,8),false,(533681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[11, 119, 124, 5, 19, 49],⟨areaIndex (1,5,8),true,(10331/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[12, 120, 125, 6, 11, 13],⟨areaIndex (2,3,8),false,(491229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[13, 121, 126, 7, 136, 107],⟨areaIndex (2,4,8),false,(545307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 122, 127, 8, 48, 51],⟨areaIndex (2,5,8),true,(3073/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 123, 128, 9, 38, 106],⟨areaIndex (3,8,9),false,(132871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[16, 124, 129, 10, 131, 106],⟨areaIndex (4,8,9),false,(263449/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[17, 125, 130, 11, 22, 124],⟨areaIndex (5,8,9),true,(94297/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(94297/500000)⟩, ⟨areaIndex (4,8,9),false,(263449/500000)⟩, ⟨areaIndex (3,8,9),false,(132871/250000)⟩,
   ⟨areaIndex (2,5,8),true,(3073/15625)⟩, ⟨areaIndex (2,4,8),false,(545307/1000000)⟩, ⟨areaIndex (2,3,8),false,(491229/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(10331/50000)⟩, ⟨areaIndex (1,4,8),false,(533681/1000000)⟩, ⟨areaIndex (0,5,8),true,(13523/125000)⟩,
   ⟨areaIndex (0,2,8),true,(334049/1000000)⟩, ⟨areaIndex (3,7,9),true,(143301/1000000)⟩, ⟨areaIndex (0,5,7),true,(184449/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,4, true⟩,[2, 120, 10, 129, 141, 4, 45],⟨areaIndex (2,4,7),false,(155187/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,9, false⟩,[3, 121, 11, 130, 134, 2],⟨areaIndex (4,7,9),false,(32623/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[110, 36, 15, 24, 49, 50, 150],⟨areaIndex (1,2,7),true,(110953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[111, 3, 24, 129, 111],⟨areaIndex (5,8,9),false,(389137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[5, 124, 17, 35, 162, 13, 161],⟨areaIndex (0,2,7),true,(245699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[6, 125, 18, 36, 61, 11, 40],⟨areaIndex (1,5,7),true,(150109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[7, 126, 19, 37, 61, 9, 52],⟨areaIndex (2,5,7),true,(238499/1000000)⟩⟩, .regular ⟨.polynomial 34,[37, 129],⟨areaIndex (1,4,5),true,(91921/125000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 130],⟨areaIndex (2,4,5),true,(141127/200000)⟩⟩, .regular ⟨.polynomial 36,[165, 20, 141],⟨areaIndex (0,3,5),true,(370449/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[163, 18, 136],⟨areaIndex (0,4,5),true,(36773/125000)⟩⟩, .regular ⟨.polynomial 37,[44, 5, 143],⟨areaIndex (1,3,5),true,(261903/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(261903/500000)⟩, ⟨areaIndex (0,4,5),true,(36773/125000)⟩, ⟨areaIndex (0,3,5),true,(370449/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(141127/200000)⟩, ⟨areaIndex (1,4,5),true,(91921/125000)⟩, ⟨areaIndex (2,5,7),true,(238499/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(150109/500000)⟩, ⟨areaIndex (0,2,7),true,(245699/1000000)⟩, ⟨areaIndex (5,8,9),false,(389137/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(110953/1000000)⟩, ⟨areaIndex (4,7,9),false,(32623/100000)⟩, ⟨areaIndex (2,4,7),false,(155187/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[27, 5, 144],⟨areaIndex (2,3,5),true,(477313/1000000)⟩⟩, .regular ⟨.polynomial 56,[27, 42, 44],⟨areaIndex (2,4,8),true,(10461/31250)⟩⟩,
   .regular ⟨.polynomial 39,[26, 145, 140],⟨areaIndex (3,4,5),true,(336239/1000000)⟩⟩, .regular ⟨.polynomial 40,[147, 25, 49],⟨areaIndex (3,5,9),true,(424907/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[145, 26, 136],⟨areaIndex (3,8,9),true,(329301/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 30, 137],⟨areaIndex (4,8,9),true,(174799/500000)⟩⟩,
   .regular ⟨.polynomial 42,[179, 9, 38, 65, 136],⟨areaIndex (1,2,5),true,(15641/125000)⟩⟩, .regular ⟨.polynomial 3,[180, 64, 177, 167, 136],⟨areaIndex (1,2,4),true,(150301/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[40, 65, 177, 11, 138],⟨areaIndex (2,5,9),true,(57101/500000)⟩⟩, .regular ⟨.polynomial 58,[2, 160, 169, 8, 132],⟨areaIndex (1,2,3),true,(94789/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[163, 1, 161, 13, 41],⟨areaIndex (2,4,9),true,(121793/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 45, 167, 14, 137],⟨areaIndex (2,4,7),true,(31649/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(31649/250000)⟩, ⟨areaIndex (2,4,9),true,(121793/1000000)⟩, ⟨areaIndex (1,2,3),true,(94789/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(57101/500000)⟩, ⟨areaIndex (1,2,4),true,(150301/1000000)⟩, ⟨areaIndex (1,2,5),true,(15641/125000)⟩,
   ⟨areaIndex (4,8,9),true,(174799/500000)⟩, ⟨areaIndex (3,8,9),true,(329301/1000000)⟩, ⟨areaIndex (3,5,9),true,(424907/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(336239/1000000)⟩, ⟨areaIndex (2,4,8),true,(10461/31250)⟩, ⟨areaIndex (2,3,5),true,(477313/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 7,[138, 22, 168, 149, 46],⟨areaIndex (1,4,9),false,(149607/200000)⟩⟩, .regular ⟨.polynomial 47,[15, 151, 14, 156, 43],⟨areaIndex (0,5,8),true,(113201/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 152, 18, 157, 44],⟨areaIndex (1,5,8),true,(3351/15625)⟩⟩, .regular ⟨.polynomial 11,[158, 152, 11, 153, 45],⟨areaIndex (5,8,9),true,(190573/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 27, 172, 21, 50],⟨areaIndex (1,2,7),false,(437041/1000000)⟩⟩, .regular ⟨.polynomial 12,[160, 11, 12, 155, 25],⟨areaIndex (3,4,8),true,(649/4000)⟩⟩,
   .regular ⟨.polynomial 60,[178, 155, 65, 7, 5],⟨areaIndex (2,5,9),true,(24477/200000)⟩⟩, .regular ⟨.polynomial 48,[23, 188, 156, 192, 63, 51, 149],⟨areaIndex (1,5,9),true,(57811/250000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 12, 1, 179, 171, 24, 51],⟨areaIndex (1,4,9),true,(235777/1000000)⟩⟩, .regular ⟨.polynomial 15,[155, 0, 153, 25, 5, 177, 40],⟨areaIndex (5,7,9),true,(101221/500000)⟩⟩,
   .regular ⟨.polynomial 17,[175, 28, 19, 31, 21, 178, 146],⟨areaIndex (1,3,7),true,(142563/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 174, 160, 13, 3, 176, 54],⟨areaIndex (1,4,9),true,(31069/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(31069/125000)⟩, ⟨areaIndex (1,3,7),true,(142563/1000000)⟩, ⟨areaIndex (5,7,9),true,(101221/500000)⟩,
   ⟨areaIndex (1,4,9),true,(235777/1000000)⟩, ⟨areaIndex (1,5,9),true,(57811/250000)⟩, ⟨areaIndex (2,5,9),true,(24477/200000)⟩,
   ⟨areaIndex (3,4,8),true,(649/4000)⟩, ⟨areaIndex (1,2,7),false,(437041/1000000)⟩, ⟨areaIndex (5,8,9),true,(190573/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(3351/15625)⟩, ⟨areaIndex (0,5,8),true,(113201/1000000)⟩, ⟨areaIndex (1,4,9),false,(149607/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 62,[31, 167, 65, 26, 45, 168, 55],⟨areaIndex (0,7,8),true,(69719/500000)⟩⟩, .regular ⟨.polynomial 50,[13, 168, 66, 22, 23, 169, 56],⟨areaIndex (4,7,8),true,(14691/125000)⟩⟩,
   .regular ⟨.polynomial 18,[30, 158, 6, 0, 2, 160, 146],⟨areaIndex (1,7,8),true,(18023/125000)⟩⟩, .regular ⟨.polynomial 19,[30, 159, 8, 1, 16, 161, 147],⟨areaIndex (2,7,8),true,(110959/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[196, 3, 169],⟨areaIndex (0,3,8),true,(162719/500000)⟩⟩, .regular ⟨.polynomial 52,[194, 15, 167],⟨areaIndex (0,4,5),true,(299201/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 186, 41],⟨areaIndex (1,2,4),false,(130883/200000)⟩⟩, .regular ⟨.polynomial 53,[8, 37, 175],⟨areaIndex (1,3,5),true,(535781/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[188, 5, 6],⟨areaIndex (1,4,8),true,(44339/125000)⟩⟩, .regular ⟨.polynomial 65,[64, 158, 29],⟨areaIndex (2,5,9),false,(134539/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 177, 172],⟨areaIndex (3,4,5),true,(1393/4000)⟩⟩, .regular ⟨.polynomial 27,[179, 57, 13],⟨areaIndex (3,5,9),true,(438743/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(438743/1000000)⟩, ⟨areaIndex (3,4,5),true,(1393/4000)⟩, ⟨areaIndex (2,5,9),false,(134539/250000)⟩,
   ⟨areaIndex (1,4,8),true,(44339/125000)⟩, ⟨areaIndex (1,3,5),true,(535781/1000000)⟩, ⟨areaIndex (1,2,4),false,(130883/200000)⟩,
   ⟨areaIndex (0,4,5),true,(299201/1000000)⟩, ⟨areaIndex (0,3,8),true,(162719/500000)⟩, ⟨areaIndex (2,7,8),true,(110959/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(18023/125000)⟩, ⟨areaIndex (4,7,8),true,(14691/125000)⟩, ⟨areaIndex (0,7,8),true,(69719/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[174, 10, 170],⟨areaIndex (4,5,7),true,(37941/125000)⟩⟩, .regular ⟨.polynomial 30,[11, 62, 169],⟨areaIndex (4,8,9),true,(181621/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (0,2,5),true,(299201/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,5),false,(2607/4000)⟩⟩,
   .regular ⟨.polynomial 32,[39],⟨areaIndex (3,4,5),false,(522687/1000000)⟩⟩, .regular ⟨.polynomial 33,[44],⟨areaIndex (2,3,4),false,(58873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[168, 5, 48, 198, 168],⟨areaIndex (1,5,7),false,(58251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[169, 6, 49, 199, 33, 196, 42],⟨areaIndex (2,3,7),true,(75443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[170, 7, 50, 200, 36, 47],⟨areaIndex (2,4,7),true,(128973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[171, 8, 51, 201, 205, 34, 26],⟨areaIndex (2,7,9),true,(10619/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[172, 9, 52, 202, 22, 183],⟨areaIndex (4,7,9),true,(81147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[173, 185, 32, 14, 206, 12],⟨areaIndex (3,4,8),true,(41349/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(41349/250000)⟩, ⟨areaIndex (4,7,9),true,(81147/500000)⟩, ⟨areaIndex (2,7,9),true,(10619/100000)⟩,
   ⟨areaIndex (2,4,7),true,(128973/1000000)⟩, ⟨areaIndex (2,3,7),true,(75443/500000)⟩, ⟨areaIndex (1,5,7),false,(58251/125000)⟩,
   ⟨areaIndex (2,3,4),false,(58873/200000)⟩, ⟨areaIndex (3,4,5),false,(522687/1000000)⟩, ⟨areaIndex (2,3,5),false,(2607/4000)⟩,
   ⟨areaIndex (0,2,5),true,(299201/1000000)⟩, ⟨areaIndex (4,8,9),true,(181621/500000)⟩, ⟨areaIndex (4,5,7),true,(37941/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[65, 189, 20, 4, 9, 50, 34],⟨areaIndex (0,5,7),true,(206521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[65, 23, 21, 4, 200, 194, 44],⟨areaIndex (3,7,9),true,(18611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[9, 188, 193, 2, 52, 20],⟨areaIndex (0,5,8),true,(29787/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[10, 189, 194, 3, 210, 177],⟨areaIndex (1,4,8),false,(129749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[11, 190, 195, 4, 20, 56],⟨areaIndex (1,5,8),true,(226171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[12, 191, 196, 5, 11, 13],⟨areaIndex (2,3,8),false,(236099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[13, 192, 197, 6, 207, 178],⟨areaIndex (2,4,8),false,(265571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 193, 198, 7, 54, 58],⟨areaIndex (2,5,8),true,(105239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[15, 194, 199, 8, 201, 176],⟨areaIndex (4,8,9),false,(51367/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[16, 195, 200, 9, 21, 194],⟨areaIndex (5,8,9),true,(40309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[178, 36, 11, 21, 50, 51, 218],⟨areaIndex (1,2,7),true,(113427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[179, 1, 21, 197, 179],⟨areaIndex (5,8,9),false,(366889/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(366889/1000000)⟩, ⟨areaIndex (1,2,7),true,(113427/1000000)⟩, ⟨areaIndex (5,8,9),true,(40309/200000)⟩,
   ⟨areaIndex (4,8,9),false,(51367/100000)⟩, ⟨areaIndex (2,5,8),true,(105239/500000)⟩, ⟨areaIndex (2,4,8),false,(265571/500000)⟩,
   ⟨areaIndex (2,3,8),false,(236099/500000)⟩, ⟨areaIndex (1,5,8),true,(226171/1000000)⟩, ⟨areaIndex (1,4,8),false,(129749/250000)⟩,
   ⟨areaIndex (0,5,8),true,(29787/250000)⟩, ⟨areaIndex (3,7,9),true,(18611/125000)⟩, ⟨areaIndex (0,5,7),true,(206521/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[3, 192, 13, 34, 64, 7, 40],⟨areaIndex (1,5,7),true,(319521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,4, true⟩,[4, 193, 14, 35, 6, 50],⟨areaIndex (2,4,7),false,(285587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 194, 15, 36, 65, 6, 43],⟨areaIndex (2,5,7),true,(51163/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[6, 195, 16, 37, 6],⟨areaIndex (4,7,9),false,(151571/500000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 198],⟨areaIndex (1,4,5),true,(372017/500000)⟩⟩, .regular ⟨.polynomial 35,[37, 199],⟨areaIndex (2,4,5),true,(710809/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[234, 17, 210],⟨areaIndex (0,3,5),true,(392521/1000000)⟩⟩, .regular ⟨.polynomial 55,[232, 16, 205],⟨areaIndex (0,4,5),true,(76287/250000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 7, 212],⟨areaIndex (1,3,5),true,(138771/250000)⟩⟩, .regular ⟨.polynomial 38,[25, 6, 213],⟨areaIndex (2,3,5),true,(499701/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 42, 44],⟨areaIndex (2,4,8),true,(17873/50000)⟩⟩, .regular ⟨.polynomial 39,[23, 214, 209],⟨areaIndex (3,4,5),true,(87849/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(87849/250000)⟩, ⟨areaIndex (2,4,8),true,(17873/50000)⟩, ⟨areaIndex (2,3,5),true,(499701/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(138771/250000)⟩, ⟨areaIndex (0,4,5),true,(76287/250000)⟩, ⟨areaIndex (0,3,5),true,(392521/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(710809/1000000)⟩, ⟨areaIndex (1,4,5),true,(372017/500000)⟩, ⟨areaIndex (4,7,9),false,(151571/500000)⟩,
   ⟨areaIndex (2,5,7),true,(51163/200000)⟩, ⟨areaIndex (2,4,7),false,(285587/1000000)⟩, ⟨areaIndex (1,5,7),true,(319521/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[216, 22, 50],⟨areaIndex (3,5,9),true,(44433/100000)⟩⟩, .regular ⟨.polynomial 41,[214, 23, 205],⟨areaIndex (3,8,9),true,(41861/125000)⟩⟩,
   .regular ⟨.polynomial 57,[48, 27, 206],⟨areaIndex (4,8,9),true,(186411/500000)⟩⟩, .regular ⟨.polynomial 42,[248, 9, 36, 67, 205],⟨areaIndex (1,2,5),true,(128777/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[249, 65, 246, 236, 45],⟨areaIndex (0,2,9),true,(48609/500000)⟩⟩, .regular ⟨.polynomial 58,[1, 228, 237, 7, 43],⟨areaIndex (1,2,3),true,(1697/15625)⟩⟩,
   .regular ⟨.polynomial 4,[2, 67, 238, 12, 44],⟨areaIndex (1,2,4),true,(7599/50000)⟩⟩, .regular ⟨.polynomial 4,[3, 68, 239, 13, 48],⟨areaIndex (2,5,9),true,(6249/50000)⟩⟩,
   .regular ⟨.polynomial 44,[233, 0, 231, 14, 40],⟨areaIndex (2,4,9),true,(127787/1000000)⟩⟩, .regular ⟨.polynomial 66,[3, 8, 12, 232, 41],⟨areaIndex (1,3,9),true,(153249/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 45, 238, 16, 208],⟨areaIndex (2,4,7),true,(65061/500000)⟩⟩, .regular ⟨.polynomial 7,[209, 19, 239, 220, 46],⟨areaIndex (1,4,9),false,(811/1250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(811/1250)⟩, ⟨areaIndex (2,4,7),true,(65061/500000)⟩, ⟨areaIndex (1,3,9),true,(153249/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(127787/1000000)⟩, ⟨areaIndex (2,5,9),true,(6249/50000)⟩, ⟨areaIndex (1,2,4),true,(7599/50000)⟩,
   ⟨areaIndex (1,2,3),true,(1697/15625)⟩, ⟨areaIndex (0,2,9),true,(48609/500000)⟩, ⟨areaIndex (1,2,5),true,(128777/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(186411/500000)⟩, ⟨areaIndex (3,8,9),true,(41861/125000)⟩, ⟨areaIndex (3,5,9),true,(44433/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[17, 222, 16, 227, 43],⟨areaIndex (0,5,8),true,(124133/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 223, 20, 228, 44],⟨areaIndex (1,5,8),true,(231147/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[229, 223, 13, 224, 45],⟨areaIndex (5,8,9),true,(202539/1000000)⟩⟩, .regular ⟨.polynomial 59,[44, 25, 243, 24, 50],⟨areaIndex (1,2,7),false,(360083/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[45, 24, 244, 66, 51],⟨areaIndex (1,7,9),false,(100847/250000)⟩⟩, .regular ⟨.polynomial 12,[232, 14, 15, 227, 29],⟨areaIndex (3,4,8),true,(2803/15625)⟩⟩,
   .regular ⟨.polynomial 60,[250, 227, 70, 9, 6],⟨areaIndex (2,5,9),true,(2266/15625)⟩⟩, .regular ⟨.polynomial 48,[26, 14, 228, 264, 67, 52, 221],⟨areaIndex (1,5,9),true,(61227/250000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 13, 1, 251, 243, 27, 52],⟨areaIndex (1,4,9),true,(255557/1000000)⟩⟩, .regular ⟨.polynomial 15,[227, 0, 225, 28, 6, 249, 41],⟨areaIndex (5,7,9),true,(53853/250000)⟩⟩,
   .regular ⟨.polynomial 17,[247, 33, 22, 35, 24, 250, 218],⟨areaIndex (1,3,7),true,(151011/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 36, 4, 0, 246, 34, 55],⟨areaIndex (1,7,9),true,(39131/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(39131/250000)⟩, ⟨areaIndex (1,3,7),true,(151011/1000000)⟩, ⟨areaIndex (5,7,9),true,(53853/250000)⟩,
   ⟨areaIndex (1,4,9),true,(255557/1000000)⟩, ⟨areaIndex (1,5,9),true,(61227/250000)⟩, ⟨areaIndex (2,5,9),true,(2266/15625)⟩,
   ⟨areaIndex (3,4,8),true,(2803/15625)⟩, ⟨areaIndex (1,7,9),false,(100847/250000)⟩, ⟨areaIndex (1,2,7),false,(360083/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(202539/1000000)⟩, ⟨areaIndex (1,5,8),true,(231147/1000000)⟩, ⟨areaIndex (0,5,8),true,(124133/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 69,[24, 0, 23, 252, 241, 35, 216],⟨areaIndex (1,3,7),true,(76561/500000)⟩⟩, .regular ⟨.polynomial 49,[32, 248, 234, 19, 5, 250, 57],⟨areaIndex (1,4,9),true,(273471/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 241, 70, 26, 27, 242, 58],⟨areaIndex (4,7,8),true,(64699/500000)⟩⟩, .regular ⟨.polynomial 70,[16, 26, 53, 27, 18, 243, 59],⟨areaIndex (4,7,9),true,(164197/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[270, 26, 19, 71, 23, 10, 46],⟨areaIndex (0,4,9),true,(261899/500000)⟩⟩, .regular ⟨.polynomial 72,[274, 1, 261, 267, 24, 257, 39],⟨areaIndex (0,1,9),true,(115413/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 234, 10, 3, 4, 236, 222],⟨areaIndex (1,7,8),true,(153461/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 235, 12, 4, 22, 237, 223],⟨areaIndex (2,7,8),true,(23509/200000)⟩⟩,
   .regular ⟨.polynomial 52,[269, 19, 242],⟨areaIndex (0,4,5),true,(310133/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 44, 249],⟨areaIndex (1,3,5),true,(565643/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[9, 3, 247],⟨areaIndex (1,3,8),true,(399583/1000000)⟩⟩, .regular ⟨.polynomial 23,[263, 4, 8],⟨areaIndex (1,4,8),true,(375859/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(375859/1000000)⟩, ⟨areaIndex (1,3,8),true,(399583/1000000)⟩, ⟨areaIndex (1,3,5),true,(565643/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(310133/1000000)⟩, ⟨areaIndex (2,7,8),true,(23509/200000)⟩, ⟨areaIndex (1,7,8),true,(153461/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(115413/1000000)⟩, ⟨areaIndex (0,4,9),true,(261899/500000)⟩, ⟨areaIndex (4,7,9),true,(164197/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(64699/500000)⟩, ⟨areaIndex (1,4,9),true,(273471/1000000)⟩, ⟨areaIndex (1,3,7),true,(76561/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 74,[65, 19, 14],⟨areaIndex (1,5,9),false,(20437/31250)⟩⟩, .regular ⟨.polynomial 65,[69, 234, 36],⟨areaIndex (2,5,9),false,(20111/40000)⟩⟩,
   .regular ⟨.polynomial 75,[56, 6, 251],⟨areaIndex (2,3,7),false,(261653/1000000)⟩⟩, .regular ⟨.polynomial 75,[67, 7, 252],⟨areaIndex (2,3,8),true,(361431/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 255, 250],⟨areaIndex (3,4,5),true,(22837/62500)⟩⟩, .regular ⟨.polynomial 27,[257, 63, 19],⟨areaIndex (3,5,9),true,(4573/10000)⟩⟩,
   .regular ⟨.polynomial 54,[252, 15, 248],⟨areaIndex (4,5,7),true,(157699/500000)⟩⟩, .regular ⟨.polynomial 29,[0, 15, 21],⟨areaIndex (4,5,9),true,(695007/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 16, 248],⟨areaIndex (4,8,9),true,(77319/200000)⟩⟩, .support 76 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1023/1000)⟩ [6, 29] ⟨areaIndex (1,2,3),false,(201889/500000)⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (0,2,5),true,(310133/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,5),false,(39663/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(39663/62500)⟩, ⟨areaIndex (0,2,5),true,(310133/1000000)⟩, ⟨areaIndex (1,2,3),false,(201889/500000)⟩,
   ⟨areaIndex (4,8,9),true,(77319/200000)⟩, ⟨areaIndex (4,5,9),true,(695007/1000000)⟩, ⟨areaIndex (4,5,7),true,(157699/500000)⟩,
   ⟨areaIndex (3,5,9),true,(4573/10000)⟩, ⟨areaIndex (3,4,5),true,(22837/62500)⟩, ⟨areaIndex (2,3,8),true,(361431/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(261653/1000000)⟩, ⟨areaIndex (2,5,9),false,(20111/40000)⟩, ⟨areaIndex (1,5,9),false,(20437/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[50],⟨areaIndex (3,4,5),false,(500299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[247, 6, 60, 277, 247],⟨areaIndex (1,5,7),false,(227069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[248, 7, 61, 278, 43, 56],⟨areaIndex (2,4,7),true,(66107/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[249, 8, 62, 279, 283, 42, 32],⟨areaIndex (2,7,9),true,(22299/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[250, 9, 63, 280, 42, 269, 10],⟨areaIndex (3,7,9),true,(15431/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[251, 10, 64, 281, 27, 9],⟨areaIndex (4,7,9),true,(34987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[252, 264, 40, 18, 285, 13],⟨areaIndex (3,4,8),true,(45351/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,3, false⟩,[75, 28, 24, 283, 49, 280, 15],⟨areaIndex (2,3,7),true,(40611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[8, 272, 65, 0, 8],⟨areaIndex (2,5,7),false,(94791/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[75, 270, 25, 1, 10, 62, 44],⟨areaIndex (0,5,7),true,(28447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[9, 268, 273, 3, 63, 25],⟨areaIndex (0,5,8),true,(26123/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[10, 269, 274, 4, 290, 257],⟨areaIndex (1,4,8),false,(503623/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(503623/1000000)⟩, ⟨areaIndex (0,5,8),true,(26123/200000)⟩, ⟨areaIndex (0,5,7),true,(28447/125000)⟩,
   ⟨areaIndex (2,5,7),false,(94791/250000)⟩, ⟨areaIndex (2,3,7),true,(40611/250000)⟩, ⟨areaIndex (3,4,8),true,(45351/250000)⟩,
   ⟨areaIndex (4,7,9),true,(34987/200000)⟩, ⟨areaIndex (3,7,9),true,(15431/100000)⟩, ⟨areaIndex (2,7,9),true,(22299/200000)⟩,
   ⟨areaIndex (2,4,7),true,(66107/500000)⟩, ⟨areaIndex (1,5,7),false,(227069/500000)⟩, ⟨areaIndex (3,4,5),false,(500299/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[11, 270, 275, 5, 26, 67],⟨areaIndex (1,5,8),true,(121727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[12, 271, 276, 6, 286, 257],⟨areaIndex (2,4,8),false,(64539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[13, 272, 277, 7, 64, 68],⟨areaIndex (2,5,8),true,(11251/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,7, true⟩,[14, 273, 278, 8, 7, 12, 6],⟨areaIndex (2,7,8),false,(91713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[15, 274, 279, 9, 15],⟨areaIndex (3,4,8),false,(314299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[16, 275, 280, 10, 282, 257],⟨areaIndex (4,8,9),false,(249911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[17, 276, 281, 11, 24, 22],⟨areaIndex (5,8,9),true,(214201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[259, 45, 13, 24, 60, 63, 299],⟨areaIndex (1,2,7),true,(58019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[260, 1, 23, 278, 27, 285],⟨areaIndex (3,4,8),true,(182119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[261, 2, 24, 279, 261],⟨areaIndex (5,8,9),false,(21471/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[4, 274, 16, 43, 77, 9, 50],⟨areaIndex (1,5,7),true,(336971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,4, true⟩,[5, 275, 17, 44, 9, 62],⟨areaIndex (2,4,7),false,(50699/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(50699/200000)⟩, ⟨areaIndex (1,5,7),true,(336971/1000000)⟩, ⟨areaIndex (5,8,9),false,(21471/62500)⟩,
   ⟨areaIndex (3,4,8),true,(182119/1000000)⟩, ⟨areaIndex (1,2,7),true,(58019/500000)⟩, ⟨areaIndex (5,8,9),true,(214201/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(249911/500000)⟩, ⟨areaIndex (3,4,8),false,(314299/1000000)⟩, ⟨areaIndex (2,7,8),false,(91713/500000)⟩,
   ⟨areaIndex (2,5,8),true,(11251/50000)⟩, ⟨areaIndex (2,4,8),false,(64539/125000)⟩, ⟨areaIndex (1,5,8),true,(121727/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[6, 276, 18, 45, 78, 9, 53],⟨areaIndex (2,5,7),true,(55659/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[7, 277, 19, 46, 7],⟨areaIndex (4,7,9),false,(17339/62500)⟩⟩,
   .regular ⟨.polynomial 34,[43, 280],⟨areaIndex (1,4,5),true,(753311/1000000)⟩⟩, .regular ⟨.polynomial 36,[315, 17, 291],⟨areaIndex (0,3,5),true,(51697/125000)⟩⟩,
   .regular ⟨.polynomial 55,[313, 17, 286],⟨areaIndex (0,4,5),true,(63323/200000)⟩⟩, .regular ⟨.polynomial 37,[52, 6, 293],⟨areaIndex (1,3,5),true,(583093/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 5, 294],⟨areaIndex (2,3,5),true,(533739/1000000)⟩⟩, .regular ⟨.polynomial 77,[28, 6, 36],⟨areaIndex (2,4,5),true,(725907/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 48, 53],⟨areaIndex (2,4,8),true,(379157/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 296, 291],⟨areaIndex (3,4,5),true,(368119/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[298, 29, 60],⟨areaIndex (3,5,9),true,(231361/500000)⟩⟩, .regular ⟨.polynomial 41,[296, 30, 287],⟨areaIndex (3,8,9),true,(34031/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(34031/100000)⟩, ⟨areaIndex (3,5,9),true,(231361/500000)⟩, ⟨areaIndex (3,4,5),true,(368119/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(379157/1000000)⟩, ⟨areaIndex (2,4,5),true,(725907/1000000)⟩, ⟨areaIndex (2,3,5),true,(533739/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(583093/1000000)⟩, ⟨areaIndex (0,4,5),true,(63323/200000)⟩, ⟨areaIndex (0,3,5),true,(51697/125000)⟩,
   ⟨areaIndex (1,4,5),true,(753311/1000000)⟩, ⟨areaIndex (4,7,9),false,(17339/62500)⟩, ⟨areaIndex (2,5,7),true,(55659/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 78,[41, 30, 62],⟨areaIndex (4,5,9),true,(141149/200000)⟩⟩, .regular ⟨.polynomial 57,[58, 31, 289],⟨areaIndex (4,8,9),true,(397333/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[82, 60, 318, 11, 49],⟨areaIndex (1,2,4),true,(80487/500000)⟩⟩, .regular ⟨.polynomial 42,[332, 7, 40, 0, 289],⟨areaIndex (1,2,5),true,(34037/250000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 311, 320, 9, 50],⟨areaIndex (1,2,3),true,(123911/1000000)⟩⟩, .regular ⟨.polynomial 58,[1, 312, 321, 10, 43],⟨areaIndex (2,5,9),true,(154291/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 81, 322, 10, 52],⟨areaIndex (1,2,4),true,(168877/1000000)⟩⟩, .regular ⟨.polynomial 44,[316, 1, 314, 11, 43],⟨areaIndex (2,4,9),true,(699/5000)⟩⟩,
   .regular ⟨.polynomial 66,[3, 9, 14, 315, 44],⟨areaIndex (1,3,9),true,(175799/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 50, 321, 13, 291],⟨areaIndex (2,4,7),true,(7001/50000)⟩⟩,
   .regular ⟨.polynomial 80,[19, 311, 68, 12, 286],⟨areaIndex (1,3,4),true,(51853/250000)⟩⟩, .regular ⟨.polynomial 7,[293, 21, 323, 10, 52],⟨areaIndex (1,4,9),false,(550587/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(550587/1000000)⟩, ⟨areaIndex (1,3,4),true,(51853/250000)⟩, ⟨areaIndex (2,4,7),true,(7001/50000)⟩,
   ⟨areaIndex (1,3,9),true,(175799/1000000)⟩, ⟨areaIndex (2,4,9),true,(699/5000)⟩, ⟨areaIndex (1,2,4),true,(168877/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(154291/1000000)⟩, ⟨areaIndex (1,2,3),true,(123911/1000000)⟩, ⟨areaIndex (1,2,5),true,(34037/250000)⟩,
   ⟨areaIndex (1,2,4),true,(80487/500000)⟩, ⟨areaIndex (4,8,9),true,(397333/1000000)⟩, ⟨areaIndex (4,5,9),true,(141149/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[16, 313, 4, 14, 288],⟨areaIndex (2,3,4),true,(18067/125000)⟩⟩, .regular ⟨.polynomial 47,[21, 307, 20, 312, 48],⟨areaIndex (0,5,8),true,(67867/500000)⟩⟩,
   .regular ⟨.polynomial 81,[10, 13, 23, 8, 294],⟨areaIndex (1,5,9),true,(246151/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 309, 24, 314, 50],⟨areaIndex (1,5,8),true,(124211/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 310, 20, 315, 51],⟨areaIndex (2,5,8),true,(117077/500000)⟩⟩, .regular ⟨.polynomial 59,[51, 29, 329, 28, 58],⟨areaIndex (1,2,7),false,(56589/200000)⟩⟩,
   .regular ⟨.polynomial 67,[52, 28, 330, 80, 59],⟨areaIndex (1,7,9),false,(335943/1000000)⟩⟩, .regular ⟨.polynomial 82,[46, 29, 9, 81, 60],⟨areaIndex (2,7,9),false,(118941/500000)⟩⟩,
   .regular ⟨.polynomial 12,[319, 18, 20, 314, 34],⟨areaIndex (3,4,8),true,(19969/100000)⟩⟩, .regular ⟨.polynomial 12,[320, 19, 21, 315, 40],⟨areaIndex (5,8,9),true,(109133/500000)⟩⟩,
   .regular ⟨.polynomial 83,[76, 14, 77, 338, 10],⟨areaIndex (0,2,9),true,(117779/1000000)⟩⟩, .regular ⟨.polynomial 60,[339, 22, 8, 15, 11],⟨areaIndex (2,5,9),true,(45427/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(45427/250000)⟩, ⟨areaIndex (0,2,9),true,(117779/1000000)⟩, ⟨areaIndex (5,8,9),true,(109133/500000)⟩,
   ⟨areaIndex (3,4,8),true,(19969/100000)⟩, ⟨areaIndex (2,7,9),false,(118941/500000)⟩, ⟨areaIndex (1,7,9),false,(335943/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(56589/200000)⟩, ⟨areaIndex (2,5,8),true,(117077/500000)⟩, ⟨areaIndex (1,5,8),true,(124211/500000)⟩,
   ⟨areaIndex (1,5,9),true,(246151/1000000)⟩, ⟨areaIndex (0,5,8),true,(67867/500000)⟩, ⟨areaIndex (2,3,4),true,(18067/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 48,[33, 1, 23, 353, 82, 61, 310],⟨areaIndex (1,5,9),true,(34661/125000)⟩⟩, .regular ⟨.polynomial 61,[26, 18, 1, 14, 332, 34, 61],⟨areaIndex (1,4,9),true,(7323/25000)⟩⟩,
   .regular ⟨.polynomial 14,[323, 0, 314, 15, 26, 338, 50],⟨areaIndex (3,7,9),true,(77617/500000)⟩⟩, .regular ⟨.polynomial 15,[317, 1, 315, 36, 5, 339, 51],⟨areaIndex (5,7,9),true,(7297/31250)⟩⟩,
   .regular ⟨.polynomial 17,[15, 41, 30, 44, 33, 340, 308],⟨areaIndex (1,3,7),true,(81769/500000)⟩⟩, .regular ⟨.polynomial 68,[30, 45, 5, 0, 336, 42, 65],⟨areaIndex (1,7,9),true,(11301/62500)⟩⟩,
   .regular ⟨.polynomial 69,[32, 0, 31, 342, 331, 43, 306],⟨areaIndex (1,3,7),true,(10701/62500)⟩⟩, .regular ⟨.polynomial 84,[18, 6, 33, 347, 35, 22, 67],⟨areaIndex (1,4,9),true,(318191/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[81, 8, 32, 28, 23, 15, 68],⟨areaIndex (1,8,9),true,(3942/15625)⟩⟩, .regular ⟨.polynomial 50,[23, 332, 85, 35, 36, 333, 69],⟨areaIndex (4,7,8),true,(36067/250000)⟩⟩,
   .regular ⟨.polynomial 70,[24, 35, 66, 36, 26, 334, 70],⟨areaIndex (4,7,9),true,(187257/1000000)⟩⟩, .regular ⟨.polynomial 86,[31, 0, 11, 347, 351, 76, 47],⟨areaIndex (1,5,9),true,(141473/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(141473/500000)⟩, ⟨areaIndex (4,7,9),true,(187257/1000000)⟩, ⟨areaIndex (4,7,8),true,(36067/250000)⟩,
   ⟨areaIndex (1,8,9),true,(3942/15625)⟩, ⟨areaIndex (1,4,9),true,(318191/1000000)⟩, ⟨areaIndex (1,3,7),true,(10701/62500)⟩,
   ⟨areaIndex (1,7,9),true,(11301/62500)⟩, ⟨areaIndex (1,3,7),true,(81769/500000)⟩, ⟨areaIndex (5,7,9),true,(7297/31250)⟩,
   ⟨areaIndex (3,7,9),true,(77617/500000)⟩, ⟨areaIndex (1,4,9),true,(7323/25000)⟩, ⟨areaIndex (1,5,9),true,(34661/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 87,[31, 324, 343, 89, 352, 333, 56],⟨areaIndex (1,3,9),true,(23473/125000)⟩⟩, .regular ⟨.polynomial 18,[46, 325, 1, 3, 5, 327, 313],⟨areaIndex (1,7,8),true,(170653/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[42, 326, 14, 4, 30, 328, 314],⟨areaIndex (2,7,8),true,(64829/500000)⟩⟩, .regular ⟨.polynomial 22,[48, 327, 80, 6, 351, 17, 57],⟨areaIndex (1,5,7),true,(42497/125000)⟩⟩,
   .regular ⟨.polynomial 52,[361, 26, 334],⟨areaIndex (0,4,5),true,(160867/500000)⟩⟩, .regular ⟨.polynomial 64,[23, 353, 53],⟨areaIndex (1,2,4),false,(5543/12500)⟩⟩,
   .regular ⟨.polynomial 53,[11, 2, 342],⟨areaIndex (1,3,5),true,(18881/31250)⟩⟩, .regular ⟨.polynomial 23,[355, 5, 9],⟨areaIndex (1,4,8),true,(407921/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[78, 25, 16],⟨areaIndex (1,5,9),false,(556577/1000000)⟩⟩, .regular ⟨.polynomial 75,[73, 6, 342],⟨areaIndex (2,3,8),true,(192551/500000)⟩⟩,
   .regular ⟨.polynomial 88,[36, 57, 87],⟨areaIndex (2,4,5),true,(733713/1000000)⟩⟩, .regular ⟨.polynomial 89,[74, 27, 19],⟨areaIndex (2,5,9),false,(191771/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(191771/500000)⟩, ⟨areaIndex (2,4,5),true,(733713/1000000)⟩, ⟨areaIndex (2,3,8),true,(192551/500000)⟩,
   ⟨areaIndex (1,5,9),false,(556577/1000000)⟩, ⟨areaIndex (1,4,8),true,(407921/1000000)⟩, ⟨areaIndex (1,3,5),true,(18881/31250)⟩,
   ⟨areaIndex (1,2,4),false,(5543/12500)⟩, ⟨areaIndex (0,4,5),true,(160867/500000)⟩, ⟨areaIndex (1,5,7),true,(42497/125000)⟩,
   ⟨areaIndex (2,7,8),true,(64829/500000)⟩, ⟨areaIndex (1,7,8),true,(170653/1000000)⟩, ⟨areaIndex (1,3,9),true,(23473/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[27, 347, 342],⟨areaIndex (3,4,5),true,(38569/100000)⟩⟩, .regular ⟨.polynomial 27,[349, 22, 21],⟨areaIndex (3,5,9),true,(240869/500000)⟩⟩,
   .regular ⟨.polynomial 54,[344, 16, 340],⟨areaIndex (4,5,7),true,(82567/250000)⟩⟩, .regular ⟨.polynomial 29,[0, 16, 23],⟨areaIndex (4,5,9),true,(751029/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 17, 340],⟨areaIndex (4,8,9),true,(16981/40000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(160867/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,5),false,(61431/100000)⟩⟩, .regular ⟨.polynomial 32,[60],⟨areaIndex (3,4,5),false,(466261/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[43],⟨areaIndex (2,4,5),false,(106933/125000)⟩⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(266287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[340, 7, 18, 370, 51, 11],⟨areaIndex (2,4,7),true,(143773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[341, 8, 19, 371, 22, 360, 9],⟨areaIndex (3,7,9),true,(171207/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(171207/1000000)⟩, ⟨areaIndex (2,4,7),true,(143773/1000000)⟩, ⟨areaIndex (2,3,4),false,(266287/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(106933/125000)⟩, ⟨areaIndex (3,4,5),false,(466261/1000000)⟩, ⟨areaIndex (2,3,5),false,(61431/100000)⟩,
   ⟨areaIndex (0,2,5),true,(160867/500000)⟩, ⟨areaIndex (4,8,9),true,(16981/40000)⟩, ⟨areaIndex (4,5,9),true,(751029/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(82567/250000)⟩, ⟨areaIndex (3,5,9),true,(240869/500000)⟩, ⟨areaIndex (3,4,5),true,(38569/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[342, 9, 20, 372, 28, 8],⟨areaIndex (4,7,9),true,(202813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[343, 355, 45, 17, 50, 12],⟨areaIndex (3,4,8),true,(6399/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,3, false⟩,[86, 28, 24, 374, 57, 49, 16],⟨areaIndex (2,3,7),true,(179131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[7, 357, 362, 1, 20, 72],⟨areaIndex (1,5,8),true,(135383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[8, 358, 363, 2, 6, 9],⟨areaIndex (2,3,8),false,(105591/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[9, 359, 364, 3, 70, 18],⟨areaIndex (2,5,8),true,(63201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[10, 360, 365, 4, 367, 342],⟨areaIndex (4,8,9),false,(476219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[11, 361, 366, 5, 17, 15],⟨areaIndex (5,8,9),true,(122943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[344, 0, 15, 362, 19, 369],⟨areaIndex (3,4,8),true,(8377/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[2, 357, 8, 35, 78, 5, 33],⟨areaIndex (1,5,7),true,(368691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[3, 358, 9, 36, 23, 4, 46],⟨areaIndex (2,5,7),true,(159893/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[4, 359, 10, 37, 4],⟨areaIndex (4,7,9),false,(238951/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(238951/1000000)⟩, ⟨areaIndex (2,5,7),true,(159893/500000)⟩, ⟨areaIndex (1,5,7),true,(368691/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(8377/40000)⟩, ⟨areaIndex (5,8,9),true,(122943/500000)⟩, ⟨areaIndex (4,8,9),false,(476219/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63201/250000)⟩, ⟨areaIndex (2,3,8),false,(105591/250000)⟩, ⟨areaIndex (1,5,8),true,(135383/500000)⟩,
   ⟨areaIndex (2,3,7),true,(179131/1000000)⟩, ⟨areaIndex (3,4,8),true,(6399/31250)⟩, ⟨areaIndex (4,7,9),true,(202813/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[5, 360, 11, 38, 20, 4],⟨areaIndex (5,7,9),true,(50277/200000)⟩⟩, .regular ⟨.polynomial 90,[385, 3, 22],⟨areaIndex (1,4,5),true,(791959/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 3, 374],⟨areaIndex (2,3,5),true,(591917/1000000)⟩⟩, .regular ⟨.polynomial 77,[16, 4, 24],⟨areaIndex (2,4,5),true,(793827/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 375, 370],⟨areaIndex (3,4,5),true,(15817/40000)⟩⟩, .regular ⟨.polynomial 41,[374, 17, 365],⟨areaIndex (3,8,9),true,(357207/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[27, 17, 5],⟨areaIndex (4,5,9),true,(392233/500000)⟩⟩, .regular ⟨.polynomial 79,[75, 47, 395, 5, 34],⟨areaIndex (1,2,4),true,(42033/200000)⟩⟩,
   .regular ⟨.polynomial 42,[409, 4, 26, 0, 366],⟨areaIndex (1,2,5),true,(32797/200000)⟩⟩, .regular ⟨.polynomial 91,[39, 26, 0, 68, 5],⟨areaIndex (1,2,3),false,(313303/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 389, 398, 7, 0],⟨areaIndex (2,5,9),true,(224379/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 75, 399, 7, 35],⟨areaIndex (1,2,4),true,(7883/31250)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(7883/31250)⟩, ⟨areaIndex (2,5,9),true,(224379/1000000)⟩, ⟨areaIndex (1,2,3),false,(313303/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(32797/200000)⟩, ⟨areaIndex (1,2,4),true,(42033/200000)⟩, ⟨areaIndex (4,5,9),true,(392233/500000)⟩,
   ⟨areaIndex (3,8,9),true,(357207/1000000)⟩, ⟨areaIndex (3,4,5),true,(15817/40000)⟩, ⟨areaIndex (2,4,5),true,(793827/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(591917/1000000)⟩, ⟨areaIndex (1,4,5),true,(791959/1000000)⟩, ⟨areaIndex (5,7,9),true,(50277/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[71, 1, 391, 8, 29],⟨areaIndex (2,4,9),true,(172969/1000000)⟩⟩, .regular ⟨.polynomial 92,[10, 7, 392, 384, 20],⟨areaIndex (3,5,9),true,(521081/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 35, 398, 10, 368],⟨areaIndex (2,4,7),true,(182181/1000000)⟩⟩, .regular ⟨.polynomial 93,[0, 8, 2, 36, 15],⟨areaIndex (2,4,5),true,(418581/500000)⟩⟩,
   .regular ⟨.polynomial 93,[31, 16, 3, 37, 1],⟨areaIndex (4,5,9),false,(80847/100000)⟩⟩, .regular ⟨.polynomial 94,[1, 3, 6, 12, 0],⟨areaIndex (2,3,5),true,(324659/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(324659/500000)⟩, ⟨areaIndex (4,5,9),false,(80847/100000)⟩, ⟨areaIndex (2,4,5),true,(418581/500000)⟩,
   ⟨areaIndex (2,4,7),true,(182181/1000000)⟩, ⟨areaIndex (3,5,9),true,(521081/1000000)⟩, ⟨areaIndex (2,4,9),true,(172969/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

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
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  exact false_of_endpoints (l := 0) (u := 35)
    (index := areaIndex (2,3,5)) (low := (324659/500000))
    (high := (61431/100000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmpStage0
