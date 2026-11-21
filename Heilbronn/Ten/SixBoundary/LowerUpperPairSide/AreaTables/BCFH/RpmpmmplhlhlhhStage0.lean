module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmmpLHLHLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31657/250000),(140267/400000)), ((1331/12500),(568129/2000000)), ((130161/200000),(840919/1000000)), ((1127541/2000000),(711211/1000000)), ((130161/200000),(840919/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209053/500000),(640939/1000000)), ((401647/1000000),(30357/50000)), ((845329/2000000),(39247/62500)), ((734537/1000000),(889407/1000000)), ((42187/50000),(1)), ((218679/800000),(840139/2000000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2588795046253/4000000000000)⟩, ⟨areaIndex (3,5,9),false,(24149420957/50000000000)⟩, ⟨areaIndex (3,4,5),false,(16119103759/40000000000)⟩,
   ⟨areaIndex (2,5,8),false,(1166678611569/2000000000000)⟩, ⟨areaIndex (2,4,9),false,(69839/200000)⟩, ⟨areaIndex (2,3,4),false,(69839/200000)⟩,
   ⟨areaIndex (1,3,4),false,(46931649807/80000000000)⟩, ⟨areaIndex (1,2,4),false,(734439/1000000)⟩, ⟨areaIndex (0,5,9),false,(218343/250000)⟩,
   ⟨areaIndex (0,4,5),false,(183608777217/250000000000)⟩, ⟨areaIndex (0,3,9),false,(1751449/4000000)⟩, ⟨areaIndex (0,3,5),false,(218343/250000)⟩,
   ⟨areaIndex (0,3,4),false,(47110198023/80000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(23880896241/40000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(42170552843/80000000000)⟩,
   ⟨areaIndex (1,3,5),true,(57073513431/80000000000)⟩, ⟨areaIndex (1,2,9),true,(160396891599/1600000000000)⟩, ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩,
   ⟨areaIndex (0,4,9),true,(61188292889/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(26383/62500)⟩, ⟨areaIndex (0,3,4),true,(692289241047/2000000000000)⟩, ⟨areaIndex (0,2,9),true,(161862165139/800000000000)⟩,
   ⟨areaIndex (0,2,7),true,(71917559701/400000000000)⟩, ⟨areaIndex (0,2,4),true,(130161/200000)⟩, ⟨areaIndex (0,2,3),true,(32889801977/80000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1754067861/10000000000)⟩, ⟨areaIndex (0,1,3),true,(865874667/5000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (2588795046253/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (24149420957/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (16119103759/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (1166678611569/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (69839/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (69839/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (46931649807/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (734439/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218343/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (183608777217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1751449/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218343/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47110198023/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (23880896241/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (42170552843/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (57073513431/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (160396891599/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (61188292889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (26383/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (692289241047/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (161862165139/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (71917559701/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (130161/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (32889801977/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1754067861/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (865874667/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 7 2 3 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 7 2 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 3 1 4 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[34, 32, 15],⟨areaIndex (0,4,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 1,[25, 22, 24, 23, 4],⟨areaIndex (2,4,7),true,(125469/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 20, 27, 22, 3],⟨areaIndex (2,3,4),true,(168679/1000000)⟩⟩, .regular ⟨.polynomial 2,[29, 21, 28, 23, 8],⟨areaIndex (3,5,9),true,(58327/250000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 2, 44, 32, 11],⟨areaIndex (0,4,7),true,(899/8000)⟩⟩, .regular ⟨.polynomial 4,[41, 20, 4, 22, 7],⟨areaIndex (0,5,8),true,(2269/12500)⟩⟩,
   .regular ⟨.polynomial 5,[32, 21, 30, 23, 8],⟨areaIndex (2,5,8),true,(37243/125000)⟩⟩, .regular ⟨.polynomial 6,[27, 20, 3, 23, 7],⟨areaIndex (3,5,7),true,(140667/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[46, 26, 41, 33, 18],⟨areaIndex (2,4,9),true,(73471/500000)⟩⟩, .regular ⟨.polynomial 8,[27, 48, 0, 44, 34, 4, 14],⟨areaIndex (0,7,9),true,(116947/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 38, 2, 53, 45, 39, 16],⟨areaIndex (0,5,7),true,(6017/31250)⟩⟩, .regular ⟨.polynomial 10,[33, 38, 32, 40, 4, 39, 18],⟨areaIndex (5,7,8),true,(116253/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(116253/1000000)⟩, ⟨areaIndex (0,5,7),true,(6017/31250)⟩, ⟨areaIndex (0,7,9),true,(116947/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(73471/500000)⟩, ⟨areaIndex (3,5,7),true,(140667/1000000)⟩, ⟨areaIndex (2,5,8),true,(37243/125000)⟩,
   ⟨areaIndex (0,5,8),true,(2269/12500)⟩, ⟨areaIndex (0,4,7),true,(899/8000)⟩, ⟨areaIndex (3,5,9),true,(58327/250000)⟩,
   ⟨areaIndex (2,3,4),true,(168679/1000000)⟩, ⟨areaIndex (2,4,7),true,(125469/1000000)⟩, ⟨areaIndex (0,4,5),true,(182209/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[56, 27, 42, 46, 54, 31, 23],⟨areaIndex (1,4,8),true,(10431/100000)⟩⟩, .regular ⟨.polynomial 12,[10, 26, 31, 35, 38, 29, 17],⟨areaIndex (3,5,7),true,(143997/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 3, 0],⟨areaIndex (0,3,5),true,(429541/1000000)⟩⟩, .regular ⟨.polynomial 14,[49, 9, 30],⟨areaIndex (0,4,5),true,(2297/6250)⟩⟩,
   .regular ⟨.polynomial 15,[38, 37, 4],⟨areaIndex (2,5,8),true,(302253/1000000)⟩⟩, .regular ⟨.polynomial 16,[32, 31, 5],⟨areaIndex (4,5,7),true,(302253/1000000)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 20] ⟨areaIndex (3,5,7),true,(18319/100000)⟩, .regular ⟨.polynomial 18,[39],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[31, 1, 9, 55, 64, 50],⟨areaIndex (1,3,7),true,(112291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[32, 2, 10, 56, 62, 47],⟨areaIndex (2,3,7),true,(74903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[30, 35, 12, 11, 59, 42, 40],⟨areaIndex (3,4,7),true,(144861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[29, 0, 51, 2, 65, 8, 7],⟨areaIndex (0,5,7),true,(198897/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(198897/1000000)⟩, ⟨areaIndex (3,4,7),true,(144861/1000000)⟩, ⟨areaIndex (2,3,7),true,(74903/500000)⟩,
   ⟨areaIndex (1,3,7),true,(112291/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(18319/100000)⟩,
   ⟨areaIndex (4,5,7),true,(302253/1000000)⟩, ⟨areaIndex (2,5,8),true,(302253/1000000)⟩, ⟨areaIndex (0,4,5),true,(2297/6250)⟩,
   ⟨areaIndex (0,3,5),true,(429541/1000000)⟩, ⟨areaIndex (3,5,7),true,(143997/1000000)⟩, ⟨areaIndex (1,4,8),true,(10431/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[4, 5, 46, 2, 69, 68, 66],⟨areaIndex (0,1,7),true,(103341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[27, 40, 42, 44, 10, 9],⟨areaIndex (0,5,8),true,(183947/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 2, 7],⟨areaIndex (0,3,5),true,(475087/1000000)⟩⟩, .regular ⟨.polynomial 0,[61, 1, 42],⟨areaIndex (0,4,5),true,(369947/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 43, 0, 45, 30],⟨areaIndex (0,5,8),true,(97509/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 57, 10, 72, 64, 58, 35],⟨areaIndex (0,5,7),true,(213653/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 17, 51, 59, 13, 58, 37],⟨areaIndex (5,7,8),true,(118231/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 1, 12],⟨areaIndex (0,3,5),true,(489843/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 3, 47],⟨areaIndex (0,4,5),true,(190509/500000)⟩⟩, .regular ⟨.polynomial 15,[55, 54, 2],⟨areaIndex (2,5,8),true,(304231/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 48, 3],⟨areaIndex (4,5,7),true,(304231/1000000)⟩⟩, .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 37] ⟨areaIndex (3,5,7),true,(184389/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(184389/1000000)⟩, ⟨areaIndex (4,5,7),true,(304231/1000000)⟩, ⟨areaIndex (2,5,8),true,(304231/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(190509/500000)⟩, ⟨areaIndex (0,3,5),true,(489843/1000000)⟩, ⟨areaIndex (5,7,8),true,(118231/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(213653/1000000)⟩, ⟨areaIndex (0,5,8),true,(97509/500000)⟩, ⟨areaIndex (0,4,5),true,(369947/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(475087/1000000)⟩, ⟨areaIndex (0,5,8),true,(183947/1000000)⟩, ⟨areaIndex (0,1,7),true,(103341/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[38, 51, 53, 55, 4, 3],⟨areaIndex (0,5,8),true,(200979/1000000)⟩⟩, .regular ⟨.polynomial 19,[72, 7, 1],⟨areaIndex (0,3,5),true,(245521/500000)⟩⟩,
   .regular ⟨.polynomial 0,[72, 1, 53],⟨areaIndex (0,4,5),true,(386979/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 54, 0, 56, 41],⟨areaIndex (0,5,8),true,(202631/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 68, 4, 83, 75, 69, 46],⟨areaIndex (0,5,7),true,(216541/1000000)⟩⟩, .regular ⟨.polynomial 10,[63, 28, 62, 70, 7, 69, 48],⟨areaIndex (5,7,8),true,(118481/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[77, 1, 6],⟨areaIndex (0,3,5),true,(49393/100000)⟩⟩, .regular ⟨.polynomial 14,[77, 3, 58],⟨areaIndex (0,4,5),true,(388631/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[66, 65, 2],⟨areaIndex (2,5,8),true,(304481/1000000)⟩⟩, .regular ⟨.polynomial 16,[60, 59, 3],⟨areaIndex (4,5,7),true,(304481/1000000)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 48] ⟨areaIndex (3,5,7),true,(9227/50000)⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[49, 62, 64, 66, 4, 3],⟨areaIndex (0,5,8),true,(203679/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(203679/1000000)⟩, ⟨areaIndex (3,5,7),true,(9227/50000)⟩, ⟨areaIndex (4,5,7),true,(304481/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(304481/1000000)⟩, ⟨areaIndex (0,4,5),true,(388631/1000000)⟩, ⟨areaIndex (0,3,5),true,(49393/100000)⟩,
   ⟨areaIndex (5,7,8),true,(118481/1000000)⟩, ⟨areaIndex (0,5,7),true,(216541/1000000)⟩, ⟨areaIndex (0,5,8),true,(202631/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(386979/1000000)⟩, ⟨areaIndex (0,3,5),true,(245521/500000)⟩, ⟨areaIndex (0,5,8),true,(200979/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 19,[83, 7, 1],⟨areaIndex (0,3,5),true,(494081/1000000)⟩⟩, .regular ⟨.polynomial 0,[83, 1, 64],⟨areaIndex (0,4,5),true,(389679/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 65, 0, 67, 52],⟨areaIndex (0,5,8),true,(40791/200000)⟩⟩, .regular ⟨.polynomial 9,[2, 79, 4, 94, 86, 80, 57],⟨areaIndex (0,5,7),true,(54267/250000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 39, 73, 81, 7, 80, 59],⟨areaIndex (5,7,8),true,(118513/1000000)⟩⟩, .regular ⟨.polynomial 13,[88, 1, 6],⟨areaIndex (0,3,5),true,(30913/62500)⟩⟩,
   .regular ⟨.polynomial 14,[88, 3, 69],⟨areaIndex (0,4,5),true,(77991/200000)⟩⟩, .regular ⟨.polynomial 15,[77, 76, 2],⟨areaIndex (2,5,8),true,(304513/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 70, 3],⟨areaIndex (4,5,7),true,(304513/1000000)⟩⟩, .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 59] ⟨areaIndex (3,5,7),true,(2307/12500)⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[60, 73, 75, 77, 4, 3],⟨areaIndex (0,5,8),true,(204141/1000000)⟩⟩, .regular ⟨.polynomial 19,[94, 7, 1],⟨areaIndex (0,3,5),true,(123657/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(123657/250000)⟩, ⟨areaIndex (0,5,8),true,(204141/1000000)⟩, ⟨areaIndex (3,5,7),true,(2307/12500)⟩,
   ⟨areaIndex (4,5,7),true,(304513/1000000)⟩, ⟨areaIndex (2,5,8),true,(304513/1000000)⟩, ⟨areaIndex (0,4,5),true,(77991/200000)⟩,
   ⟨areaIndex (0,3,5),true,(30913/62500)⟩, ⟨areaIndex (5,7,8),true,(118513/1000000)⟩, ⟨areaIndex (0,5,7),true,(54267/250000)⟩,
   ⟨areaIndex (0,5,8),true,(40791/200000)⟩, ⟨areaIndex (0,4,5),true,(389679/1000000)⟩, ⟨areaIndex (0,3,5),true,(494081/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[94, 1, 75],⟨areaIndex (0,4,5),true,(390141/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 76, 0, 78, 63],⟨areaIndex (0,5,8),true,(51047/250000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 90, 4, 105, 97, 91, 68],⟨areaIndex (0,5,7),true,(217161/1000000)⟩⟩, .regular ⟨.polynomial 10,[85, 50, 84, 92, 7, 91, 70],⟨areaIndex (5,7,8),true,(118517/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[99, 1, 6],⟨areaIndex (0,3,5),true,(494721/1000000)⟩⟩, .regular ⟨.polynomial 14,[99, 3, 80],⟨areaIndex (0,4,5),true,(97547/250000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 80, 2],⟨areaIndex (4,5,7),true,(304517/1000000)⟩⟩, .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 69] ⟨areaIndex (3,5,7),true,(92281/500000)⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[70, 83, 85, 87, 3, 2],⟨areaIndex (0,5,8),true,(204221/1000000)⟩⟩, .regular ⟨.polynomial 19,[104, 6, 1],⟨areaIndex (0,3,5),true,(494723/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[104, 1, 85],⟨areaIndex (0,4,5),true,(390221/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 86, 0, 88, 73],⟨areaIndex (0,5,8),true,(204229/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(204229/1000000)⟩, ⟨areaIndex (0,4,5),true,(390221/1000000)⟩, ⟨areaIndex (0,3,5),true,(494723/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(204221/1000000)⟩, ⟨areaIndex (3,5,7),true,(92281/500000)⟩, ⟨areaIndex (4,5,7),true,(304517/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(97547/250000)⟩, ⟨areaIndex (0,3,5),true,(494721/1000000)⟩, ⟨areaIndex (5,7,8),true,(118517/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(217161/1000000)⟩, ⟨areaIndex (0,5,8),true,(51047/250000)⟩, ⟨areaIndex (0,4,5),true,(390141/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[2, 100, 4, 115, 107, 101, 78],⟨areaIndex (0,5,7),true,(27147/125000)⟩⟩, .regular ⟨.polynomial 13,[108, 0, 5],⟨areaIndex (0,3,5),true,(247369/500000)⟩⟩,
   .regular ⟨.polynomial 14,[108, 2, 89],⟨areaIndex (0,4,5),true,(390229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[77, 90, 92, 94, 1, 0],⟨areaIndex (0,5,8),true,(102117/500000)⟩⟩,
   .regular ⟨.polynomial 0,[110, 0, 91],⟨areaIndex (0,4,5),true,(195117/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 92, 0, 94, 79],⟨areaIndex (0,5,8),true,(40847/200000)⟩⟩,
   .regular ⟨.polynomial 20,[107, 113, 11, 122, 106, 4, 90],⟨areaIndex (1,5,7),true,(62733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[88, 94, 1, 113, 54, 107, 0],⟨areaIndex (1,7,8),true,(28577/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28577/250000)⟩, ⟨areaIndex (1,5,7),true,(62733/250000)⟩, ⟨areaIndex (0,5,8),true,(40847/200000)⟩,
   ⟨areaIndex (0,4,5),true,(195117/500000)⟩, ⟨areaIndex (0,5,8),true,(102117/500000)⟩, ⟨areaIndex (0,4,5),true,(390229/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(247369/500000)⟩, ⟨areaIndex (0,5,7),true,(27147/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(734439/1000000)⟩, ⟨areaIndex (1,2,9),true,(160396891599/1600000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(28577/250000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhhStage0
