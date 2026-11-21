module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,7,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(816977531893/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,9),false,(36311931987/62500000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,8),false,(820916155049/1000000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (816977531893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (36311931987/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (820916155049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 2 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 2 4 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 1 2 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 7 2 3 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 7 2 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 7 2 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 4 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 7 2 4 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 8 0 2 3 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 8 0 1 3 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 9 0 1 3 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 9 0 2 3 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 1 3 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,2,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,4,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (4,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (1,2,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 8 0 3 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 8 0 3 7 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 3 7 0 1 2 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 9 1 2 3 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 8 0 1 2 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,2,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,2,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,2,4,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,3,4,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,4,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (1,3,4) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,4,9) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (4,7,9) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨1,2,3,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨9,1,2,3,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 3 1 2 4 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 3 1 2 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 7 2 3 8 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 7 1 3 4 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 7 1 4 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,4,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,2,3,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,2,4,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,2,4,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (2,3,4,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (0,3,4) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (0,3,8) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (3,4,7) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (3,5,7) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 1 8 0 2 7 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 1 8 0 4 7 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,2,3,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,2,4,7)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .fan (0,3,5) 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (0,8,9) 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨9,0,2,3,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 1 7 2 3 4 8

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 7 8 0 1 4 9

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (2,4,7,8)

def clause104 : Clause := [(relation104.index facts true).getD []]

def terms105 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause105 : Clause := [(terms105.index facts).getD []]

theorem clause105_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause105).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms105 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms105,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation106 : Relation := .plucker ⟨1,3,7,8,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   clause105_holds S hs,
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 39, 19],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 20],⟨areaIndex (2,3,8),false,(246867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 26, 13],⟨areaIndex (2,8,9),false,(222489/500000)⟩⟩, .regular ⟨.polynomial 3,[53, 32, 51, 35, 8],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 27, 47, 36, 13],⟨areaIndex (1,2,4),true,(56917/500000)⟩⟩, .regular ⟨.polynomial 5,[49, 25, 45, 32, 13],⟨areaIndex (2,3,7),true,(155629/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 25, 45, 33, 14],⟨areaIndex (2,3,8),true,(254623/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 5, 51, 26, 34],⟨areaIndex (0,3,8),false,(14287/25000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 26, 50, 34, 9],⟨areaIndex (0,3,9),true,(12571/125000)⟩⟩, .regular ⟨.polynomial 8,[57, 36, 51, 4, 12],⟨areaIndex (0,2,4),true,(42581/250000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 21, 47, 34, 10],⟨areaIndex (0,4,8),true,(256391/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 22, 40, 35, 11],⟨areaIndex (1,4,8),true,(249961/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(249961/1000000)⟩, ⟨areaIndex (0,4,8),true,(256391/1000000)⟩, ⟨areaIndex (0,2,4),true,(42581/250000)⟩,
   ⟨areaIndex (0,3,9),true,(12571/125000)⟩, ⟨areaIndex (0,3,8),false,(14287/25000)⟩, ⟨areaIndex (2,3,8),true,(254623/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(155629/1000000)⟩, ⟨areaIndex (1,2,4),true,(56917/500000)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(222489/500000)⟩, ⟨areaIndex (2,3,8),false,(246867/500000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[5, 23, 36, 27, 9],⟨areaIndex (3,4,8),true,(55763/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 36, 50, 45, 15],⟨areaIndex (0,2,9),true,(146513/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 11, 46, 25, 37],⟨areaIndex (1,8,9),false,(56097/100000)⟩⟩, .regular ⟨.polynomial 14,[37, 64, 43, 59, 48, 55, 7],⟨areaIndex (1,2,7),true,(21881/200000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 65, 44, 58, 4, 56, 8],⟨areaIndex (1,4,7),true,(35641/200000)⟩⟩, .regular ⟨.polynomial 16,[0, 8, 29, 66, 46, 57, 25],⟨areaIndex (1,7,9),true,(73401/500000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 9, 29, 62, 41, 57, 26],⟨areaIndex (2,8,9),true,(71919/250000)⟩⟩, .regular ⟨.polynomial 17,[16, 27, 43, 10, 30, 63, 42],⟨areaIndex (0,3,8),false,(117853/250000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 55, 1, 66, 52, 56, 5],⟨areaIndex (0,2,7),true,(109363/1000000)⟩⟩, .regular ⟨.polynomial 19,[48, 57, 8, 0, 45, 61, 19],⟨areaIndex (0,4,7),true,(103989/500000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 1, 45, 62, 48, 0, 23],⟨areaIndex (0,7,9),true,(108641/1000000)⟩⟩, .regular ⟨.polynomial 21,[47, 0, 34, 2, 46, 59, 20],⟨areaIndex (0,4,7),true,(236019/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(236019/1000000)⟩, ⟨areaIndex (0,7,9),true,(108641/1000000)⟩, ⟨areaIndex (0,4,7),true,(103989/500000)⟩,
   ⟨areaIndex (0,2,7),true,(109363/1000000)⟩, ⟨areaIndex (0,3,8),false,(117853/250000)⟩, ⟨areaIndex (2,8,9),true,(71919/250000)⟩,
   ⟨areaIndex (1,7,9),true,(73401/500000)⟩, ⟨areaIndex (1,4,7),true,(35641/200000)⟩, ⟨areaIndex (1,2,7),true,(21881/200000)⟩,
   ⟨areaIndex (1,8,9),false,(56097/100000)⟩, ⟨areaIndex (0,2,9),true,(146513/1000000)⟩, ⟨areaIndex (3,4,8),true,(55763/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[21, 27, 48, 55, 35, 58, 47],⟨areaIndex (1,3,8),false,(523583/1000000)⟩⟩, .regular ⟨.polynomial 23,[49, 7, 36, 9, 48, 53, 22],⟨areaIndex (1,4,7),true,(51991/200000)⟩⟩,
   .regular ⟨.polynomial 24,[70, 54, 20, 71, 66, 59, 1],⟨areaIndex (0,2,7),true,(60109/500000)⟩⟩, .regular ⟨.polynomial 25,[69, 49, 14, 0, 66, 52, 26],⟨areaIndex (2,3,7),true,(217857/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 52, 70, 61, 76, 21, 31],⟨areaIndex (0,2,8),true,(7343/25000)⟩⟩, .regular ⟨.polynomial 27,[78, 41, 69, 58, 75, 47, 36],⟨areaIndex (1,3,7),true,(131049/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[74, 41, 69, 53, 1, 48, 37],⟨areaIndex (2,3,8),true,(138303/500000)⟩⟩, .regular ⟨.polynomial 29,[80, 44, 73, 59, 79, 47, 34],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩,
   .regular ⟨.polynomial 30,[53, 0, 70, 48, 73, 45, 40],⟨areaIndex (5,7,8),true,(97049/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 55, 56, 49, 59, 46, 34],⟨areaIndex (7,8,9),true,(23633/250000)⟩⟩,
   .regular ⟨.polynomial 32,[74, 2, 50],⟨areaIndex (0,3,8),true,(142433/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 63, 57],⟨areaIndex (1,2,8),true,(59081/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(59081/200000)⟩, ⟨areaIndex (0,3,8),true,(142433/500000)⟩, ⟨areaIndex (7,8,9),true,(23633/250000)⟩,
   ⟨areaIndex (5,7,8),true,(97049/1000000)⟩, ⟨areaIndex (0,7,8),true,(49433/500000)⟩, ⟨areaIndex (2,3,8),true,(138303/500000)⟩,
   ⟨areaIndex (1,3,7),true,(131049/1000000)⟩, ⟨areaIndex (0,2,8),true,(7343/25000)⟩, ⟨areaIndex (2,3,7),true,(217857/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(60109/500000)⟩, ⟨areaIndex (1,4,7),true,(51991/200000)⟩, ⟨areaIndex (1,3,8),false,(523583/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[6, 64, 52],⟨areaIndex (1,3,8),true,(317049/1000000)⟩⟩, .regular ⟨.polynomial 35,[65, 19, 3],⟨areaIndex (1,8,9),true,(167167/500000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 19, 49],⟨areaIndex (2,4,8),false,(218151/500000)⟩⟩, .regular ⟨.polynomial 37,[26, 55, 52],⟨areaIndex (3,4,7),true,(148763/500000)⟩⟩,
   .regular ⟨.polynomial 38,[57, 56, 7],⟨areaIndex (3,5,7),true,(283049/1000000)⟩⟩, .regular ⟨.polynomial 39,[54, 52, 7],⟨areaIndex (4,7,9),true,(70133/250000)⟩⟩,
   .support 40 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 3] ⟨areaIndex (1,2,4),true,(21177/125000)⟩, .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 18] ⟨areaIndex (1,2,3),true,(144213/1000000)⟩,
   .regular ⟨.polynomial 42,[0],⟨areaIndex (1,2,5),true,(144213/1000000)⟩⟩, .regular ⟨.polynomial 43,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[56, 68, 14, 19, 37, 72, 61],⟨areaIndex (3,7,9),true,(93857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[55, 7, 23, 87, 55],⟨areaIndex (0,4,7),false,(229187/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(229187/500000)⟩, ⟨areaIndex (3,7,9),true,(93857/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(144213/1000000)⟩, ⟨areaIndex (1,2,3),true,(144213/1000000)⟩, ⟨areaIndex (1,2,4),true,(21177/125000)⟩,
   ⟨areaIndex (4,7,9),true,(70133/250000)⟩, ⟨areaIndex (3,5,7),true,(283049/1000000)⟩, ⟨areaIndex (3,4,7),true,(148763/500000)⟩,
   ⟨areaIndex (2,4,8),false,(218151/500000)⟩, ⟨areaIndex (1,8,9),true,(167167/500000)⟩, ⟨areaIndex (1,3,8),true,(317049/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[56, 8, 24, 88, 44, 79, 77],⟨areaIndex (1,7,9),true,(79913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[57, 36, 38, 14, 57],⟨areaIndex (0,4,8),false,(113127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 66, 18, 90, 100, 6, 14],⟨areaIndex (1,2,7),true,(14367/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[54, 38, 39, 14, 83, 77, 74],⟨areaIndex (2,8,9),true,(306057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[54, 63, 14, 40, 9, 52],⟨areaIndex (2,4,8),false,(408993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[54, 13, 78, 25, 103, 102, 101],⟨areaIndex (0,1,7),true,(51213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[55, 41, 78, 23, 104, 103, 102],⟨areaIndex (0,1,8),true,(14471/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 68, 77, 80, 82, 24],⟨areaIndex (2,3,7),true,(220703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,4, false⟩,[3, 69, 78, 81, 3],⟨areaIndex (2,4,7),false,(222993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[57, 68, 5, 81, 101, 65, 48],⟨areaIndex (0,3,8),false,(400451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,7, true⟩,[58, 69, 6, 82, 31, 10, 35],⟨areaIndex (0,7,8),false,(99437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[59, 70, 7, 83, 45, 66],⟨areaIndex (0,8,9),false,(462729/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(462729/1000000)⟩, ⟨areaIndex (0,7,8),false,(99437/500000)⟩, ⟨areaIndex (0,3,8),false,(400451/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(222993/1000000)⟩, ⟨areaIndex (2,3,7),true,(220703/1000000)⟩, ⟨areaIndex (0,1,8),true,(14471/125000)⟩,
   ⟨areaIndex (0,1,7),true,(51213/500000)⟩, ⟨areaIndex (2,4,8),false,(408993/1000000)⟩, ⟨areaIndex (2,8,9),true,(306057/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(14367/100000)⟩, ⟨areaIndex (0,4,8),false,(113127/250000)⟩, ⟨areaIndex (1,7,9),true,(79913/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[60, 71, 8, 84, 65, 64],⟨areaIndex (1,2,8),false,(310591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[61, 72, 9, 85, 17, 64, 92],⟨areaIndex (1,3,8),false,(438939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[62, 73, 10, 86, 94, 64],⟨areaIndex (1,8,9),false,(29783/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[63, 74, 11, 87, 64, 89],⟨areaIndex (2,3,8),false,(219887/500000)⟩⟩,
   .regular ⟨.polynomial 44,[32, 77],⟨areaIndex (0,3,4),true,(174679/250000)⟩⟩, .regular ⟨.polynomial 45,[33, 32],⟨areaIndex (0,3,5),true,(140553/200000)⟩⟩,
   .regular ⟨.polynomial 46,[88, 32],⟨areaIndex (2,4,9),true,(347191/500000)⟩⟩, .regular ⟨.polynomial 47,[16, 95, 89],⟨areaIndex (1,2,8),true,(32967/100000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 96, 84],⟨areaIndex (1,3,7),false,(252939/1000000)⟩⟩, .regular ⟨.polynomial 49,[43, 20, 27],⟨areaIndex (1,4,9),true,(700313/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[98, 21, 36],⟨areaIndex (1,8,9),true,(173679/500000)⟩⟩, .regular ⟨.polynomial 3,[121, 1, 119, 103, 76],⟨areaIndex (0,1,9),true,(48283/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(48283/500000)⟩, ⟨areaIndex (1,8,9),true,(173679/500000)⟩, ⟨areaIndex (1,4,9),true,(700313/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(252939/1000000)⟩, ⟨areaIndex (1,2,8),true,(32967/100000)⟩, ⟨areaIndex (2,4,9),true,(347191/500000)⟩,
   ⟨areaIndex (0,3,5),true,(140553/200000)⟩, ⟨areaIndex (0,3,4),true,(174679/250000)⟩, ⟨areaIndex (2,3,8),false,(219887/500000)⟩,
   ⟨areaIndex (1,8,9),false,(29783/62500)⟩, ⟨areaIndex (1,3,8),false,(438939/1000000)⟩, ⟨areaIndex (1,2,8),false,(310591/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[116, 87, 37, 98, 8],⟨areaIndex (0,3,9),true,(55729/500000)⟩⟩, .regular ⟨.polynomial 52,[29, 88, 36, 99, 9],⟨areaIndex (1,3,9),true,(12193/125000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 85, 3, 98, 71],⟨areaIndex (1,4,8),true,(286693/1000000)⟩⟩, .regular ⟨.polynomial 54,[103, 23, 4, 97, 14],⟨areaIndex (7,8,9),true,(3913/40000)⟩⟩,
   .regular ⟨.polynomial 55,[39, 87, 1, 91, 13],⟨areaIndex (3,4,8),true,(117827/1000000)⟩⟩, .regular ⟨.polynomial 14,[99, 126, 105, 121, 9, 117, 19],⟨areaIndex (1,2,7),true,(167899/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 127, 106, 13, 3, 118, 20],⟨areaIndex (1,4,7),true,(13197/50000)⟩⟩, .regular ⟨.polynomial 16,[0, 6, 37, 128, 9, 119, 87],⟨areaIndex (1,7,9),true,(161309/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[104, 0, 91, 2, 13, 108, 77],⟨areaIndex (1,4,7),true,(70339/250000)⟩⟩, .regular ⟨.polynomial 24,[125, 109, 25, 26, 121, 13, 19],⟨areaIndex (0,2,7),true,(44843/250000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 110, 42, 27, 122, 7, 20],⟨areaIndex (0,4,7),true,(143627/500000)⟩⟩, .regular ⟨.polynomial 57,[123, 12, 36, 28, 10, 111, 21],⟨areaIndex (0,7,9),true,(24393/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(24393/200000)⟩, ⟨areaIndex (0,4,7),true,(143627/500000)⟩, ⟨areaIndex (0,2,7),true,(44843/250000)⟩,
   ⟨areaIndex (1,4,7),true,(70339/250000)⟩, ⟨areaIndex (1,7,9),true,(161309/1000000)⟩, ⟨areaIndex (1,4,7),true,(13197/50000)⟩,
   ⟨areaIndex (1,2,7),true,(167899/1000000)⟩, ⟨areaIndex (3,4,8),true,(117827/1000000)⟩, ⟨areaIndex (7,8,9),true,(3913/40000)⟩,
   ⟨areaIndex (1,4,8),true,(286693/1000000)⟩, ⟨areaIndex (1,3,9),true,(12193/125000)⟩, ⟨areaIndex (0,3,9),true,(55729/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[19, 106, 7, 2, 49, 109, 34],⟨areaIndex (2,3,7),true,(248853/1000000)⟩⟩, .regular ⟨.polynomial 58,[135, 44, 40, 125, 132, 0, 16],⟨areaIndex (0,2,5),true,(15537/62500)⟩⟩,
   .regular ⟨.polynomial 59,[130, 100, 20, 110, 0, 9, 40],⟨areaIndex (0,4,8),true,(273303/1000000)⟩⟩, .regular ⟨.polynomial 27,[136, 45, 127, 17, 33, 105, 94],⟨areaIndex (1,3,7),true,(5319/40000)⟩⟩,
   .regular ⟨.polynomial 60,[44, 99, 51, 21, 20, 106, 90],⟨areaIndex (2,3,8),true,(3693/12500)⟩⟩, .regular ⟨.polynomial 61,[139, 56, 3, 117, 136, 111, 30],⟨areaIndex (1,2,5),true,(102561/500000)⟩⟩,
   .regular ⟨.polynomial 29,[139, 103, 25, 118, 138, 106, 93],⟨areaIndex (0,7,8),true,(99357/1000000)⟩⟩, .regular ⟨.polynomial 30,[112, 0, 129, 107, 25, 104, 99],⟨areaIndex (5,7,8),true,(98063/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 1, 114],⟨areaIndex (0,2,8),true,(371729/1000000)⟩⟩, .regular ⟨.polynomial 63,[0, 33, 41],⟨areaIndex (0,2,9),true,(215057/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[134, 3, 110],⟨areaIndex (0,3,8),true,(285357/1000000)⟩⟩, .regular ⟨.polynomial 64,[17, 14, 38],⟨areaIndex (1,2,4),true,(113131/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(113131/500000)⟩, ⟨areaIndex (0,3,8),true,(285357/1000000)⟩, ⟨areaIndex (0,2,9),true,(215057/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(371729/1000000)⟩, ⟨areaIndex (5,7,8),true,(98063/1000000)⟩, ⟨areaIndex (0,7,8),true,(99357/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(102561/500000)⟩, ⟨areaIndex (2,3,8),true,(3693/12500)⟩, ⟨areaIndex (1,3,7),true,(5319/40000)⟩,
   ⟨areaIndex (0,4,8),true,(273303/1000000)⟩, ⟨areaIndex (0,2,5),true,(15537/62500)⟩, ⟨areaIndex (2,3,7),true,(248853/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[18, 124, 118],⟨areaIndex (1,2,8),true,(353899/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 34, 45],⟨areaIndex (1,2,9),true,(45857/250000)⟩⟩,
   .regular ⟨.polynomial 66,[61, 23, 21],⟨areaIndex (1,3,4),true,(721569/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 127, 115],⟨areaIndex (1,3,8),true,(12759/40000)⟩⟩,
   .regular ⟨.polynomial 67,[25, 29, 111],⟨areaIndex (1,4,9),true,(727051/1000000)⟩⟩, .regular ⟨.polynomial 35,[129, 21, 25],⟨areaIndex (1,8,9),true,(176067/500000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 118, 115],⟨areaIndex (3,4,7),true,(303827/1000000)⟩⟩, .regular ⟨.polynomial 38,[120, 119, 11],⟨areaIndex (3,5,7),true,(284063/1000000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 42] ⟨areaIndex (1,2,3),true,(202051/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[113, 2, 22, 145, 154, 6],⟨areaIndex (1,3,7),true,(13313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[114, 3, 23, 146, 34, 32, 5],⟨areaIndex (1,7,9),true,(10373/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[115, 30, 20, 12, 13, 133, 40],⟨areaIndex (2,8,9),true,(62419/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(62419/200000)⟩, ⟨areaIndex (1,7,9),true,(10373/62500)⟩, ⟨areaIndex (1,3,7),true,(13313/100000)⟩,
   ⟨areaIndex (1,2,3),true,(202051/1000000)⟩, ⟨areaIndex (3,5,7),true,(284063/1000000)⟩, ⟨areaIndex (3,4,7),true,(303827/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(176067/500000)⟩, ⟨areaIndex (1,4,9),true,(727051/1000000)⟩, ⟨areaIndex (1,3,8),true,(12759/40000)⟩,
   ⟨areaIndex (1,3,4),true,(721569/1000000)⟩, ⟨areaIndex (1,2,9),true,(45857/250000)⟩, ⟨areaIndex (1,2,8),true,(353899/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[48, 32, 24, 17, 158, 11, 10],⟨areaIndex (1,2,7),true,(181183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[48, 131, 137, 0, 7, 1],⟨areaIndex (7,8,9),true,(24861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[113, 33, 35, 10, 12, 136, 43],⟨areaIndex (2,8,9),true,(159701/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[113, 122, 9, 36, 113],⟨areaIndex (1,4,8),false,(449207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[114, 123, 10, 37, 16, 112],⟨areaIndex (2,4,8),false,(386821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,3, true⟩,[50, 3, 6, 141, 51, 39],⟨areaIndex (1,3,7),false,(242639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[115, 11, 139, 29, 164, 163, 162],⟨areaIndex (0,1,7),true,(643/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[116, 38, 139, 26, 165, 164, 163],⟨areaIndex (0,1,8),true,(116043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[116, 127, 5, 140, 160, 124, 43],⟨areaIndex (0,3,8),false,(99183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[117, 128, 6, 141, 23, 124],⟨areaIndex (0,8,9),false,(227463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[118, 129, 7, 142, 13, 121, 44],⟨areaIndex (1,3,8),false,(430803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[119, 130, 8, 143, 21, 121],⟨areaIndex (1,8,9),false,(93247/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(93247/200000)⟩, ⟨areaIndex (1,3,8),false,(430803/1000000)⟩, ⟨areaIndex (0,8,9),false,(227463/500000)⟩,
   ⟨areaIndex (0,3,8),false,(99183/250000)⟩, ⟨areaIndex (0,1,8),true,(116043/1000000)⟩, ⟨areaIndex (0,1,7),true,(643/6250)⟩,
   ⟨areaIndex (1,3,7),false,(242639/1000000)⟩, ⟨areaIndex (2,4,8),false,(386821/1000000)⟩, ⟨areaIndex (1,4,8),false,(449207/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(159701/500000)⟩, ⟨areaIndex (7,8,9),true,(24861/250000)⟩, ⟨areaIndex (1,2,7),true,(181183/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[29, 133],⟨areaIndex (0,3,4),true,(699207/1000000)⟩⟩, .regular ⟨.polynomial 45,[30, 29],⟨areaIndex (0,3,5),true,(70427/100000)⟩⟩,
   .regular ⟨.polynomial 46,[144, 12],⟨areaIndex (2,4,9),true,(349647/500000)⟩⟩, .regular ⟨.polynomial 47,[14, 151, 145],⟨areaIndex (1,2,8),true,(367183/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 49, 47],⟨areaIndex (1,3,4),true,(144699/200000)⟩⟩, .regular ⟨.polynomial 48,[19, 153, 141],⟨areaIndex (1,3,8),true,(31913/100000)⟩⟩,
   .regular ⟨.polynomial 69,[51, 24, 137],⟨areaIndex (1,4,9),true,(731827/1000000)⟩⟩, .regular ⟨.polynomial 50,[155, 20, 17],⟨areaIndex (1,8,9),true,(89603/250000)⟩⟩,
   .regular ⟨.polynomial 70,[141, 139, 18],⟨areaIndex (4,7,9),true,(71361/250000)⟩⟩, .regular ⟨.polynomial 3,[179, 2, 177, 31, 134],⟨areaIndex (0,1,9),true,(112651/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[6, 56, 32, 4, 10],⟨areaIndex (1,2,3),true,(101187/500000)⟩⟩, .regular ⟨.polynomial 72,[180, 158, 10, 0, 134],⟨areaIndex (0,2,3),true,(27547/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(27547/100000)⟩, ⟨areaIndex (1,2,3),true,(101187/500000)⟩, ⟨areaIndex (0,1,9),true,(112651/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(71361/250000)⟩, ⟨areaIndex (1,8,9),true,(89603/250000)⟩, ⟨areaIndex (1,4,9),true,(731827/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(31913/100000)⟩, ⟨areaIndex (1,3,4),true,(144699/200000)⟩, ⟨areaIndex (1,2,8),true,(367183/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(349647/500000)⟩, ⟨areaIndex (0,3,5),true,(70427/100000)⟩, ⟨areaIndex (0,3,4),true,(699207/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[0, 147, 37, 158, 68],⟨areaIndex (0,3,9),true,(118599/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 144, 5, 157, 130],⟨areaIndex (1,4,8),true,(37683/125000)⟩⟩,
   .regular ⟨.polynomial 54,[162, 23, 6, 156, 73],⟨areaIndex (7,8,9),true,(50739/500000)⟩⟩, .regular ⟨.polynomial 55,[9, 146, 1, 150, 15],⟨areaIndex (3,4,8),true,(12379/100000)⟩⟩,
   .regular ⟨.polynomial 73,[38, 151, 8, 162, 133],⟨areaIndex (1,3,9),true,(28311/250000)⟩⟩, .regular ⟨.polynomial 74,[41, 4, 14, 186, 39, 16, 139],⟨areaIndex (0,2,3),true,(291557/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[160, 187, 166, 0, 14, 178, 21],⟨areaIndex (1,2,7),true,(94919/500000)⟩⟩, .regular ⟨.polynomial 75,[15, 6, 28, 188, 41, 44, 19],⟨areaIndex (0,2,3),true,(154591/500000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 7, 11, 189, 13, 180, 148],⟨areaIndex (1,7,9),true,(170289/1000000)⟩⟩, .regular ⟨.polynomial 18,[17, 57, 30, 26, 43, 50, 21],⟨areaIndex (0,2,7),true,(102811/500000)⟩⟩,
   .regular ⟨.polynomial 76,[157, 0, 31, 182, 168, 51, 78],⟨areaIndex (0,7,9),true,(132039/1000000)⟩⟩, .regular ⟨.polynomial 23,[167, 2, 154, 4, 20, 171, 140],⟨areaIndex (1,4,7),true,(146299/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(146299/500000)⟩, ⟨areaIndex (0,7,9),true,(132039/1000000)⟩, ⟨areaIndex (0,2,7),true,(102811/500000)⟩,
   ⟨areaIndex (1,7,9),true,(170289/1000000)⟩, ⟨areaIndex (0,2,3),true,(154591/500000)⟩, ⟨areaIndex (1,2,7),true,(94919/500000)⟩,
   ⟨areaIndex (0,2,3),true,(291557/1000000)⟩, ⟨areaIndex (1,3,9),true,(28311/250000)⟩, ⟨areaIndex (3,4,8),true,(12379/100000)⟩,
   ⟨areaIndex (7,8,9),true,(50739/500000)⟩, ⟨areaIndex (1,4,8),true,(37683/125000)⟩, ⟨areaIndex (0,3,9),true,(118599/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[4, 172, 59, 28, 184, 20, 25],⟨areaIndex (0,2,7),true,(213043/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 173, 42, 29, 185, 11, 26],⟨areaIndex (0,4,7),true,(14893/50000)⟩⟩,
   .regular ⟨.polynomial 77,[21, 168, 10, 7, 20, 171, 34],⟨areaIndex (2,3,7),true,(26817/100000)⟩⟩, .regular ⟨.polynomial 78,[158, 8, 19, 172, 20, 169, 35],⟨areaIndex (2,7,9),true,(33127/125000)⟩⟩,
   .regular ⟨.polynomial 58,[198, 44, 58, 188, 195, 1, 34],⟨areaIndex (0,2,5),true,(290283/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 163, 27, 173, 0, 13, 103],⟨areaIndex (0,4,8),true,(287959/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[199, 21, 190, 23, 35, 168, 157],⟨areaIndex (1,3,7),true,(27439/200000)⟩⟩, .regular ⟨.polynomial 60,[20, 162, 25, 28, 27, 169, 153],⟨areaIndex (2,3,8),true,(308757/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[201, 165, 31, 180, 200, 168, 155],⟨areaIndex (0,7,8),true,(6213/62500)⟩⟩, .regular ⟨.polynomial 30,[174, 0, 191, 169, 31, 166, 161],⟨areaIndex (5,7,8),true,(49117/500000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 1, 176],⟨areaIndex (0,2,8),true,(405451/1000000)⟩⟩, .regular ⟨.polynomial 63,[0, 37, 44],⟨areaIndex (0,2,9),true,(269927/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(269927/1000000)⟩, ⟨areaIndex (0,2,8),true,(405451/1000000)⟩, ⟨areaIndex (5,7,8),true,(49117/500000)⟩,
   ⟨areaIndex (0,7,8),true,(6213/62500)⟩, ⟨areaIndex (2,3,8),true,(308757/1000000)⟩, ⟨areaIndex (1,3,7),true,(27439/200000)⟩,
   ⟨areaIndex (0,4,8),true,(287959/1000000)⟩, ⟨areaIndex (0,2,5),true,(290283/1000000)⟩, ⟨areaIndex (2,7,9),true,(33127/125000)⟩,
   ⟨areaIndex (2,3,7),true,(26817/100000)⟩, ⟨areaIndex (0,4,7),true,(14893/50000)⟩, ⟨areaIndex (0,2,7),true,(213043/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[196, 3, 172],⟨areaIndex (0,3,8),true,(8919/31250)⟩⟩, .regular ⟨.polynomial 79,[11, 14, 28],⟨areaIndex (0,4,9),true,(715343/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[34, 39, 6],⟨areaIndex (1,2,3),true,(245137/1000000)⟩⟩, .regular ⟨.polynomial 81,[35, 25, 46],⟨areaIndex (1,2,4),true,(140913/500000)⟩⟩,
   .regular ⟨.polynomial 82,[164, 162, 37],⟨areaIndex (1,2,4),false,(388019/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 189, 183],⟨areaIndex (1,2,8),true,(187919/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 42, 51],⟨areaIndex (1,2,9),true,(45801/200000)⟩⟩, .regular ⟨.polynomial 34,[12, 191, 179],⟨areaIndex (1,3,8),true,(64639/200000)⟩⟩,
   .regular ⟨.polynomial 67,[30, 36, 175],⟨areaIndex (1,4,9),true,(188219/250000)⟩⟩, .regular ⟨.polynomial 35,[193, 24, 30],⟨areaIndex (1,8,9),true,(364767/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[14, 190, 30],⟨areaIndex (2,3,4),true,(711547/1000000)⟩⟩, .regular ⟨.polynomial 37,[31, 183, 180],⟨areaIndex (3,4,7),true,(30979/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30979/100000)⟩, ⟨areaIndex (2,3,4),true,(711547/1000000)⟩, ⟨areaIndex (1,8,9),true,(364767/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(188219/250000)⟩, ⟨areaIndex (1,3,8),true,(64639/200000)⟩, ⟨areaIndex (1,2,9),true,(45801/200000)⟩,
   ⟨areaIndex (1,2,8),true,(187919/500000)⟩, ⟨areaIndex (1,2,4),false,(388019/500000)⟩, ⟨areaIndex (1,2,4),true,(140913/500000)⟩,
   ⟨areaIndex (1,2,3),true,(245137/1000000)⟩, ⟨areaIndex (0,4,9),true,(715343/1000000)⟩, ⟨areaIndex (0,3,8),true,(8919/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[181, 179, 33],⟨areaIndex (4,7,9),true,(143739/500000)⟩⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (1,2,5),true,(245137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[178, 2, 24, 210, 40, 33, 5],⟨areaIndex (1,7,9),true,(182997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[179, 35, 21, 14, 15, 197, 48],⟨areaIndex (2,8,9),true,(322641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[54, 37, 29, 19, 222, 10, 9],⟨areaIndex (1,2,7),true,(20481/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[112, 195, 201, 0, 9, 21],⟨areaIndex (3,7,8),true,(23653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[113, 196, 202, 1, 8, 2],⟨areaIndex (7,8,9),true,(51457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[178, 39, 41, 11, 12, 201, 52],⟨areaIndex (2,8,9),true,(165463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[178, 7, 5, 32, 178],⟨areaIndex (1,4,7),false,(211933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[179, 188, 11, 43, 179],⟨areaIndex (1,4,8),false,(218287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[180, 189, 12, 44, 18, 178],⟨areaIndex (2,4,8),false,(369503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[59, 4, 8, 207, 227, 29, 21],⟨areaIndex (0,4,7),true,(11953/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(11953/40000)⟩, ⟨areaIndex (2,4,8),false,(369503/1000000)⟩, ⟨areaIndex (1,4,8),false,(218287/500000)⟩,
   ⟨areaIndex (1,4,7),false,(211933/500000)⟩, ⟨areaIndex (2,8,9),true,(165463/500000)⟩, ⟨areaIndex (7,8,9),true,(51457/500000)⟩,
   ⟨areaIndex (3,7,8),true,(23653/250000)⟩, ⟨areaIndex (1,2,7),true,(20481/100000)⟩, ⟨areaIndex (2,8,9),true,(322641/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(182997/1000000)⟩, ⟨areaIndex (1,2,5),true,(245137/1000000)⟩, ⟨areaIndex (4,7,9),true,(143739/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,1,3, true⟩,[60, 5, 9, 208, 61, 43],⟨areaIndex (1,3,7),false,(227189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[182, 13, 206, 34, 231, 230, 229],⟨areaIndex (0,1,7),true,(51581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[183, 46, 206, 30, 232, 231, 230],⟨areaIndex (0,1,8),true,(58119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,4, false⟩,[4, 196, 205, 208, 4],⟨areaIndex (2,4,7),false,(183503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[184, 195, 8, 208, 28, 191],⟨areaIndex (0,8,9),false,(11217/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[185, 196, 9, 209, 24, 189],⟨areaIndex (1,2,8),false,(62109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[186, 197, 10, 210, 27, 189, 49],⟨areaIndex (1,3,8),false,(420537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[187, 198, 11, 211, 24, 189],⟨areaIndex (1,8,9),false,(230523/500000)⟩⟩,
   .regular ⟨.polynomial 45,[35, 34],⟨areaIndex (0,3,5),true,(176123/250000)⟩⟩, .regular ⟨.polynomial 84,[229, 9, 21],⟨areaIndex (0,3,4),true,(140323/200000)⟩⟩,
   .regular ⟨.polynomial 85,[230, 37, 16],⟨areaIndex (0,3,8),true,(14351/50000)⟩⟩, .regular ⟨.polynomial 86,[11, 48, 22],⟨areaIndex (0,4,9),true,(359171/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(359171/500000)⟩, ⟨areaIndex (0,3,8),true,(14351/50000)⟩, ⟨areaIndex (0,3,4),true,(140323/200000)⟩,
   ⟨areaIndex (0,3,5),true,(176123/250000)⟩, ⟨areaIndex (1,8,9),false,(230523/500000)⟩, ⟨areaIndex (1,3,8),false,(420537/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(62109/100000)⟩, ⟨areaIndex (0,8,9),false,(11217/25000)⟩, ⟨areaIndex (2,4,7),false,(183503/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(58119/500000)⟩, ⟨areaIndex (0,1,7),true,(51581/500000)⟩, ⟨areaIndex (1,3,7),false,(227189/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[19, 220, 214],⟨areaIndex (1,2,8),true,(39081/100000)⟩⟩, .regular ⟨.polynomial 47,[7, 221, 215],⟨areaIndex (1,2,7),false,(43509/100000)⟩⟩,
   .regular ⟨.polynomial 68,[30, 60, 58],⟨areaIndex (1,3,4),true,(748449/1000000)⟩⟩, .regular ⟨.polynomial 48,[44, 223, 21],⟨areaIndex (1,3,8),true,(324807/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[52, 25, 27],⟨areaIndex (1,4,9),true,(763073/1000000)⟩⟩, .regular ⟨.polynomial 50,[225, 26, 22],⟨areaIndex (1,8,9),true,(378911/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 226, 27],⟨areaIndex (7,8,9),false,(185049/1000000)⟩⟩, .regular ⟨.polynomial 2,[223, 23, 210],⟨areaIndex (2,4,9),true,(351463/500000)⟩⟩,
   .regular ⟨.polynomial 87,[64, 26, 213],⟨areaIndex (3,4,7),true,(155701/500000)⟩⟩, .regular ⟨.polynomial 88,[218, 27, 47],⟨areaIndex (3,5,7),true,(142923/500000)⟩⟩,
   .regular ⟨.polynomial 70,[215, 213, 27],⟨areaIndex (4,7,9),true,(144457/500000)⟩⟩, .regular ⟨.polynomial 3,[253, 6, 251, 40, 42],⟨areaIndex (0,1,9),true,(981/8000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(981/8000)⟩, ⟨areaIndex (4,7,9),true,(144457/500000)⟩, ⟨areaIndex (3,5,7),true,(142923/500000)⟩,
   ⟨areaIndex (3,4,7),true,(155701/500000)⟩, ⟨areaIndex (2,4,9),true,(351463/500000)⟩, ⟨areaIndex (7,8,9),false,(185049/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(378911/1000000)⟩, ⟨areaIndex (1,4,9),true,(763073/1000000)⟩, ⟨areaIndex (1,3,8),true,(324807/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(748449/1000000)⟩, ⟨areaIndex (1,2,7),false,(43509/100000)⟩, ⟨areaIndex (1,2,8),true,(39081/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 71,[11, 67, 41, 8, 16],⟨areaIndex (1,2,3),true,(128663/500000)⟩⟩, .regular ⟨.polynomial 72,[254, 38, 15, 0, 208],⟨areaIndex (0,2,3),true,(32209/100000)⟩⟩,
   .regular ⟨.polynomial 89,[255, 5, 246, 11, 214],⟨areaIndex (1,3,7),true,(137423/1000000)⟩⟩, .regular ⟨.polynomial 51,[1, 222, 16, 233, 143],⟨areaIndex (0,3,9),true,(128809/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[236, 60, 37, 230, 9],⟨areaIndex (1,2,7),true,(225157/1000000)⟩⟩, .regular ⟨.polynomial 91,[2, 222, 237, 8, 32],⟨areaIndex (3,7,8),true,(24619/250000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 221, 12, 234, 207],⟨areaIndex (1,4,8),true,(63851/200000)⟩⟩, .regular ⟨.polynomial 54,[239, 35, 13, 233, 25],⟨areaIndex (7,8,9),true,(6643/62500)⟩⟩,
   .regular ⟨.polynomial 55,[16, 223, 1, 227, 24],⟨areaIndex (3,4,8),true,(129917/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 13, 21, 50, 215],⟨areaIndex (0,2,9),true,(140159/500000)⟩⟩,
   .regular ⟨.polynomial 73,[51, 229, 16, 240, 211],⟨areaIndex (1,3,9),true,(127053/1000000)⟩⟩, .regular ⟨.polynomial 75,[22, 7, 39, 264, 52, 24, 27],⟨areaIndex (0,2,3),true,(180103/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(180103/500000)⟩, ⟨areaIndex (1,3,9),true,(127053/1000000)⟩, ⟨areaIndex (0,2,9),true,(140159/500000)⟩,
   ⟨areaIndex (3,4,8),true,(129917/1000000)⟩, ⟨areaIndex (7,8,9),true,(6643/62500)⟩, ⟨areaIndex (1,4,8),true,(63851/200000)⟩,
   ⟨areaIndex (3,7,8),true,(24619/250000)⟩, ⟨areaIndex (1,2,7),true,(225157/1000000)⟩, ⟨areaIndex (0,3,9),true,(128809/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(137423/1000000)⟩, ⟨areaIndex (0,2,3),true,(32209/100000)⟩, ⟨areaIndex (1,2,3),true,(128663/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[23, 73, 40, 34, 53, 63, 28],⟨areaIndex (0,2,7),true,(235347/1000000)⟩⟩, .regular ⟨.polynomial 76,[232, 0, 41, 257, 243, 64, 153],⟨areaIndex (0,7,9),true,(140773/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[242, 47, 229, 9, 18, 246, 215],⟨areaIndex (1,4,7),true,(308707/1000000)⟩⟩, .regular ⟨.polynomial 92,[71, 36, 1, 26, 5, 247, 31],⟨areaIndex (0,2,7),true,(242687/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[17, 37, 2, 9, 28, 248, 32],⟨areaIndex (0,4,7),true,(15761/50000)⟩⟩, .regular ⟨.polynomial 77,[26, 243, 8, 12, 25, 246, 43],⟨areaIndex (2,3,7),true,(29563/100000)⟩⟩,
   .regular ⟨.polynomial 78,[233, 13, 24, 247, 25, 244, 44],⟨areaIndex (2,7,9),true,(291231/1000000)⟩⟩, .regular ⟨.polynomial 58,[273, 21, 53, 263, 270, 1, 42],⟨areaIndex (0,2,5),true,(169187/500000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 238, 35, 248, 0, 11, 178],⟨areaIndex (0,4,8),true,(302109/1000000)⟩⟩, .regular ⟨.polynomial 27,[274, 22, 265, 28, 43, 243, 232],⟨areaIndex (1,3,7),true,(70561/500000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 237, 30, 26, 33, 244, 228],⟨areaIndex (2,3,8),true,(161343/500000)⟩⟩, .regular ⟨.polynomial 29,[276, 240, 37, 255, 275, 17, 230],⟨areaIndex (0,7,8),true,(20061/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20061/200000)⟩, ⟨areaIndex (2,3,8),true,(161343/500000)⟩, ⟨areaIndex (1,3,7),true,(70561/500000)⟩,
   ⟨areaIndex (0,4,8),true,(302109/1000000)⟩, ⟨areaIndex (0,2,5),true,(169187/500000)⟩, ⟨areaIndex (2,7,9),true,(291231/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29563/100000)⟩, ⟨areaIndex (0,4,7),true,(15761/50000)⟩, ⟨areaIndex (0,2,7),true,(242687/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(308707/1000000)⟩, ⟨areaIndex (0,7,9),true,(140773/1000000)⟩, ⟨areaIndex (0,2,7),true,(235347/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[249, 0, 266, 18, 39, 241, 236],⟨areaIndex (5,7,8),true,(24739/250000)⟩⟩, .regular ⟨.polynomial 62,[9, 1, 251],⟨areaIndex (0,2,8),true,(54499/125000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 45, 54],⟨areaIndex (0,2,9),true,(159119/500000)⟩⟩, .regular ⟨.polynomial 32,[271, 3, 21],⟨areaIndex (0,3,8),true,(291781/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 14, 29],⟨areaIndex (0,4,9),true,(744907/1000000)⟩⟩, .regular ⟨.polynomial 94,[24, 52, 11],⟨areaIndex (1,2,3),true,(146799/500000)⟩⟩,
   .regular ⟨.polynomial 64,[25, 15, 50],⟨areaIndex (1,2,4),true,(350361/1000000)⟩⟩, .regular ⟨.polynomial 95,[41, 58, 260],⟨areaIndex (1,2,4),false,(191489/250000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 264, 258],⟨areaIndex (1,2,8),true,(411157/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 49, 61],⟨areaIndex (1,2,9),true,(281037/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[42, 27, 25],⟨areaIndex (1,3,4),true,(773979/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 267, 29],⟨areaIndex (1,3,8),true,(166299/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(166299/500000)⟩, ⟨areaIndex (1,3,4),true,(773979/1000000)⟩, ⟨areaIndex (1,2,9),true,(281037/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(411157/1000000)⟩, ⟨areaIndex (1,2,4),false,(191489/250000)⟩, ⟨areaIndex (1,2,4),true,(350361/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(146799/500000)⟩, ⟨areaIndex (0,4,9),true,(744907/1000000)⟩, ⟨areaIndex (0,3,8),true,(291781/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(159119/500000)⟩, ⟨areaIndex (0,2,8),true,(54499/125000)⟩, ⟨areaIndex (5,7,8),true,(24739/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 67,[29, 42, 251],⟨areaIndex (1,4,9),true,(395583/500000)⟩⟩, .regular ⟨.polynomial 35,[269, 70, 29],⟨areaIndex (1,8,9),true,(76457/200000)⟩⟩,
   .regular ⟨.polynomial 83,[15, 266, 29],⟨areaIndex (2,3,4),true,(731603/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 33, 256],⟨areaIndex (3,4,7),true,(321393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[261, 34, 15],⟨areaIndex (3,5,7),true,(4538/15625)⟩⟩, .regular ⟨.polynomial 39,[258, 256, 33],⟨areaIndex (4,7,9),true,(4567/15625)⟩⟩,
   .regular ⟨.polynomial 42,[12],⟨areaIndex (1,2,5),true,(146799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[255, 3, 26, 287, 296, 8],⟨areaIndex (1,3,7),true,(70999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[256, 4, 27, 288, 44, 33, 7],⟨areaIndex (1,7,9),true,(19751/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[257, 36, 24, 17, 18, 275, 49],⟨areaIndex (2,8,9),true,(42139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 38, 32, 22, 300, 13, 12],⟨areaIndex (1,2,7),true,(117429/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[65, 273, 279, 0, 9, 1],⟨areaIndex (7,8,9),true,(2693/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(2693/25000)⟩, ⟨areaIndex (1,2,7),true,(117429/500000)⟩, ⟨areaIndex (2,8,9),true,(42139/125000)⟩,
   ⟨areaIndex (1,7,9),true,(19751/100000)⟩, ⟨areaIndex (1,3,7),true,(70999/500000)⟩, ⟨areaIndex (1,2,5),true,(146799/500000)⟩,
   ⟨areaIndex (4,7,9),true,(4567/15625)⟩, ⟨areaIndex (3,5,7),true,(4538/15625)⟩, ⟨areaIndex (3,4,7),true,(321393/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(731603/1000000)⟩, ⟨areaIndex (1,8,9),true,(76457/200000)⟩, ⟨areaIndex (1,4,9),true,(395583/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[255, 39, 41, 12, 14, 278, 52],⟨areaIndex (2,8,9),true,(347141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[255, 7, 4, 34, 255],⟨areaIndex (1,4,7),false,(404543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[256, 265, 12, 43, 256],⟨areaIndex (1,4,8),false,(26191/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[257, 266, 13, 44, 20, 255],⟨areaIndex (2,4,8),false,(173187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[68, 4, 7, 284, 304, 31, 23],⟨areaIndex (0,4,7),true,(318763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,3, true⟩,[69, 5, 8, 285, 70, 42],⟨areaIndex (1,3,7),false,(8473/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[70, 6, 9, 286, 262, 255],⟨areaIndex (2,7,9),false,(405529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,8, false⟩,[71, 7, 10, 287, 4, 270],⟨areaIndex (4,7,8),false,(27249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[261, 16, 285, 38, 310, 309, 308],⟨areaIndex (0,1,7),true,(25891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[262, 48, 285, 34, 311, 310, 309],⟨areaIndex (0,1,8),true,(58221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[263, 49, 286, 35, 38, 73, 300],⟨areaIndex (0,5,8),true,(326887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,4, false⟩,[7, 276, 285, 288, 7],⟨areaIndex (2,4,7),false,(80187/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(80187/500000)⟩, ⟨areaIndex (0,5,8),true,(326887/1000000)⟩, ⟨areaIndex (0,1,8),true,(58221/500000)⟩,
   ⟨areaIndex (0,1,7),true,(25891/250000)⟩, ⟨areaIndex (4,7,8),false,(27249/200000)⟩, ⟨areaIndex (2,7,9),false,(405529/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(8473/40000)⟩, ⟨areaIndex (0,4,7),true,(318763/1000000)⟩, ⟨areaIndex (2,4,8),false,(173187/500000)⟩,
   ⟨areaIndex (1,4,8),false,(26191/62500)⟩, ⟨areaIndex (1,4,7),false,(404543/1000000)⟩, ⟨areaIndex (2,8,9),true,(347141/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[264, 275, 11, 288, 33, 271],⟨areaIndex (0,8,9),false,(22159/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[265, 276, 12, 289, 29, 269],⟨areaIndex (1,2,8),false,(307799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[266, 277, 13, 290, 28, 268],⟨areaIndex (1,8,9),false,(455123/1000000)⟩⟩, .regular ⟨.polynomial 96,[35, 4, 284],⟨areaIndex (0,3,5),true,(177917/250000)⟩⟩,
   .regular ⟨.polynomial 86,[11, 50, 22],⟨areaIndex (0,4,9),true,(46989/62500)⟩⟩, .regular ⟨.polynomial 97,[41, 51, 17],⟨areaIndex (0,8,9),true,(174399/500000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 298, 292],⟨areaIndex (1,2,8),true,(210429/500000)⟩⟩, .regular ⟨.polynomial 68,[31, 60, 58],⟨areaIndex (1,3,4),true,(78177/100000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 300, 62],⟨areaIndex (1,3,8),true,(166737/500000)⟩⟩, .regular ⟨.polynomial 49,[54, 24, 27],⟨areaIndex (1,4,9),true,(159701/200000)⟩⟩,
   .regular ⟨.polynomial 50,[302, 25, 22],⟨areaIndex (1,8,9),true,(39823/100000)⟩⟩, .regular ⟨.polynomial 50,[8, 303, 26],⟨areaIndex (7,8,9),false,(164613/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(164613/1000000)⟩, ⟨areaIndex (1,8,9),true,(39823/100000)⟩, ⟨areaIndex (1,4,9),true,(159701/200000)⟩,
   ⟨areaIndex (1,3,8),true,(166737/500000)⟩, ⟨areaIndex (1,3,4),true,(78177/100000)⟩, ⟨areaIndex (1,2,8),true,(210429/500000)⟩,
   ⟨areaIndex (0,8,9),true,(174399/500000)⟩, ⟨areaIndex (0,4,9),true,(46989/62500)⟩, ⟨areaIndex (0,3,5),true,(177917/250000)⟩,
   ⟨areaIndex (1,8,9),false,(455123/1000000)⟩, ⟨areaIndex (1,2,8),false,(307799/500000)⟩, ⟨areaIndex (0,8,9),false,(22159/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 2,[300, 23, 287],⟨areaIndex (2,4,9),true,(719141/1000000)⟩⟩, .regular ⟨.polynomial 70,[290, 288, 25],⟨areaIndex (4,7,9),true,(7343/25000)⟩⟩,
   .regular ⟨.polynomial 3,[328, 4, 326, 40, 42],⟨areaIndex (0,1,9),true,(135719/1000000)⟩⟩, .regular ⟨.polynomial 89,[328, 35, 319, 7, 287],⟨areaIndex (1,3,7),true,(35713/250000)⟩⟩,
   .regular ⟨.polynomial 98,[45, 294, 310, 304, 25],⟨areaIndex (2,4,5),true,(1481/10000)⟩⟩, .regular ⟨.polynomial 99,[24, 303, 53, 306, 21],⟨areaIndex (0,2,7),true,(286053/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[310, 59, 33, 304, 6],⟨areaIndex (1,2,7),true,(276119/1000000)⟩⟩, .regular ⟨.polynomial 91,[3, 296, 311, 39, 29],⟨areaIndex (3,7,8),true,(26681/250000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 295, 9, 308, 281],⟨areaIndex (1,4,8),true,(21103/62500)⟩⟩, .regular ⟨.polynomial 53,[14, 296, 10, 309, 30],⟨areaIndex (2,8,9),true,(179267/500000)⟩⟩,
   .regular ⟨.polynomial 54,[314, 0, 11, 308, 10],⟨areaIndex (1,2,8),true,(213771/500000)⟩⟩, .regular ⟨.polynomial 54,[315, 1, 12, 309, 21],⟨areaIndex (7,8,9),true,(57163/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(57163/500000)⟩, ⟨areaIndex (1,2,8),true,(213771/500000)⟩, ⟨areaIndex (2,8,9),true,(179267/500000)⟩,
   ⟨areaIndex (1,4,8),true,(21103/62500)⟩, ⟨areaIndex (3,7,8),true,(26681/250000)⟩, ⟨areaIndex (1,2,7),true,(276119/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(286053/1000000)⟩, ⟨areaIndex (2,4,5),true,(1481/10000)⟩, ⟨areaIndex (1,3,7),true,(35713/250000)⟩,
   ⟨areaIndex (0,1,9),true,(135719/1000000)⟩, ⟨areaIndex (4,7,9),true,(7343/25000)⟩, ⟨areaIndex (2,4,9),true,(719141/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 55,[15, 299, 3, 303, 21],⟨areaIndex (3,4,8),true,(137137/1000000)⟩⟩, .regular ⟨.polynomial 100,[313, 5, 311, 0, 225],⟨areaIndex (4,7,8),true,(24177/250000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 13, 21, 52, 292],⟨areaIndex (0,2,9),true,(43173/125000)⟩⟩, .regular ⟨.polynomial 101,[0, 306, 21, 317, 288],⟨areaIndex (0,3,9),true,(145083/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[54, 307, 17, 318, 289],⟨areaIndex (1,3,9),true,(70983/500000)⟩⟩, .regular ⟨.polynomial 75,[6, 1, 7, 342, 55, 61, 26],⟨areaIndex (0,2,3),true,(435497/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[309, 12, 8, 334, 320, 66, 230],⟨areaIndex (0,7,9),true,(157523/1000000)⟩⟩, .regular ⟨.polynomial 102,[52, 323, 6, 12, 319, 15, 41],⟨areaIndex (2,3,8),true,(36031/100000)⟩⟩,
   .regular ⟨.polynomial 23,[320, 47, 307, 13, 19, 324, 42],⟨areaIndex (2,8,9),true,(73003/200000)⟩⟩, .regular ⟨.polynomial 23,[321, 48, 308, 14, 20, 325, 294],⟨areaIndex (1,4,7),true,(165923/500000)⟩⟩,
   .regular ⟨.polynomial 92,[75, 36, 3, 11, 7, 326, 31],⟨areaIndex (0,2,7),true,(293063/1000000)⟩⟩, .regular ⟨.polynomial 93,[21, 37, 4, 14, 30, 327, 32],⟨areaIndex (0,4,7),true,(345639/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(345639/1000000)⟩, ⟨areaIndex (0,2,7),true,(293063/1000000)⟩, ⟨areaIndex (1,4,7),true,(165923/500000)⟩,
   ⟨areaIndex (2,8,9),true,(73003/200000)⟩, ⟨areaIndex (2,3,8),true,(36031/100000)⟩, ⟨areaIndex (0,7,9),true,(157523/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(435497/1000000)⟩, ⟨areaIndex (1,3,9),true,(70983/500000)⟩, ⟨areaIndex (0,3,9),true,(145083/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(43173/125000)⟩, ⟨areaIndex (4,7,8),true,(24177/250000)⟩, ⟨areaIndex (3,4,8),true,(137137/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 77,[28, 322, 11, 17, 27, 325, 45],⟨areaIndex (2,3,7),true,(337863/1000000)⟩⟩, .regular ⟨.polynomial 78,[312, 18, 26, 326, 27, 323, 42],⟨areaIndex (1,4,8),true,(337769/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[352, 57, 55, 342, 349, 1, 44],⟨areaIndex (0,2,5),true,(404749/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 317, 35, 327, 0, 14, 257],⟨areaIndex (0,4,8),true,(64953/200000)⟩⟩,
   .regular ⟨.polynomial 27,[353, 26, 344, 30, 43, 322, 311],⟨areaIndex (1,3,7),true,(72867/500000)⟩⟩, .regular ⟨.polynomial 103,[353, 17, 36, 333, 26, 15, 307],⟨areaIndex (0,7,8),true,(53181/500000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 0, 328],⟨areaIndex (0,2,8),true,(19697/40000)⟩⟩, .regular ⟨.polynomial 63,[0, 42, 10],⟨areaIndex (0,2,9),true,(20713/50000)⟩⟩,
   .regular ⟨.polynomial 32,[348, 2, 24],⟨areaIndex (0,3,8),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 94,[26, 51, 8],⟨areaIndex (1,2,3),true,(402157/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 12, 46],⟨areaIndex (1,2,4),true,(447591/1000000)⟩⟩, .regular ⟨.polynomial 33,[28, 339, 333],⟨areaIndex (1,2,8),true,(462119/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(462119/1000000)⟩, ⟨areaIndex (1,2,4),true,(447591/1000000)⟩, ⟨areaIndex (1,2,3),true,(402157/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(153043/500000)⟩, ⟨areaIndex (0,2,9),true,(20713/50000)⟩, ⟨areaIndex (0,2,8),true,(19697/40000)⟩,
   ⟨areaIndex (0,7,8),true,(53181/500000)⟩, ⟨areaIndex (1,3,7),true,(72867/500000)⟩, ⟨areaIndex (0,4,8),true,(64953/200000)⟩,
   ⟨areaIndex (0,2,5),true,(404749/1000000)⟩, ⟨areaIndex (1,4,8),true,(337769/1000000)⟩, ⟨areaIndex (2,3,7),true,(337863/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 65,[0, 45, 15],⟨areaIndex (1,2,9),true,(372011/1000000)⟩⟩, .regular ⟨.polynomial 66,[40, 11, 24],⟨areaIndex (1,3,4),true,(40419/50000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 342, 30],⟨areaIndex (1,3,8),true,(172729/500000)⟩⟩, .regular ⟨.polynomial 67,[13, 40, 326],⟨areaIndex (1,4,9),true,(828999/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[344, 67, 28],⟨areaIndex (1,8,9),true,(101209/250000)⟩⟩, .regular ⟨.polynomial 83,[21, 341, 28],⟨areaIndex (2,3,4),true,(776447/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[343, 340, 28],⟨areaIndex (2,4,8),true,(70677/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 22, 330],⟨areaIndex (2,4,9),true,(740723/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 36, 30],⟨areaIndex (3,4,7),true,(340569/1000000)⟩⟩, .regular ⟨.polynomial 39,[31, 332, 33],⟨areaIndex (4,7,9),true,(152017/500000)⟩⟩,
   .regular ⟨.polynomial 105,[41],⟨areaIndex (2,3,4),false,(8519/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[331, 2, 23, 363, 331],⟨areaIndex (0,4,7),false,(415331/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(415331/1000000)⟩, ⟨areaIndex (2,3,4),false,(8519/10000)⟩, ⟨areaIndex (4,7,9),true,(152017/500000)⟩,
   ⟨areaIndex (3,4,7),true,(340569/1000000)⟩, ⟨areaIndex (2,4,9),true,(740723/1000000)⟩, ⟨areaIndex (2,4,8),true,(70677/250000)⟩,
   ⟨areaIndex (2,3,4),true,(776447/1000000)⟩, ⟨areaIndex (1,8,9),true,(101209/250000)⟩, ⟨areaIndex (1,4,9),true,(828999/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(172729/500000)⟩, ⟨areaIndex (1,3,4),true,(40419/50000)⟩, ⟨areaIndex (1,2,9),true,(372011/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[332, 3, 24, 364, 45, 31, 8],⟨areaIndex (1,7,9),true,(214213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[333, 36, 21, 16, 17, 351, 5],⟨areaIndex (2,8,9),true,(189223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[61, 38, 31, 20, 376, 14, 13],⟨areaIndex (1,2,7),true,(7279/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[61, 349, 355, 0, 34, 353, 342],⟨areaIndex (3,7,9),true,(100397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[62, 350, 356, 1, 11, 2],⟨areaIndex (7,8,9),true,(29583/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[332, 40, 27, 14, 19, 11],⟨areaIndex (2,3,8),true,(72317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[333, 41, 28, 15, 17, 356, 10],⟨areaIndex (2,8,9),true,(385979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[333, 342, 14, 29, 333],⟨areaIndex (1,4,8),false,(79301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[334, 343, 15, 30, 21, 332],⟨areaIndex (2,4,8),false,(315663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,3, true⟩,[66, 4, 8, 361, 339, 269, 359],⟨areaIndex (2,3,7),false,(51691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,8, false⟩,[67, 5, 9, 362, 2, 345],⟨areaIndex (4,7,8),false,(109857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 14, 360, 34, 385, 384, 383],⟨areaIndex (0,1,7),true,(104363/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(104363/1000000)⟩, ⟨areaIndex (4,7,8),false,(109857/1000000)⟩, ⟨areaIndex (2,3,7),false,(51691/125000)⟩,
   ⟨areaIndex (2,4,8),false,(315663/1000000)⟩, ⟨areaIndex (1,4,8),false,(79301/200000)⟩, ⟨areaIndex (2,8,9),true,(385979/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(72317/200000)⟩, ⟨areaIndex (7,8,9),true,(29583/250000)⟩, ⟨areaIndex (3,7,9),true,(100397/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(7279/25000)⟩, ⟨areaIndex (2,8,9),true,(189223/500000)⟩, ⟨areaIndex (1,7,9),true,(214213/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 47, 17, 6, 25, 22],⟨areaIndex (1,4,8),true,(340317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[337, 348, 6, 18, 27, 340, 44],⟨areaIndex (1,3,8),false,(388151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[338, 349, 7, 19, 25, 340],⟨areaIndex (1,8,9),false,(110177/250000)⟩⟩, .regular ⟨.polynomial 49,[41, 14, 17],⟨areaIndex (1,4,9),true,(850093/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[368, 15, 11],⟨areaIndex (1,8,9),true,(85109/200000)⟩⟩, .regular ⟨.polynomial 50,[2, 369, 12],⟨areaIndex (1,7,9),false,(3584/15625)⟩⟩,
   .regular ⟨.polynomial 50,[3, 370, 17],⟨areaIndex (7,8,9),false,(26699/200000)⟩⟩, .regular ⟨.polynomial 2,[24, 12, 354],⟨areaIndex (2,4,9),true,(761687/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[54, 355, 15],⟨areaIndex (4,7,9),true,(7701/25000)⟩⟩, .regular ⟨.polynomial 106,[7, 3, 52, 373, 4],⟨areaIndex (1,3,7),false,(35639/200000)⟩⟩,
   .regular ⟨.polynomial 107,[9, 21, 6, 374, 7],⟨areaIndex (1,4,7),true,(172403/500000)⟩⟩, .regular ⟨.polynomial 108,[372, 16, 3, 369, 14],⟨areaIndex (2,7,9),true,(338123/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(338123/1000000)⟩, ⟨areaIndex (1,4,7),true,(172403/500000)⟩, ⟨areaIndex (1,3,7),false,(35639/200000)⟩,
   ⟨areaIndex (4,7,9),true,(7701/25000)⟩, ⟨areaIndex (2,4,9),true,(761687/1000000)⟩, ⟨areaIndex (7,8,9),false,(26699/200000)⟩,
   ⟨areaIndex (1,7,9),false,(3584/15625)⟩, ⟨areaIndex (1,8,9),true,(85109/200000)⟩, ⟨areaIndex (1,4,9),true,(850093/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(110177/250000)⟩, ⟨areaIndex (1,3,8),false,(388151/1000000)⟩, ⟨areaIndex (1,4,8),true,(340317/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 109,[12, 20, 388, 23, 2],⟨areaIndex (0,7,9),true,(170597/1000000)⟩⟩, .regular ⟨.polynomial 110,[13, 4, 0, 2, 7],⟨areaIndex (0,4,7),true,(396601/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[26, 8, 14, 5, 3],⟨areaIndex (0,7,9),false,(183057/1000000)⟩⟩, .regular ⟨.polynomial 111,[15, 22, 2, 379, 9],⟨areaIndex (0,7,8),true,(123007/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[1, 18, 392, 4, 24],⟨areaIndex (0,2,7),false,(110197/250000)⟩⟩, .regular ⟨.polynomial 99,[3, 375, 1, 378, 18],⟨areaIndex (0,2,7),true,(109969/250000)⟩⟩,
   .regular ⟨.polynomial 99,[1, 19, 2, 379, 376],⟨areaIndex (0,4,7),false,(198839/500000)⟩⟩, .regular ⟨.polynomial 113,[1, 10, 6, 380, 0],⟨areaIndex (2,7,9),true,(380621/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[4, 0, 7, 378, 13],⟨areaIndex (0,2,7),true,(117391/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(117391/250000)⟩, ⟨areaIndex (2,7,9),true,(380621/1000000)⟩, ⟨areaIndex (0,4,7),false,(198839/500000)⟩,
   ⟨areaIndex (0,2,7),true,(109969/250000)⟩, ⟨areaIndex (0,2,7),false,(110197/250000)⟩, ⟨areaIndex (0,7,8),true,(123007/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(183057/1000000)⟩, ⟨areaIndex (0,4,7),true,(396601/1000000)⟩, ⟨areaIndex (0,7,9),true,(170597/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,2,7)) (low := (117391/250000))
    (high := (110197/250000)) hb30
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmppStage0
