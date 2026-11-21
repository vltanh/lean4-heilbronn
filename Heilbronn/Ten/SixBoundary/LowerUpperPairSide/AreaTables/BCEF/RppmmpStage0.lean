module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmpStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 2 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 8 0 4 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 0 1 3 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 2 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 9 0 2 3 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 1 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 4 1 3 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 1 7 8 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 8 1 2 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,4,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 1 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 7 1 2 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 45, 42],⟨areaIndex (3,4,7),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 1,[8, 42, 22],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 35, 23],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 36, 14],⟨areaIndex (1,8,9),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 36, 58, 41, 8],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 39, 42, 41, 7],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 37, 41, 39, 3],⟨areaIndex (1,4,7),true,(103327/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 27, 54, 37, 8],⟨areaIndex (0,3,9),true,(12571/125000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 31, 51, 44, 15],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩, .regular ⟨.polynomial 9,[63, 31, 56, 2, 12],⟨areaIndex (0,4,7),true,(56571/500000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 23, 0, 31, 9],⟨areaIndex (0,4,8),true,(28309/250000)⟩⟩, .regular ⟨.polynomial 11,[47, 24, 4, 32, 10],⟨areaIndex (1,4,8),true,(111859/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(111859/1000000)⟩, ⟨areaIndex (0,4,8),true,(28309/250000)⟩, ⟨areaIndex (0,4,7),true,(56571/500000)⟩,
   ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (0,3,9),true,(12571/125000)⟩, ⟨areaIndex (1,4,7),true,(103327/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩, ⟨areaIndex (1,8,9),false,(708341/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(708341/1000000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (3,4,7),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 67, 43, 62, 50, 57, 10],⟨areaIndex (1,2,7),true,(94317/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 68, 44, 60, 1, 58, 11],⟨areaIndex (1,4,7),true,(67127/500000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 6, 25, 64, 40, 58, 21],⟨areaIndex (2,8,9),true,(64623/500000)⟩⟩, .regular ⟨.polynomial 15,[60, 47, 31, 69, 7, 1, 18],⟨areaIndex (0,7,9),true,(98251/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 67, 0, 4, 56, 47, 12],⟨areaIndex (0,4,7),true,(143263/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 29, 62, 49, 69, 37, 23],⟨areaIndex (1,3,7),true,(131049/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 30, 63, 44, 67, 38, 24],⟨areaIndex (2,3,7),true,(58037/500000)⟩⟩, .regular ⟨.polynomial 19,[69, 30, 63, 45, 67, 39, 25],⟨areaIndex (2,3,8),true,(28701/200000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 33, 67, 51, 74, 37, 23],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩, .regular ⟨.polynomial 21,[28, 10, 42],⟨areaIndex (0,3,8),false,(80333/125000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 53, 46],⟨areaIndex (1,2,8),true,(280317/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 11, 44],⟨areaIndex (1,3,8),false,(344741/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(344741/500000)⟩, ⟨areaIndex (1,2,8),true,(280317/1000000)⟩, ⟨areaIndex (0,3,8),false,(80333/125000)⟩,
   ⟨areaIndex (0,7,8),true,(49433/500000)⟩, ⟨areaIndex (2,3,8),true,(28701/200000)⟩, ⟨areaIndex (2,3,7),true,(58037/500000)⟩,
   ⟨areaIndex (1,3,7),true,(131049/1000000)⟩, ⟨areaIndex (0,4,7),true,(143263/1000000)⟩, ⟨areaIndex (0,7,9),true,(98251/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(64623/500000)⟩, ⟨areaIndex (1,4,7),true,(67127/500000)⟩, ⟨areaIndex (1,2,7),true,(94317/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 55, 41],⟨areaIndex (1,3,8),true,(317049/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 27, 36],⟨areaIndex (1,8,9),false,(344741/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 53, 47],⟨areaIndex (2,3,4),true,(65901/200000)⟩⟩, .regular ⟨.polynomial 27,[54, 12, 38],⟨areaIndex (2,4,9),true,(157623/500000)⟩⟩,
   .regular ⟨.polynomial 28,[51],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,5),false,(134099/200000)⟩⟩,
   .regular ⟨.polynomial 29,[59],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[38, 53, 14, 76, 26, 65, 63],⟨areaIndex (1,7,9),true,(39941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[10, 49, 11, 77, 88, 26, 9],⟨areaIndex (1,2,7),true,(30341/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[11, 50, 12, 78, 76, 56, 47],⟨areaIndex (4,5,7),true,(121613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[37, 55, 22, 9, 87, 80, 77],⟨areaIndex (0,5,8),true,(116263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[38, 56, 23, 10, 72, 65, 7],⟨areaIndex (2,8,9),true,(171787/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(171787/1000000)⟩, ⟨areaIndex (0,5,8),true,(116263/1000000)⟩, ⟨areaIndex (4,5,7),true,(121613/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30341/250000)⟩, ⟨areaIndex (1,7,9),true,(39941/250000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(134099/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(157623/500000)⟩,
   ⟨areaIndex (2,3,4),true,(65901/200000)⟩, ⟨areaIndex (1,8,9),false,(344741/500000)⟩, ⟨areaIndex (1,3,8),true,(317049/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[12, 53, 67, 18, 89, 82, 1],⟨areaIndex (0,5,7),true,(122509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[11, 47, 5, 68, 91, 26, 77],⟨areaIndex (0,4,7),true,(46693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[7, 59, 65, 18, 88, 45],⟨areaIndex (0,3,8),false,(299333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 60, 66, 19, 44, 43],⟨areaIndex (1,2,8),false,(166371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 61, 67, 20, 34, 43],⟨areaIndex (1,3,8),false,(650573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 60, 66, 22, 97, 96, 94],⟨areaIndex (0,1,7),true,(50247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 8, 67, 70, 11, 42],⟨areaIndex (3,4,7),false,(602001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 56, 60, 64, 89, 86, 6],⟨areaIndex (0,5,8),true,(31573/250000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 57],⟨areaIndex (0,3,4),true,(174679/250000)⟩⟩, .regular ⟨.polynomial 0,[52, 90, 7],⟨areaIndex (3,4,7),false,(71141/125000)⟩⟩,
   .regular ⟨.polynomial 31,[91, 9, 65],⟨areaIndex (0,3,5),true,(308509/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 33, 75],⟨areaIndex (1,2,4),true,(174309/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(174309/500000)⟩, ⟨areaIndex (0,3,5),true,(308509/1000000)⟩, ⟨areaIndex (3,4,7),false,(71141/125000)⟩,
   ⟨areaIndex (0,3,4),true,(174679/250000)⟩, ⟨areaIndex (0,5,8),true,(31573/250000)⟩, ⟨areaIndex (3,4,7),false,(602001/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(50247/500000)⟩, ⟨areaIndex (1,3,8),false,(650573/1000000)⟩, ⟨areaIndex (1,2,8),false,(166371/250000)⟩,
   ⟨areaIndex (0,3,8),false,(299333/500000)⟩, ⟨areaIndex (0,4,7),true,(46693/250000)⟩, ⟨areaIndex (0,5,7),true,(122509/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[15, 79, 72],⟨areaIndex (1,2,8),true,(76841/250000)⟩⟩, .regular ⟨.polynomial 34,[80, 17, 59],⟨areaIndex (1,8,9),true,(86441/250000)⟩⟩,
   .regular ⟨.polynomial 35,[78, 75, 16],⟨areaIndex (2,4,5),true,(307613/1000000)⟩⟩, .regular ⟨.polynomial 36,[78, 15, 62],⟨areaIndex (2,4,9),true,(357787/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 86, 89, 88, 54],⟨areaIndex (1,2,3),true,(54209/500000)⟩⟩, .regular ⟨.polynomial 37,[0, 73, 89, 83, 22],⟨areaIndex (1,3,9),true,(103501/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 67, 16, 75, 8],⟨areaIndex (0,4,8),true,(28939/200000)⟩⟩, .regular ⟨.polynomial 11,[91, 68, 41, 76, 9],⟨areaIndex (1,4,8),true,(135343/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[69, 111, 87, 11, 0, 101, 17],⟨areaIndex (1,4,7),true,(153039/1000000)⟩⟩, .regular ⟨.polynomial 38,[39, 84, 88, 30, 32, 85, 61],⟨areaIndex (3,7,8),true,(93167/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[89, 6, 8, 86, 26, 85, 62],⟨areaIndex (7,8,9),true,(25859/250000)⟩⟩, .regular ⟨.polynomial 40,[11, 74, 7, 34, 96, 80, 61],⟨areaIndex (2,3,8),true,(4319/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(4319/25000)⟩, ⟨areaIndex (7,8,9),true,(25859/250000)⟩, ⟨areaIndex (3,7,8),true,(93167/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(153039/1000000)⟩, ⟨areaIndex (1,4,8),true,(135343/1000000)⟩, ⟨areaIndex (0,4,8),true,(28939/200000)⟩,
   ⟨areaIndex (1,3,9),true,(103501/1000000)⟩, ⟨areaIndex (1,2,3),true,(54209/500000)⟩, ⟨areaIndex (2,4,9),true,(357787/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(307613/1000000)⟩, ⟨areaIndex (1,8,9),true,(86441/250000)⟩, ⟨areaIndex (1,2,8),true,(76841/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[115, 72, 105, 92, 18, 80, 66],⟨areaIndex (1,3,7),true,(412/3125)⟩⟩, .regular ⟨.polynomial 20,[116, 74, 16, 92, 115, 3, 64],⟨areaIndex (0,7,8),true,(6211/62500)⟩⟩,
   .regular ⟨.polynomial 24,[1, 93, 4],⟨areaIndex (1,3,8),true,(318007/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 90, 84],⟨areaIndex (2,3,4),true,(8969/25000)⟩⟩,
   .regular ⟨.polynomial 41,[85, 6, 77],⟨areaIndex (3,4,7),true,(279167/1000000)⟩⟩, .regular ⟨.polynomial 42,[78, 76, 6],⟨areaIndex (4,7,9),true,(72359/250000)⟩⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 25] ⟨areaIndex (1,2,3),true,(111897/1000000)⟩, .regular ⟨.polynomial 29,[16],⟨areaIndex (2,3,4),false,(692387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[75, 3, 30, 113, 63, 14, 100],⟨areaIndex (1,7,9),true,(32607/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 11, 7, 114, 125, 2, 20],⟨areaIndex (1,2,7),true,(129437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[30, 94, 101, 0, 61, 19, 84],⟨areaIndex (4,5,7),true,(125473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[74, 92, 15, 8, 108, 101, 19],⟨areaIndex (2,8,9),true,(11697/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(11697/62500)⟩, ⟨areaIndex (4,5,7),true,(125473/1000000)⟩, ⟨areaIndex (1,2,7),true,(129437/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(32607/200000)⟩, ⟨areaIndex (2,3,4),false,(692387/1000000)⟩, ⟨areaIndex (1,2,3),true,(111897/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(72359/250000)⟩, ⟨areaIndex (3,4,7),true,(279167/1000000)⟩, ⟨areaIndex (2,3,4),true,(8969/25000)⟩,
   ⟨areaIndex (1,3,8),true,(318007/1000000)⟩, ⟨areaIndex (0,7,8),true,(6211/62500)⟩, ⟨areaIndex (1,3,7),true,(412/3125)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[31, 14, 103, 11, 126, 27, 17],⟨areaIndex (0,4,7),true,(198347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[32, 15, 104, 12, 126, 26, 29],⟨areaIndex (0,5,7),true,(130553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[6, 95, 101, 14, 124, 81],⟨areaIndex (0,3,8),false,(23533/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 96, 102, 15, 80, 79],⟨areaIndex (1,2,8),false,(165227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 97, 103, 16, 9, 79],⟨areaIndex (1,3,8),false,(31953/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 90, 19, 98, 30, 120, 3],⟨areaIndex (0,5,8),true,(8397/62500)⟩⟩,
   .regular ⟨.polynomial 30,[16, 91],⟨areaIndex (0,3,4),true,(349613/500000)⟩⟩, .regular ⟨.polynomial 0,[86, 124, 6],⟨areaIndex (3,4,7),false,(557553/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[125, 6, 99],⟨areaIndex (0,3,5),true,(316553/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 24, 109],⟨areaIndex (1,2,4),true,(93869/250000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 113, 106],⟨areaIndex (1,2,8),true,(315437/1000000)⟩⟩, .regular ⟨.polynomial 34,[114, 14, 24],⟨areaIndex (1,8,9),true,(359471/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(359471/1000000)⟩, ⟨areaIndex (1,2,8),true,(315437/1000000)⟩, ⟨areaIndex (1,2,4),true,(93869/250000)⟩,
   ⟨areaIndex (0,3,5),true,(316553/1000000)⟩, ⟨areaIndex (3,4,7),false,(557553/1000000)⟩, ⟨areaIndex (0,3,4),true,(349613/500000)⟩,
   ⟨areaIndex (0,5,8),true,(8397/62500)⟩, ⟨areaIndex (1,3,8),false,(31953/50000)⟩, ⟨areaIndex (1,2,8),false,(165227/250000)⟩,
   ⟨areaIndex (0,3,8),false,(23533/40000)⟩, ⟨areaIndex (0,5,7),true,(130553/1000000)⟩, ⟨areaIndex (0,4,7),true,(198347/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[112, 109, 13],⟨areaIndex (2,4,5),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 36,[112, 13, 96],⟨areaIndex (2,4,9),true,(11661/31250)⟩⟩,
   .regular ⟨.polynomial 5,[4, 32, 123, 122, 88],⟨areaIndex (1,2,3),true,(5781/50000)⟩⟩, .regular ⟨.polynomial 37,[0, 107, 123, 117, 19],⟨areaIndex (1,3,9),true,(54373/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 101, 15, 109, 8],⟨areaIndex (0,4,8),true,(29943/200000)⟩⟩, .regular ⟨.polynomial 44,[7, 110, 125, 116, 21],⟨areaIndex (1,4,8),true,(143649/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[103, 145, 121, 11, 0, 135, 15],⟨areaIndex (1,4,7),true,(157123/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 118, 122, 27, 28, 119, 95],⟨areaIndex (3,7,8),true,(96881/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[123, 6, 8, 120, 23, 119, 96],⟨areaIndex (7,8,9),true,(107311/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 108, 7, 30, 130, 114, 95],⟨areaIndex (2,3,8),true,(181399/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[149, 28, 139, 126, 52, 114, 100],⟨areaIndex (1,3,7),true,(2088/15625)⟩⟩, .regular ⟨.polynomial 20,[150, 108, 16, 126, 149, 3, 98],⟨areaIndex (0,7,8),true,(24967/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24967/250000)⟩, ⟨areaIndex (1,3,7),true,(2088/15625)⟩, ⟨areaIndex (2,3,8),true,(181399/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(107311/1000000)⟩, ⟨areaIndex (3,7,8),true,(96881/1000000)⟩, ⟨areaIndex (1,4,7),true,(157123/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(143649/1000000)⟩, ⟨areaIndex (0,4,8),true,(29943/200000)⟩, ⟨areaIndex (1,3,9),true,(54373/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5781/50000)⟩, ⟨areaIndex (2,4,9),true,(11661/31250)⟩, ⟨areaIndex (2,4,5),true,(311473/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[1, 127, 4],⟨areaIndex (1,3,8),true,(323513/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 124, 118],⟨areaIndex (2,3,4),true,(367399/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[119, 6, 111],⟨areaIndex (3,4,7),true,(282881/1000000)⟩⟩, .regular ⟨.polynomial 42,[112, 110, 6],⟨areaIndex (4,7,9),true,(293311/1000000)⟩⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 23] ⟨areaIndex (1,2,3),true,(59193/500000)⟩, .regular ⟨.polynomial 29,[16],⟨areaIndex (2,3,4),false,(688527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[109, 3, 29, 147, 97, 14, 134],⟨areaIndex (1,7,9),true,(32873/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[28, 11, 7, 148, 159, 2, 20],⟨areaIndex (1,2,7),true,(132471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[28, 128, 135, 0, 95, 19, 118],⟨areaIndex (4,5,7),true,(126241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[108, 126, 15, 8, 142, 135, 19],⟨areaIndex (2,8,9),true,(9717/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[29, 14, 137, 11, 160, 27, 17],⟨areaIndex (0,4,7),true,(161/800)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[30, 15, 138, 12, 160, 26, 29],⟨areaIndex (0,5,7),true,(134179/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(134179/1000000)⟩, ⟨areaIndex (0,4,7),true,(161/800)⟩, ⟨areaIndex (2,8,9),true,(9717/50000)⟩,
   ⟨areaIndex (4,5,7),true,(126241/1000000)⟩, ⟨areaIndex (1,2,7),true,(132471/1000000)⟩, ⟨areaIndex (1,7,9),true,(32873/200000)⟩,
   ⟨areaIndex (2,3,4),false,(688527/1000000)⟩, ⟨areaIndex (1,2,3),true,(59193/500000)⟩, ⟨areaIndex (4,7,9),true,(293311/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(282881/1000000)⟩, ⟨areaIndex (2,3,4),true,(367399/1000000)⟩, ⟨areaIndex (1,3,8),true,(323513/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[6, 129, 135, 14, 158, 115],⟨areaIndex (0,3,8),false,(36679/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 130, 136, 15, 114, 113],⟨areaIndex (1,2,8),false,(660261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 131, 137, 16, 9, 113],⟨areaIndex (1,3,8),false,(39797/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 124, 19, 132, 30, 154, 3],⟨areaIndex (0,5,8),true,(137157/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 125],⟨areaIndex (0,3,4),true,(349859/500000)⟩⟩, .regular ⟨.polynomial 0,[120, 158, 6],⟨areaIndex (3,4,7),false,(11093/20000)⟩⟩,
   .regular ⟨.polynomial 31,[159, 6, 133],⟨areaIndex (0,3,5),true,(320179/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 24, 143],⟨areaIndex (1,2,4),true,(191297/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 147, 140],⟨areaIndex (1,2,8),true,(318471/1000000)⟩⟩, .regular ⟨.polynomial 34,[148, 14, 24],⟨areaIndex (1,8,9),true,(91169/250000)⟩⟩,
   .regular ⟨.polynomial 35,[146, 143, 13],⟨areaIndex (2,4,5),true,(312241/1000000)⟩⟩, .regular ⟨.polynomial 36,[146, 13, 130],⟨areaIndex (2,4,9),true,(19017/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(19017/50000)⟩, ⟨areaIndex (2,4,5),true,(312241/1000000)⟩, ⟨areaIndex (1,8,9),true,(91169/250000)⟩,
   ⟨areaIndex (1,2,8),true,(318471/1000000)⟩, ⟨areaIndex (1,2,4),true,(191297/500000)⟩, ⟨areaIndex (0,3,5),true,(320179/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(11093/20000)⟩, ⟨areaIndex (0,3,4),true,(349859/500000)⟩, ⟨areaIndex (0,5,8),true,(137157/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(39797/62500)⟩, ⟨areaIndex (1,2,8),false,(660261/1000000)⟩, ⟨areaIndex (0,3,8),false,(36679/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[4, 32, 157, 156, 122],⟨areaIndex (1,2,3),true,(3709/31250)⟩⟩, .regular ⟨.polynomial 7,[171, 141, 8, 151, 19],⟨areaIndex (0,3,9),true,(15903/125000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 142, 158, 152, 20],⟨areaIndex (1,3,9),true,(10977/100000)⟩⟩, .regular ⟨.polynomial 10,[10, 136, 16, 144, 9],⟨areaIndex (0,4,8),true,(37767/250000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 145, 160, 151, 22],⟨areaIndex (1,4,8),true,(18177/125000)⟩⟩, .regular ⟨.polynomial 13,[138, 180, 156, 12, 0, 170, 16],⟨areaIndex (1,4,7),true,(9867/62500)⟩⟩,
   .regular ⟨.polynomial 38,[31, 153, 157, 28, 29, 154, 130],⟨areaIndex (3,7,8),true,(98791/1000000)⟩⟩, .regular ⟨.polynomial 39,[158, 7, 9, 155, 24, 154, 131],⟨areaIndex (7,8,9),true,(21791/200000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 143, 8, 31, 165, 149, 130],⟨areaIndex (2,3,8),true,(187037/1000000)⟩⟩, .regular ⟨.polynomial 17,[184, 29, 174, 161, 87, 149, 135],⟨areaIndex (1,3,7),true,(134297/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[185, 143, 17, 161, 184, 3, 133],⟨areaIndex (0,7,8),true,(20029/200000)⟩⟩, .regular ⟨.polynomial 24,[1, 162, 4],⟨areaIndex (1,3,8),true,(40761/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(40761/125000)⟩, ⟨areaIndex (0,7,8),true,(20029/200000)⟩, ⟨areaIndex (1,3,7),true,(134297/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(187037/1000000)⟩, ⟨areaIndex (7,8,9),true,(21791/200000)⟩, ⟨areaIndex (3,7,8),true,(98791/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(9867/62500)⟩, ⟨areaIndex (1,4,8),true,(18177/125000)⟩, ⟨areaIndex (0,4,8),true,(37767/250000)⟩,
   ⟨areaIndex (1,3,9),true,(10977/100000)⟩, ⟨areaIndex (0,3,9),true,(15903/125000)⟩, ⟨areaIndex (1,2,3),true,(3709/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[163, 29, 4],⟨areaIndex (1,8,9),true,(4579/12500)⟩⟩, .regular ⟨.polynomial 26,[4, 160, 154],⟨areaIndex (2,3,4),true,(373037/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[155, 7, 147],⟨areaIndex (3,4,7),true,(284791/1000000)⟩⟩, .regular ⟨.polynomial 42,[148, 146, 7],⟨areaIndex (4,7,9),true,(58991/200000)⟩⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 25] ⟨areaIndex (1,2,3),true,(120243/1000000)⟩, .regular ⟨.polynomial 29,[18],⟨areaIndex (2,3,4),false,(687759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[145, 3, 31, 183, 133, 15, 170],⟨areaIndex (1,7,9),true,(41163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[146, 4, 32, 184, 145, 159],⟨areaIndex (4,7,9),false,(276523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[31, 13, 9, 185, 196, 3, 23],⟨areaIndex (1,2,7),true,(133379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 165, 172, 0, 132, 22, 155],⟨areaIndex (4,5,7),true,(126381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[145, 163, 17, 10, 179, 172, 22],⟨areaIndex (2,8,9),true,(197767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[32, 16, 174, 13, 197, 30, 19],⟨areaIndex (0,4,7),true,(101/500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(101/500)⟩, ⟨areaIndex (2,8,9),true,(197767/1000000)⟩, ⟨areaIndex (4,5,7),true,(126381/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(133379/1000000)⟩, ⟨areaIndex (4,7,9),false,(276523/500000)⟩, ⟨areaIndex (1,7,9),true,(41163/250000)⟩,
   ⟨areaIndex (2,3,4),false,(687759/1000000)⟩, ⟨areaIndex (1,2,3),true,(120243/1000000)⟩, ⟨areaIndex (4,7,9),true,(58991/200000)⟩,
   ⟨areaIndex (3,4,7),true,(284791/1000000)⟩, ⟨areaIndex (2,3,4),true,(373037/1000000)⟩, ⟨areaIndex (1,8,9),true,(4579/12500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[33, 17, 175, 14, 197, 29, 32],⟨areaIndex (0,5,7),true,(135493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[147, 156, 12, 20, 200, 152, 23],⟨areaIndex (0,3,8),false,(2931/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 167, 173, 17, 151, 150],⟨areaIndex (1,2,8),false,(165033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 168, 174, 18, 10, 150],⟨areaIndex (1,3,8),false,(636213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[34, 161, 21, 169, 33, 191, 3],⟨areaIndex (0,5,8),true,(17277/125000)⟩⟩, .regular ⟨.polynomial 30,[18, 162],⟨areaIndex (0,3,4),true,(139999/200000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 163],⟨areaIndex (0,4,9),true,(139999/200000)⟩⟩, .regular ⟨.polynomial 0,[158, 196, 7],⟨areaIndex (3,4,7),false,(5539/10000)⟩⟩,
   .regular ⟨.polynomial 31,[197, 7, 171],⟨areaIndex (0,3,5),true,(321493/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 27, 181],⟨areaIndex (1,2,4),true,(384251/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 185, 178],⟨areaIndex (1,2,8),true,(319379/1000000)⟩⟩, .regular ⟨.polynomial 34,[186, 16, 27],⟨areaIndex (1,8,9),true,(366607/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(366607/1000000)⟩, ⟨areaIndex (1,2,8),true,(319379/1000000)⟩, ⟨areaIndex (1,2,4),true,(384251/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(321493/1000000)⟩, ⟨areaIndex (3,4,7),false,(5539/10000)⟩, ⟨areaIndex (0,4,9),true,(139999/200000)⟩,
   ⟨areaIndex (0,3,4),true,(139999/200000)⟩, ⟨areaIndex (0,5,8),true,(17277/125000)⟩, ⟨areaIndex (1,3,8),false,(636213/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(165033/250000)⟩, ⟨areaIndex (0,3,8),false,(2931/5000)⟩, ⟨areaIndex (0,5,7),true,(135493/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[184, 181, 14],⟨areaIndex (2,4,5),true,(312381/1000000)⟩⟩, .regular ⟨.polynomial 36,[184, 14, 168],⟨areaIndex (2,4,9),true,(383767/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[208, 178, 8, 188, 20],⟨areaIndex (0,3,9),true,(31851/250000)⟩⟩, .regular ⟨.polynomial 37,[22, 179, 195, 189, 21],⟨areaIndex (1,3,9),true,(110103/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 171, 9, 173, 20],⟨areaIndex (0,4,8),true,(151679/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 182, 197, 188, 23],⟨areaIndex (1,4,8),true,(145803/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[175, 217, 193, 12, 0, 207, 16],⟨areaIndex (1,4,7),true,(39539/250000)⟩⟩, .regular ⟨.polynomial 38,[33, 190, 194, 29, 31, 191, 167],⟨areaIndex (3,7,8),true,(49927/500000)⟩⟩,
   .regular ⟨.polynomial 39,[195, 6, 8, 192, 25, 191, 168],⟨areaIndex (7,8,9),true,(1713/15625)⟩⟩, .regular ⟨.polynomial 40,[11, 180, 7, 33, 202, 186, 167],⟨areaIndex (2,3,8),true,(94777/500000)⟩⟩,
   .regular ⟨.polynomial 17,[221, 30, 211, 198, 124, 186, 172],⟨areaIndex (1,3,7),true,(134579/1000000)⟩⟩, .regular ⟨.polynomial 20,[222, 180, 17, 198, 221, 3, 170],⟨areaIndex (0,7,8),true,(100299/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(100299/1000000)⟩, ⟨areaIndex (1,3,7),true,(134579/1000000)⟩, ⟨areaIndex (2,3,8),true,(94777/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1713/15625)⟩, ⟨areaIndex (3,7,8),true,(49927/500000)⟩, ⟨areaIndex (1,4,7),true,(39539/250000)⟩,
   ⟨areaIndex (1,4,8),true,(145803/1000000)⟩, ⟨areaIndex (0,4,8),true,(151679/1000000)⟩, ⟨areaIndex (1,3,9),true,(110103/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(31851/250000)⟩, ⟨areaIndex (2,4,9),true,(383767/1000000)⟩, ⟨areaIndex (2,4,5),true,(312381/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[1, 199, 4],⟨areaIndex (1,3,8),true,(327433/1000000)⟩⟩, .regular ⟨.polynomial 45,[200, 30, 4],⟨areaIndex (1,8,9),true,(91821/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 197, 191],⟨areaIndex (2,3,4),true,(187777/500000)⟩⟩, .regular ⟨.polynomial 41,[192, 7, 184],⟨areaIndex (3,4,7),true,(142927/500000)⟩⟩,
   .regular ⟨.polynomial 42,[185, 183, 7],⟨areaIndex (4,7,9),true,(18477/62500)⟩⟩, .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 25] ⟨areaIndex (1,2,3),true,(60377/500000)⟩,
   .regular ⟨.polynomial 29,[17],⟨areaIndex (2,3,4),false,(687619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[182, 3, 31, 220, 170, 15, 207],⟨areaIndex (1,7,9),true,(20593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[183, 4, 32, 221, 182, 196],⟨areaIndex (4,7,9),false,(276093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[31, 13, 9, 222, 233, 3, 22],⟨areaIndex (1,2,7),true,(133663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 202, 209, 0, 169, 21, 192],⟨areaIndex (4,5,7),true,(15801/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[182, 200, 17, 10, 216, 209, 21],⟨areaIndex (2,8,9),true,(99727/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(99727/500000)⟩, ⟨areaIndex (4,5,7),true,(15801/125000)⟩, ⟨areaIndex (1,2,7),true,(133663/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(276093/500000)⟩, ⟨areaIndex (1,7,9),true,(20593/125000)⟩, ⟨areaIndex (2,3,4),false,(687619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(60377/500000)⟩, ⟨areaIndex (4,7,9),true,(18477/62500)⟩, ⟨areaIndex (3,4,7),true,(142927/500000)⟩,
   ⟨areaIndex (2,3,4),true,(187777/500000)⟩, ⟨areaIndex (1,8,9),true,(91821/250000)⟩, ⟨areaIndex (1,3,8),true,(327433/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[32, 16, 211, 13, 234, 30, 19],⟨areaIndex (0,4,7),true,(6321/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[33, 17, 212, 14, 234, 28, 32],⟨areaIndex (0,5,7),true,(27193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[184, 193, 12, 20, 237, 189, 23],⟨areaIndex (0,3,8),false,(146437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 204, 210, 17, 188, 187],⟨areaIndex (1,2,8),false,(165027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 205, 211, 18, 10, 187],⟨areaIndex (1,3,8),false,(159023/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 198, 21, 206, 32, 228, 3],⟨areaIndex (0,5,8),true,(138577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 199],⟨areaIndex (0,3,4),true,(700149/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 200],⟨areaIndex (0,4,9),true,(700149/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[195, 233, 7],⟨areaIndex (3,4,7),false,(138407/250000)⟩⟩, .regular ⟨.polynomial 31,[234, 7, 208],⟨areaIndex (0,3,5),true,(64393/200000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 27, 218],⟨areaIndex (1,2,4),true,(384819/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 222, 215],⟨areaIndex (1,2,8),true,(319663/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(319663/1000000)⟩, ⟨areaIndex (1,2,4),true,(384819/1000000)⟩, ⟨areaIndex (0,3,5),true,(64393/200000)⟩,
   ⟨areaIndex (3,4,7),false,(138407/250000)⟩, ⟨areaIndex (0,4,9),true,(700149/1000000)⟩, ⟨areaIndex (0,3,4),true,(700149/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(138577/1000000)⟩, ⟨areaIndex (1,3,8),false,(159023/250000)⟩, ⟨areaIndex (1,2,8),false,(165027/250000)⟩,
   ⟨areaIndex (0,3,8),false,(146437/250000)⟩, ⟨areaIndex (0,5,7),true,(27193/200000)⟩, ⟨areaIndex (0,4,7),true,(6321/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[223, 16, 27],⟨areaIndex (1,8,9),true,(22961/62500)⟩⟩, .regular ⟨.polynomial 35,[221, 218, 14],⟨areaIndex (2,4,5),true,(39051/125000)⟩⟩,
   .regular ⟨.polynomial 36,[221, 14, 205],⟨areaIndex (2,4,9),true,(192727/500000)⟩⟩, .regular ⟨.polynomial 7,[245, 215, 8, 225, 20],⟨areaIndex (0,3,9),true,(127451/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 216, 232, 226, 21],⟨areaIndex (1,3,9),true,(55097/500000)⟩⟩, .regular ⟨.polynomial 47,[16, 208, 9, 210, 20],⟨areaIndex (0,4,8),true,(151987/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 219, 234, 225, 23],⟨areaIndex (1,4,8),true,(145909/1000000)⟩⟩, .regular ⟨.polynomial 13,[212, 254, 230, 12, 0, 244, 16],⟨areaIndex (1,4,7),true,(1979/12500)⟩⟩,
   .regular ⟨.polynomial 38,[33, 227, 231, 29, 31, 228, 204],⟨areaIndex (3,7,8),true,(100351/1000000)⟩⟩, .regular ⟨.polynomial 39,[232, 6, 8, 229, 25, 228, 205],⟨areaIndex (7,8,9),true,(109937/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 217, 7, 33, 239, 223, 204],⟨areaIndex (2,3,8),true,(23851/125000)⟩⟩, .regular ⟨.polynomial 17,[258, 30, 248, 235, 161, 223, 209],⟨areaIndex (1,3,7),true,(16837/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(16837/125000)⟩, ⟨areaIndex (2,3,8),true,(23851/125000)⟩, ⟨areaIndex (7,8,9),true,(109937/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(100351/1000000)⟩, ⟨areaIndex (1,4,7),true,(1979/12500)⟩, ⟨areaIndex (1,4,8),true,(145909/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(151987/1000000)⟩, ⟨areaIndex (1,3,9),true,(55097/500000)⟩, ⟨areaIndex (0,3,9),true,(127451/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(192727/500000)⟩, ⟨areaIndex (2,4,5),true,(39051/125000)⟩, ⟨areaIndex (1,8,9),true,(22961/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[259, 217, 17, 235, 258, 3, 207],⟨areaIndex (0,7,8),true,(50187/500000)⟩⟩, .regular ⟨.polynomial 24,[1, 236, 4],⟨areaIndex (1,3,8),true,(328047/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[237, 30, 4],⟨areaIndex (1,8,9),true,(367681/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 234, 228],⟨areaIndex (2,3,4),true,(47101/125000)⟩⟩,
   .regular ⟨.polynomial 41,[229, 7, 221],⟨areaIndex (3,4,7),true,(286351/1000000)⟩⟩, .regular ⟨.polynomial 42,[222, 220, 7],⟨areaIndex (4,7,9),true,(295937/1000000)⟩⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 25] ⟨areaIndex (1,2,3),true,(120899/1000000)⟩, .regular ⟨.polynomial 29,[17],⟨areaIndex (2,3,4),false,(85949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[219, 3, 31, 257, 207, 15, 244],⟨areaIndex (1,7,9),true,(16477/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[220, 4, 32, 258, 219, 233],⟨areaIndex (4,7,9),false,(883/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[31, 13, 9, 259, 270, 3, 22],⟨areaIndex (1,2,7),true,(16721/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 239, 246, 0, 206, 21, 229],⟨areaIndex (4,5,7),true,(126413/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(126413/1000000)⟩, ⟨areaIndex (1,2,7),true,(16721/125000)⟩, ⟨areaIndex (4,7,9),false,(883/1600)⟩,
   ⟨areaIndex (1,7,9),true,(16477/100000)⟩, ⟨areaIndex (2,3,4),false,(85949/125000)⟩, ⟨areaIndex (1,2,3),true,(120899/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(295937/1000000)⟩, ⟨areaIndex (3,4,7),true,(286351/1000000)⟩, ⟨areaIndex (2,3,4),true,(47101/125000)⟩,
   ⟨areaIndex (1,8,9),true,(367681/1000000)⟩, ⟨areaIndex (1,3,8),true,(328047/1000000)⟩, ⟨areaIndex (0,7,8),true,(50187/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[219, 237, 17, 10, 253, 246, 21],⟨areaIndex (2,8,9),true,(200273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[32, 16, 248, 13, 271, 30, 19],⟨areaIndex (0,4,7),true,(101193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[33, 17, 249, 14, 271, 28, 32],⟨areaIndex (0,5,7),true,(136127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[221, 230, 12, 20, 274, 226, 23],⟨areaIndex (0,3,8),false,(937/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 241, 247, 17, 225, 224],⟨areaIndex (1,2,8),false,(82513/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 242, 248, 18, 10, 224],⟨areaIndex (1,3,8),false,(318031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 235, 21, 243, 32, 265, 3],⟨areaIndex (0,5,8),true,(69353/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 236],⟨areaIndex (0,3,4),true,(10941/15625)⟩⟩,
   .regular ⟨.polynomial 46,[19, 237],⟨areaIndex (0,4,9),true,(10941/15625)⟩⟩, .regular ⟨.polynomial 0,[232, 270, 7],⟨areaIndex (3,4,7),false,(276757/500000)⟩⟩,
   .regular ⟨.polynomial 31,[271, 7, 245],⟨areaIndex (0,3,5),true,(322127/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 27, 255],⟨areaIndex (1,2,4),true,(6017/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(6017/15625)⟩, ⟨areaIndex (0,3,5),true,(322127/1000000)⟩, ⟨areaIndex (3,4,7),false,(276757/500000)⟩,
   ⟨areaIndex (0,4,9),true,(10941/15625)⟩, ⟨areaIndex (0,3,4),true,(10941/15625)⟩, ⟨areaIndex (0,5,8),true,(69353/500000)⟩,
   ⟨areaIndex (1,3,8),false,(318031/500000)⟩, ⟨areaIndex (1,2,8),false,(82513/125000)⟩, ⟨areaIndex (0,3,8),false,(937/1600)⟩,
   ⟨areaIndex (0,5,7),true,(136127/1000000)⟩, ⟨areaIndex (0,4,7),true,(101193/500000)⟩, ⟨areaIndex (2,8,9),true,(200273/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[13, 259, 252],⟨areaIndex (1,2,8),true,(39971/125000)⟩⟩, .regular ⟨.polynomial 34,[260, 16, 27],⟨areaIndex (1,8,9),true,(367707/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[258, 255, 14],⟨areaIndex (2,4,5),true,(312413/1000000)⟩⟩, .regular ⟨.polynomial 36,[258, 14, 242],⟨areaIndex (2,4,9),true,(386273/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[282, 252, 8, 262, 20],⟨areaIndex (0,3,9),true,(63733/500000)⟩⟩, .regular ⟨.polynomial 37,[22, 253, 269, 263, 21],⟨areaIndex (1,3,9),true,(55109/500000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 245, 9, 247, 20],⟨areaIndex (0,4,8),true,(19013/125000)⟩⟩, .regular ⟨.polynomial 44,[7, 256, 271, 262, 23],⟨areaIndex (1,4,8),true,(145951/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[249, 291, 267, 12, 0, 281, 16],⟨areaIndex (1,4,7),true,(158371/1000000)⟩⟩, .regular ⟨.polynomial 48,[257, 195, 269, 282, 3, 19, 240],⟨areaIndex (0,7,9),true,(107559/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 265, 269, 30, 32, 266, 242],⟨areaIndex (3,7,8),true,(100589/1000000)⟩⟩, .regular ⟨.polynomial 39,[270, 7, 9, 267, 26, 266, 243],⟨areaIndex (7,8,9),true,(55039/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(55039/500000)⟩, ⟨areaIndex (3,7,8),true,(100589/1000000)⟩, ⟨areaIndex (0,7,9),true,(107559/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(158371/1000000)⟩, ⟨areaIndex (1,4,8),true,(145951/1000000)⟩, ⟨areaIndex (0,4,8),true,(19013/125000)⟩,
   ⟨areaIndex (1,3,9),true,(55109/500000)⟩, ⟨areaIndex (0,3,9),true,(63733/500000)⟩, ⟨areaIndex (2,4,9),true,(386273/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(312413/1000000)⟩, ⟨areaIndex (1,8,9),true,(367707/1000000)⟩, ⟨areaIndex (1,2,8),true,(39971/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[12, 255, 8, 34, 277, 261, 242],⟨areaIndex (2,3,8),true,(191401/1000000)⟩⟩, .regular ⟨.polynomial 17,[296, 31, 286, 273, 199, 261, 247],⟨areaIndex (1,3,7),true,(33687/250000)⟩⟩,
   .regular ⟨.polynomial 20,[297, 255, 18, 273, 296, 3, 245],⟨areaIndex (0,7,8),true,(10041/100000)⟩⟩, .regular ⟨.polynomial 24,[1, 274, 4],⟨areaIndex (1,3,8),true,(328337/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[275, 31, 4],⟨areaIndex (1,8,9),true,(45981/125000)⟩⟩, .regular ⟨.polynomial 26,[4, 272, 266],⟨areaIndex (2,3,4),true,(377401/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[267, 7, 259],⟨areaIndex (3,4,7),true,(286589/1000000)⟩⟩, .regular ⟨.polynomial 42,[260, 258, 7],⟨areaIndex (4,7,9),true,(148039/500000)⟩⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 26] ⟨areaIndex (1,2,3),true,(30237/250000)⟩, .regular ⟨.polynomial 29,[18],⟨areaIndex (2,3,4),false,(687587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[257, 3, 32, 295, 245, 16, 282],⟨areaIndex (1,7,9),true,(82389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[31, 12, 8, 296, 307, 2, 22],⟨areaIndex (1,2,7),true,(133803/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(133803/1000000)⟩, ⟨areaIndex (1,7,9),true,(82389/500000)⟩, ⟨areaIndex (2,3,4),false,(687587/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(30237/250000)⟩, ⟨areaIndex (4,7,9),true,(148039/500000)⟩, ⟨areaIndex (3,4,7),true,(286589/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(377401/1000000)⟩, ⟨areaIndex (1,8,9),true,(45981/125000)⟩, ⟨areaIndex (1,3,8),true,(328337/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(10041/100000)⟩, ⟨areaIndex (1,3,7),true,(33687/250000)⟩, ⟨areaIndex (2,3,8),true,(191401/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 276, 283, 0, 243, 21, 266],⟨areaIndex (4,5,7),true,(63207/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[256, 274, 17, 9, 290, 283, 21],⟨areaIndex (2,8,9),true,(50167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[32, 15, 285, 12, 308, 30, 19],⟨areaIndex (0,4,7),true,(20243/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[33, 16, 286, 13, 308, 28, 32],⟨areaIndex (0,5,7),true,(136183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[258, 267, 11, 20, 312, 265, 264],⟨areaIndex (0,2,8),false,(149967/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[259, 268, 12, 21, 312, 264, 24],⟨areaIndex (0,3,8),false,(73197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 279, 285, 17, 9, 261],⟨areaIndex (1,3,8),false,(636053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 272, 20, 280, 32, 302, 3],⟨areaIndex (0,5,8),true,(2168/15625)⟩⟩,
   .regular ⟨.polynomial 30,[17, 273],⟨areaIndex (0,3,4),true,(35013/50000)⟩⟩, .regular ⟨.polynomial 0,[268, 306, 6],⟨areaIndex (3,4,7),false,(55347/100000)⟩⟩,
   .regular ⟨.polynomial 31,[307, 6, 281],⟨areaIndex (0,3,5),true,(322183/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 26, 291],⟨areaIndex (1,2,4),true,(192587/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(192587/500000)⟩, ⟨areaIndex (0,3,5),true,(322183/1000000)⟩, ⟨areaIndex (3,4,7),false,(55347/100000)⟩,
   ⟨areaIndex (0,3,4),true,(35013/50000)⟩, ⟨areaIndex (0,5,8),true,(2168/15625)⟩, ⟨areaIndex (1,3,8),false,(636053/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(73197/125000)⟩, ⟨areaIndex (0,2,8),false,(149967/200000)⟩, ⟨areaIndex (0,5,7),true,(136183/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(20243/100000)⟩, ⟨areaIndex (2,8,9),true,(50167/250000)⟩, ⟨areaIndex (4,5,7),true,(63207/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[12, 295, 288],⟨areaIndex (1,2,8),true,(319803/1000000)⟩⟩, .regular ⟨.polynomial 34,[296, 14, 25],⟨areaIndex (1,8,9),true,(22991/62500)⟩⟩,
   .regular ⟨.polynomial 35,[294, 291, 13],⟨areaIndex (2,4,5),true,(156207/500000)⟩⟩, .regular ⟨.polynomial 36,[294, 13, 278],⟨areaIndex (2,4,9),true,(96667/250000)⟩⟩,
   .regular ⟨.polynomial 7,[318, 288, 7, 298, 18],⟨areaIndex (0,3,9),true,(127471/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 289, 305, 299, 19],⟨areaIndex (1,3,9),true,(55113/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 291, 306, 297, 20],⟨areaIndex (1,4,8),true,(36491/250000)⟩⟩, .regular ⟨.polynomial 13,[284, 326, 302, 10, 0, 316, 13],⟨areaIndex (1,4,7),true,(19799/125000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 34, 4, 230, 309, 17, 274],⟨areaIndex (0,2,7),true,(55411/500000)⟩⟩, .regular ⟨.polynomial 38,[31, 300, 304, 27, 29, 301, 277],⟨areaIndex (3,7,8),true,(100701/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[305, 6, 8, 302, 23, 301, 278],⟨areaIndex (7,8,9),true,(1721/15625)⟩⟩, .regular ⟨.polynomial 40,[11, 290, 7, 31, 312, 296, 277],⟨areaIndex (2,3,8),true,(599/3125)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(599/3125)⟩, ⟨areaIndex (7,8,9),true,(1721/15625)⟩, ⟨areaIndex (3,7,8),true,(100701/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(55411/500000)⟩, ⟨areaIndex (1,4,7),true,(19799/125000)⟩, ⟨areaIndex (1,4,8),true,(36491/250000)⟩,
   ⟨areaIndex (1,3,9),true,(55113/500000)⟩, ⟨areaIndex (0,3,9),true,(127471/1000000)⟩, ⟨areaIndex (2,4,9),true,(96667/250000)⟩,
   ⟨areaIndex (2,4,5),true,(156207/500000)⟩, ⟨areaIndex (1,8,9),true,(22991/62500)⟩, ⟨areaIndex (1,2,8),true,(319803/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[331, 28, 321, 308, 234, 296, 282],⟨areaIndex (1,3,7),true,(33693/250000)⟩⟩, .regular ⟨.polynomial 20,[332, 290, 16, 308, 331, 3, 280],⟨areaIndex (0,7,8),true,(100427/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 309, 4],⟨areaIndex (1,3,8),true,(328473/1000000)⟩⟩, .regular ⟨.polynomial 45,[310, 28, 4],⟨areaIndex (1,8,9),true,(183961/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 307, 301],⟨areaIndex (2,3,4),true,(4721/12500)⟩⟩, .regular ⟨.polynomial 41,[302, 7, 294],⟨areaIndex (3,4,7),true,(286701/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[295, 293, 7],⟨areaIndex (4,7,9),true,(18509/62500)⟩⟩, .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 24] ⟨areaIndex (1,2,3),true,(30241/250000)⟩,
   .regular ⟨.polynomial 29,[17],⟨areaIndex (2,3,4),false,(343793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 309, 7, 12, 16, 315, 300],⟨areaIndex (3,7,9),true,(3891/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[293, 4, 31, 331, 281, 16, 318],⟨areaIndex (1,7,9),true,(8239/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[29, 13, 9, 332, 343, 3, 22],⟨areaIndex (1,2,7),true,(16727/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(16727/125000)⟩, ⟨areaIndex (1,7,9),true,(8239/50000)⟩, ⟨areaIndex (3,7,9),true,(3891/40000)⟩,
   ⟨areaIndex (2,3,4),false,(343793/500000)⟩, ⟨areaIndex (1,2,3),true,(30241/250000)⟩, ⟨areaIndex (4,7,9),true,(18509/62500)⟩,
   ⟨areaIndex (3,4,7),true,(286701/1000000)⟩, ⟨areaIndex (2,3,4),true,(4721/12500)⟩, ⟨areaIndex (1,8,9),true,(183961/500000)⟩,
   ⟨areaIndex (1,3,8),true,(328473/1000000)⟩, ⟨areaIndex (0,7,8),true,(100427/1000000)⟩, ⟨areaIndex (1,3,7),true,(33693/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[291, 309, 17, 9, 325, 318, 20],⟨areaIndex (2,8,9),true,(100429/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[30, 15, 320, 12, 342, 26, 29],⟨areaIndex (0,5,7),true,(34051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[292, 301, 10, 19, 345, 297, 21],⟨areaIndex (0,3,8),false,(585561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[6, 312, 318, 15, 7, 294],⟨areaIndex (1,3,8),false,(636051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 305, 18, 313, 29, 335, 2],⟨areaIndex (0,5,8),true,(138769/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 306],⟨areaIndex (0,3,4),true,(700277/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[339, 4, 313],⟨areaIndex (0,3,5),true,(80551/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 23, 323],⟨areaIndex (1,2,4),true,(48151/125000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 327, 320],⟨areaIndex (1,2,8),true,(39977/125000)⟩⟩, .regular ⟨.polynomial 34,[328, 10, 22],⟨areaIndex (1,8,9),true,(91981/250000)⟩⟩,
   .regular ⟨.polynomial 36,[325, 9, 309],⟨areaIndex (2,4,9),true,(193429/500000)⟩⟩, .regular ⟨.polynomial 7,[349, 319, 5, 329, 14],⟨areaIndex (0,3,9),true,(63737/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(63737/500000)⟩, ⟨areaIndex (2,4,9),true,(193429/500000)⟩, ⟨areaIndex (1,8,9),true,(91981/250000)⟩,
   ⟨areaIndex (1,2,8),true,(39977/125000)⟩, ⟨areaIndex (1,2,4),true,(48151/125000)⟩, ⟨areaIndex (0,3,5),true,(80551/250000)⟩,
   ⟨areaIndex (0,3,4),true,(700277/1000000)⟩, ⟨areaIndex (0,5,8),true,(138769/1000000)⟩, ⟨areaIndex (1,3,8),false,(636051/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(585561/1000000)⟩, ⟨areaIndex (0,5,7),true,(34051/250000)⟩, ⟨areaIndex (2,8,9),true,(100429/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 44,[4, 321, 336, 327, 15],⟨areaIndex (1,4,8),true,(145969/1000000)⟩⟩, .regular ⟨.polynomial 13,[314, 356, 332, 7, 0, 346, 10],⟨areaIndex (1,4,7),true,(99/625)⟩⟩,
   .regular ⟨.polynomial 38,[25, 329, 333, 21, 23, 330, 306],⟨areaIndex (3,7,8),true,(100753/1000000)⟩⟩, .regular ⟨.polynomial 39,[334, 4, 5, 331, 16, 330, 307],⟨areaIndex (7,8,9),true,(4407/40000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 319, 5, 25, 341, 325, 306],⟨areaIndex (2,3,8),true,(47953/250000)⟩⟩, .regular ⟨.polynomial 17,[360, 22, 350, 337, 263, 325, 311],⟨areaIndex (1,3,7),true,(134783/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[361, 319, 12, 337, 360, 3, 309],⟨areaIndex (0,7,8),true,(20087/200000)⟩⟩, .regular ⟨.polynomial 50,[19, 5, 335],⟨areaIndex (1,2,4),true,(6019/15625)⟩⟩,
   .regular ⟨.polynomial 24,[2, 339, 5],⟨areaIndex (1,3,8),true,(41067/125000)⟩⟩, .regular ⟨.polynomial 45,[340, 22, 5],⟨areaIndex (1,8,9),true,(73591/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 337, 331],⟨areaIndex (2,3,4),true,(94453/250000)⟩⟩, .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 19] ⟨areaIndex (1,2,3),true,(12097/100000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(12097/100000)⟩, ⟨areaIndex (2,3,4),true,(94453/250000)⟩, ⟨areaIndex (1,8,9),true,(73591/200000)⟩,
   ⟨areaIndex (1,3,8),true,(41067/125000)⟩, ⟨areaIndex (1,2,4),true,(6019/15625)⟩, ⟨areaIndex (0,7,8),true,(20087/200000)⟩,
   ⟨areaIndex (1,3,7),true,(134783/1000000)⟩, ⟨areaIndex (2,3,8),true,(47953/250000)⟩, ⟨areaIndex (7,8,9),true,(4407/40000)⟩,
   ⟨areaIndex (3,7,8),true,(100753/1000000)⟩, ⟨areaIndex (1,4,7),true,(99/625)⟩, ⟨areaIndex (1,4,8),true,(145969/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[21, 9, 5, 357, 368, 0, 15],⟨areaIndex (1,2,7),true,(6691/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[316, 334, 12, 4, 350, 343, 14],⟨areaIndex (2,8,9),true,(50237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[22, 11, 345, 8, 367, 19, 21],⟨areaIndex (0,5,7),true,(136211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[317, 326, 5, 14, 370, 322, 15],⟨areaIndex (0,3,8),false,(117111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[31, 337, 343, 11, 4, 319],⟨areaIndex (1,3,8),false,(12721/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[32, 338, 344, 12, 9, 353],⟨areaIndex (1,4,8),true,(14597/100000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 331],⟨areaIndex (0,3,4),true,(140057/200000)⟩⟩, .regular ⟨.polynomial 31,[364, 4, 338],⟨areaIndex (0,3,5),true,(322211/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 18, 348],⟨areaIndex (1,2,4),true,(19261/50000)⟩⟩, .regular ⟨.polynomial 33,[8, 352, 345],⟨areaIndex (1,2,8),true,(15991/50000)⟩⟩,
   .regular ⟨.polynomial 36,[349, 8, 333],⟨areaIndex (2,4,9),true,(96737/250000)⟩⟩, .regular ⟨.polynomial 13,[336, 378, 354, 4, 5, 368, 7],⟨areaIndex (1,4,7),true,(158403/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(158403/1000000)⟩, ⟨areaIndex (2,4,9),true,(96737/250000)⟩, ⟨areaIndex (1,2,8),true,(15991/50000)⟩,
   ⟨areaIndex (1,2,4),true,(19261/50000)⟩, ⟨areaIndex (0,3,5),true,(322211/1000000)⟩, ⟨areaIndex (0,3,4),true,(140057/200000)⟩,
   ⟨areaIndex (1,4,8),true,(14597/100000)⟩, ⟨areaIndex (1,3,8),false,(12721/20000)⟩, ⟨areaIndex (0,3,8),false,(117111/200000)⟩,
   ⟨areaIndex (0,5,7),true,(136211/1000000)⟩, ⟨areaIndex (2,8,9),true,(50237/250000)⟩, ⟨areaIndex (1,2,7),true,(6691/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[18, 351, 355, 13, 15, 352, 328],⟨areaIndex (3,7,8),true,(50389/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 340, 2, 16, 362, 346, 327],⟨areaIndex (2,3,8),true,(95937/500000)⟩⟩,
   .regular ⟨.polynomial 20,[381, 339, 7, 357, 380, 1, 329],⟨areaIndex (0,7,8),true,(100439/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 3, 355],⟨areaIndex (1,2,4),true,(385223/1000000)⟩⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 11] ⟨areaIndex (1,2,3),true,(120971/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[13, 4, 2, 374, 385, 0, 7],⟨areaIndex (1,2,7),true,(66911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[45, 351, 357, 4, 2, 366],⟨areaIndex (1,4,8),true,(145971/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(145971/1000000)⟩, ⟨areaIndex (1,2,7),true,(66911/500000)⟩, ⟨areaIndex (1,2,3),true,(120971/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(385223/1000000)⟩, ⟨areaIndex (0,7,8),true,(100439/1000000)⟩, ⟨areaIndex (2,3,8),true,(95937/500000)⟩,
   ⟨areaIndex (3,7,8),true,(50389/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(140057/200000)⟩, ⟨areaIndex (0,3,5),true,(322211/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(385223/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,7),true,(66911/500000)⟩, ⟨areaIndex (1,2,8),true,(15991/50000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(158403/1000000)⟩, ⟨areaIndex (1,4,8),true,(145971/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(3891/40000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmpStage0
