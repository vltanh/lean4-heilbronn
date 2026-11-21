module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (84536417/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (318878499293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 2 1 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 2 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 4 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 0 2 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 8 0 2 4 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 1 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 1 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 7 0 1 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 5 0 1 3 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 7 0 1 3 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 0 1 2 4

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 1 2 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 0 1 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,3) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,1,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,4,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 3 1 2 5 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 8 0 1 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,1,8) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,4,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,3,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 52, 29],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 53, 28],⟨areaIndex (0,4,7),false,(649583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 41, 22],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 23, 14],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 44, 58, 51, 8],⟨areaIndex (0,1,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[59, 47, 56, 50, 13],⟨areaIndex (0,4,8),true,(105199/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 31, 1, 32, 12],⟨areaIndex (1,4,7),true,(116169/1000000)⟩⟩, .regular ⟨.polynomial 7,[63, 29, 57, 39, 10],⟨areaIndex (1,2,3),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 8,[64, 27, 57, 40, 11],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 9,[58, 2, 49, 0, 16],⟨areaIndex (2,4,7),true,(6631/50000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 20, 4, 3, 8],⟨areaIndex (1,4,8),true,(29543/250000)⟩⟩, .regular ⟨.polynomial 11,[23, 67, 29, 65, 1, 64, 11],⟨areaIndex (0,1,7),true,(58317/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(58317/500000)⟩, ⟨areaIndex (1,4,8),true,(29543/250000)⟩, ⟨areaIndex (2,4,7),true,(6631/50000)⟩,
   ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (1,2,3),true,(1691/15625)⟩, ⟨areaIndex (1,4,7),true,(116169/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(105199/1000000)⟩, ⟨areaIndex (0,1,7),true,(25661/250000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(649583/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22, 68, 37, 61, 1, 59, 9],⟨areaIndex (1,4,7),true,(121023/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 56, 0, 63, 47, 58, 21],⟨areaIndex (2,4,7),true,(35079/250000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 56, 24, 69, 39, 59, 13],⟨areaIndex (1,4,8),true,(122621/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 57, 25, 65, 31, 60, 14],⟨areaIndex (2,4,8),true,(25041/200000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 53, 31, 62, 37, 58, 17],⟨areaIndex (0,4,8),true,(21701/200000)⟩⟩, .regular ⟨.polynomial 17,[65, 4, 35, 71, 55, 8, 19],⟨areaIndex (0,2,7),true,(19479/200000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 43, 58, 51, 0, 3, 24],⟨areaIndex (2,4,7),true,(40153/250000)⟩⟩, .regular ⟨.polynomial 19,[50, 36, 32, 54, 4, 42, 19],⟨areaIndex (1,3,8),true,(30481/200000)⟩⟩,
   .regular ⟨.polynomial 20,[30, 55, 45, 41, 5, 38, 16],⟨areaIndex (1,4,7),true,(60809/500000)⟩⟩, .regular ⟨.polynomial 21,[75, 39, 62, 55, 74, 2, 23],⟨areaIndex (0,2,7),true,(49983/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 63, 64, 50, 73, 37, 30],⟨areaIndex (4,5,8),true,(11887/100000)⟩⟩, .regular ⟨.polynomial 23,[78, 33, 65, 2, 74, 37, 21],⟨areaIndex (1,3,8),true,(31343/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(31343/200000)⟩, ⟨areaIndex (4,5,8),true,(11887/100000)⟩, ⟨areaIndex (0,2,7),true,(49983/500000)⟩,
   ⟨areaIndex (1,4,7),true,(60809/500000)⟩, ⟨areaIndex (1,3,8),true,(30481/200000)⟩, ⟨areaIndex (2,4,7),true,(40153/250000)⟩,
   ⟨areaIndex (0,2,7),true,(19479/200000)⟩, ⟨areaIndex (0,4,8),true,(21701/200000)⟩, ⟨areaIndex (2,4,8),true,(25041/200000)⟩,
   ⟨areaIndex (1,4,8),true,(122621/1000000)⟩, ⟨areaIndex (2,4,7),true,(35079/250000)⟩, ⟨areaIndex (1,4,7),true,(121023/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[80, 36, 15, 62, 78, 42, 28],⟨areaIndex (1,5,7),true,(114061/1000000)⟩⟩, .regular ⟨.polynomial 25,[81, 35, 16, 61, 74, 50, 32],⟨areaIndex (2,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.polynomial 26,[81, 36, 57, 62, 71, 51, 33],⟨areaIndex (3,7,8),true,(20929/200000)⟩⟩, .regular ⟨.polynomial 27,[34, 10, 12],⟨areaIndex (0,1,8),false,(604457/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 64, 53],⟨areaIndex (0,1,8),true,(151317/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 65, 3],⟨areaIndex (0,2,8),true,(73151/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 66, 40],⟨areaIndex (0,4,7),true,(58901/200000)⟩⟩, .regular ⟨.polynomial 31,[6, 56, 40],⟨areaIndex (1,5,8),true,(300061/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 42, 41],⟨areaIndex (4,5,7),true,(30487/100000)⟩⟩, .regular ⟨.polynomial 33,[25],⟨areaIndex (1,2,5),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 34,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[43, 11, 77, 6, 76, 63, 50],⟨areaIndex (4,5,8),true,(489/3125)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(489/3125)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(1691/15625)⟩,
   ⟨areaIndex (4,5,7),true,(30487/100000)⟩, ⟨areaIndex (1,5,8),true,(300061/1000000)⟩, ⟨areaIndex (0,4,7),true,(58901/200000)⟩,
   ⟨areaIndex (0,2,8),true,(73151/250000)⟩, ⟨areaIndex (0,1,8),true,(151317/500000)⟩, ⟨areaIndex (0,1,8),false,(604457/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20929/200000)⟩, ⟨areaIndex (2,7,8),true,(49819/500000)⟩, ⟨areaIndex (1,5,7),true,(114061/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[43, 21, 19, 7, 86, 28, 60],⟨areaIndex (2,3,8),true,(197879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,3, false⟩,[9, 62, 73, 25, 92, 13],⟨areaIndex (1,3,7),true,(17127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[10, 63, 74, 26, 92, 23],⟨areaIndex (1,4,7),true,(130437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 64, 75, 27, 89, 31, 2],⟨areaIndex (2,3,7),true,(215649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[12, 65, 76, 28, 89, 31, 24],⟨areaIndex (2,4,7),true,(100813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[45, 0, 10, 19, 45],⟨areaIndex (0,4,7),false,(115997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[0, 52, 78, 25, 97, 73, 4],⟨areaIndex (1,3,8),true,(14231/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[1, 53, 79, 26, 97, 4],⟨areaIndex (1,4,8),true,(33921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[2, 54, 80, 27, 94, 68, 4],⟨areaIndex (2,3,8),true,(45781/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[3, 55, 81, 28, 94, 4],⟨areaIndex (2,4,8),true,(74501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[48, 10, 14, 2, 48],⟨areaIndex (1,5,8),false,(589413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,3, false⟩,[0, 56, 72, 22, 77, 4],⟨areaIndex (1,3,7),true,(30713/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(30713/200000)⟩, ⟨areaIndex (1,5,8),false,(589413/1000000)⟩, ⟨areaIndex (2,4,8),true,(74501/500000)⟩,
   ⟨areaIndex (2,3,8),true,(45781/200000)⟩, ⟨areaIndex (1,4,8),true,(33921/250000)⟩, ⟨areaIndex (1,3,8),true,(14231/62500)⟩,
   ⟨areaIndex (0,4,7),false,(115997/200000)⟩, ⟨areaIndex (2,4,7),true,(100813/500000)⟩, ⟨areaIndex (2,3,7),true,(215649/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(130437/1000000)⟩, ⟨areaIndex (1,3,7),true,(17127/125000)⟩, ⟨areaIndex (2,3,8),true,(197879/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,1,4, false⟩,[1, 57, 73, 23, 76, 4],⟨areaIndex (1,4,7),true,(135759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 58, 74, 24, 41, 72, 4],⟨areaIndex (2,3,7),true,(224003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[3, 59, 75, 25, 41, 71, 4],⟨areaIndex (2,4,7),true,(208541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[51, 18, 69, 0, 107, 105, 104],⟨areaIndex (0,1,7),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[52, 19, 70, 1, 57, 97, 96],⟨areaIndex (0,3,7),false,(559107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[53, 20, 71, 2, 53],⟨areaIndex (4,5,7),false,(145009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[0, 63, 64, 18, 85, 84, 6],⟨areaIndex (1,3,8),true,(235649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[1, 64, 65, 19, 83, 6],⟨areaIndex (1,4,8),true,(18487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 65, 66, 20, 80, 79, 6],⟨areaIndex (2,3,8),true,(239191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 66, 67, 21, 78, 6],⟨areaIndex (2,4,8),true,(167531/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[83, 31],⟨areaIndex (0,1,3),true,(140899/200000)⟩⟩, .regular ⟨.polynomial 36,[33, 32],⟨areaIndex (0,2,3),true,(711133/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(711133/1000000)⟩, ⟨areaIndex (0,1,3),true,(140899/200000)⟩, ⟨areaIndex (2,4,8),true,(167531/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(239191/1000000)⟩, ⟨areaIndex (1,4,8),true,(18487/125000)⟩, ⟨areaIndex (1,3,8),true,(235649/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(145009/250000)⟩, ⟨areaIndex (0,3,7),false,(559107/1000000)⟩, ⟨areaIndex (0,1,7),true,(156401/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(208541/1000000)⟩, ⟨areaIndex (2,3,7),true,(224003/1000000)⟩, ⟨areaIndex (1,4,7),true,(135759/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[34, 70],⟨areaIndex (0,2,4),true,(21859/31250)⟩⟩, .regular ⟨.polynomial 38,[35, 71],⟨areaIndex (2,4,5),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 39,[70, 104, 7],⟨areaIndex (0,1,8),false,(55183/100000)⟩⟩, .regular ⟨.polynomial 1,[70, 11, 32],⟨areaIndex (1,4,7),false,(384677/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 6, 28],⟨areaIndex (2,5,8),false,(278783/500000)⟩⟩, .regular ⟨.polynomial 40,[29, 75, 74],⟨areaIndex (4,5,7),true,(4281/12500)⟩⟩,
   .regular ⟨.polynomial 41,[7, 91, 14, 11, 3],⟨areaIndex (1,3,7),true,(46379/250000)⟩⟩, .regular ⟨.polynomial 6,[121, 92, 15, 11, 4],⟨areaIndex (1,4,7),true,(39719/250000)⟩⟩,
   .regular ⟨.polynomial 7,[124, 90, 8, 100, 71],⟨areaIndex (1,2,3),true,(5529/50000)⟩⟩, .regular ⟨.polynomial 8,[125, 88, 8, 101, 72],⟨areaIndex (1,2,4),true,(54489/500000)⟩⟩,
   .regular ⟨.polynomial 42,[36, 4, 98, 88, 70],⟨areaIndex (1,5,7),true,(23051/200000)⟩⟩, .regular ⟨.polynomial 43,[19, 81, 40, 96, 7],⟨areaIndex (0,7,8),true,(109011/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(109011/1000000)⟩, ⟨areaIndex (1,5,7),true,(23051/200000)⟩, ⟨areaIndex (1,2,4),true,(54489/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5529/50000)⟩, ⟨areaIndex (1,4,7),true,(39719/250000)⟩, ⟨areaIndex (1,3,7),true,(46379/250000)⟩,
   ⟨areaIndex (4,5,7),true,(4281/12500)⟩, ⟨areaIndex (2,5,8),false,(278783/500000)⟩, ⟨areaIndex (1,4,7),false,(384677/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(55183/100000)⟩, ⟨areaIndex (2,4,5),true,(21859/31250)⟩, ⟨areaIndex (0,2,4),true,(21859/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[1, 82, 97, 6, 8],⟨areaIndex (5,7,8),true,(55331/500000)⟩⟩, .regular ⟨.polynomial 14,[5, 115, 83, 14, 98, 118, 20],⟨areaIndex (1,4,8),true,(160353/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 116, 84, 14, 48, 119, 21],⟨areaIndex (2,4,8),true,(170913/1000000)⟩⟩, .regular ⟨.polynomial 16,[99, 112, 90, 45, 13, 117, 40],⟨areaIndex (0,4,8),true,(113867/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[86, 42, 101, 14, 2, 94, 11],⟨areaIndex (1,4,7),true,(161469/1000000)⟩⟩, .regular ⟨.polynomial 21,[131, 95, 118, 111, 130, 26, 79],⟨areaIndex (0,2,7),true,(52511/500000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 12, 8, 116, 132, 96, 82],⟨areaIndex (1,5,7),true,(120837/1000000)⟩⟩, .regular ⟨.polynomial 25,[135, 89, 9, 7, 18, 104, 86],⟨areaIndex (2,7,8),true,(5121/50000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 90, 111, 8, 125, 105, 87],⟨areaIndex (3,7,8),true,(54301/500000)⟩⟩, .regular ⟨.polynomial 45,[88, 29, 4],⟨areaIndex (0,4,7),false,(517713/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[30, 10, 107],⟨areaIndex (0,1,8),true,(89603/250000)⟩⟩, .regular ⟨.polynomial 29,[5, 11, 3],⟨areaIndex (0,2,8),true,(316453/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(316453/1000000)⟩, ⟨areaIndex (0,1,8),true,(89603/250000)⟩, ⟨areaIndex (0,4,7),false,(517713/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(54301/500000)⟩, ⟨areaIndex (2,7,8),true,(5121/50000)⟩, ⟨areaIndex (1,5,7),true,(120837/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(52511/500000)⟩, ⟨areaIndex (1,4,7),true,(161469/1000000)⟩, ⟨areaIndex (0,4,8),true,(113867/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(170913/1000000)⟩, ⟨areaIndex (1,4,8),true,(160353/1000000)⟩, ⟨areaIndex (5,7,8),true,(55331/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[8, 12, 94],⟨areaIndex (0,4,7),true,(157939/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 110, 12],⟨areaIndex (1,5,8),true,(324499/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[50, 96, 13],⟨areaIndex (4,5,7),true,(180071/500000)⟩⟩, .regular ⟨.polynomial 33,[18],⟨areaIndex (1,2,5),true,(5529/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,4, true⟩,[96, 33, 130, 5, 142, 133],⟨areaIndex (0,4,8),true,(114277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, true⟩,[97, 34, 131, 6, 96, 120],⟨areaIndex (1,4,8),false,(347939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[98, 35, 132, 7, 138, 2, 55],⟨areaIndex (2,5,8),false,(265941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, false⟩,[98, 14, 6, 39, 99, 136],⟨areaIndex (0,3,7),false,(526689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[29, 117, 20, 40, 146, 18],⟨areaIndex (1,4,7),true,(162407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[30, 118, 21, 41, 33, 24, 36],⟨areaIndex (2,3,7),true,(124121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[31, 119, 22, 42, 33, 24, 19],⟨areaIndex (2,4,7),true,(4521/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[13, 105, 23, 6, 36, 126, 28],⟨areaIndex (1,3,8),true,(12739/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(12739/50000)⟩, ⟨areaIndex (2,4,7),true,(4521/20000)⟩, ⟨areaIndex (2,3,7),true,(124121/500000)⟩,
   ⟨areaIndex (1,4,7),true,(162407/1000000)⟩, ⟨areaIndex (0,3,7),false,(526689/1000000)⟩, ⟨areaIndex (2,5,8),false,(265941/500000)⟩,
   ⟨areaIndex (1,4,8),false,(347939/1000000)⟩, ⟨areaIndex (0,4,8),true,(114277/1000000)⟩, ⟨areaIndex (1,2,5),true,(5529/50000)⟩,
   ⟨areaIndex (4,5,7),true,(180071/500000)⟩, ⟨areaIndex (1,5,8),true,(324499/1000000)⟩, ⟨areaIndex (0,4,7),true,(157939/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[14, 106, 24, 7, 150, 3],⟨areaIndex (1,4,8),true,(40129/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[15, 107, 25, 8, 37, 121, 3],⟨areaIndex (2,3,8),true,(5071/20000)⟩⟩,
   .regular ⟨.polynomial 35,[123, 17],⟨areaIndex (0,1,3),true,(177113/250000)⟩⟩, .regular ⟨.polynomial 36,[19, 18],⟨areaIndex (0,2,3),true,(44867/62500)⟩⟩,
   .regular ⟨.polynomial 37,[20, 110],⟨areaIndex (0,2,4),true,(70227/100000)⟩⟩, .regular ⟨.polynomial 38,[21, 111],⟨areaIndex (2,4,5),true,(70227/100000)⟩⟩,
   .regular ⟨.polynomial 39,[110, 144, 6],⟨areaIndex (0,1,8),false,(532699/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 128, 51, 7, 0],⟨areaIndex (1,3,7),true,(198487/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[158, 129, 52, 7, 1],⟨areaIndex (1,4,7),true,(5259/31250)⟩⟩, .regular ⟨.polynomial 7,[161, 127, 5, 137, 108],⟨areaIndex (1,2,3),true,(55753/500000)⟩⟩,
   .regular ⟨.polynomial 8,[162, 125, 5, 138, 109],⟨areaIndex (1,2,4),true,(109361/1000000)⟩⟩, .regular ⟨.polynomial 46,[24, 117, 18, 132, 17],⟨areaIndex (0,7,8),true,(15793/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(15793/125000)⟩, ⟨areaIndex (1,2,4),true,(109361/1000000)⟩, ⟨areaIndex (1,2,3),true,(55753/500000)⟩,
   ⟨areaIndex (1,4,7),true,(5259/31250)⟩, ⟨areaIndex (1,3,7),true,(198487/1000000)⟩, ⟨areaIndex (0,1,8),false,(532699/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(70227/100000)⟩, ⟨areaIndex (0,2,4),true,(70227/100000)⟩, ⟨areaIndex (0,2,3),true,(44867/62500)⟩,
   ⟨areaIndex (0,1,3),true,(177113/250000)⟩, ⟨areaIndex (2,3,8),true,(5071/20000)⟩, ⟨areaIndex (1,4,8),true,(40129/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 47,[22, 118, 133, 72, 18],⟨areaIndex (5,7,8),true,(1607/12500)⟩⟩, .regular ⟨.polynomial 14,[4, 151, 119, 10, 134, 154, 17],⟨areaIndex (1,4,8),true,(172583/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 152, 120, 10, 30, 155, 18],⟨areaIndex (2,4,8),true,(93123/500000)⟩⟩, .regular ⟨.polynomial 16,[135, 148, 126, 27, 9, 153, 76],⟨areaIndex (0,4,8),true,(58299/500000)⟩⟩,
   .regular ⟨.polynomial 20,[122, 24, 137, 10, 2, 130, 21],⟨areaIndex (1,4,7),true,(172303/1000000)⟩⟩, .regular ⟨.polynomial 24,[169, 26, 6, 151, 167, 131, 117],⟨areaIndex (1,5,7),true,(122741/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[170, 124, 7, 6, 13, 139, 121],⟨areaIndex (2,7,8),true,(105049/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 125, 146, 7, 160, 140, 122],⟨areaIndex (3,7,8),true,(112061/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[123, 64, 3],⟨areaIndex (0,4,7),false,(506879/1000000)⟩⟩, .regular ⟨.polynomial 28,[65, 9, 142],⟨areaIndex (0,1,8),true,(75149/200000)⟩⟩,
   .regular ⟨.polynomial 48,[160, 10, 2],⟨areaIndex (0,3,7),true,(66281/200000)⟩⟩, .regular ⟨.polynomial 30,[7, 11, 129],⟨areaIndex (0,4,7),true,(167971/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(167971/500000)⟩, ⟨areaIndex (0,3,7),true,(66281/200000)⟩, ⟨areaIndex (0,1,8),true,(75149/200000)⟩,
   ⟨areaIndex (0,4,7),false,(506879/1000000)⟩, ⟨areaIndex (3,7,8),true,(112061/1000000)⟩, ⟨areaIndex (2,7,8),true,(105049/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(122741/1000000)⟩, ⟨areaIndex (1,4,7),true,(172303/1000000)⟩, ⟨areaIndex (0,4,8),true,(58299/500000)⟩,
   ⟨areaIndex (2,4,8),true,(93123/500000)⟩, ⟨areaIndex (1,4,8),true,(172583/1000000)⟩, ⟨areaIndex (5,7,8),true,(1607/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[6, 145, 11],⟨areaIndex (1,5,8),true,(344301/1000000)⟩⟩, .regular ⟨.polynomial 32,[85, 131, 12],⟨areaIndex (4,5,7),true,(9451/25000)⟩⟩,
   .regular ⟨.polynomial 33,[16],⟨areaIndex (1,2,5),true,(55753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,3, true⟩,[131, 27, 165, 5, 131],⟨areaIndex (1,3,8),false,(205867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, true⟩,[132, 28, 166, 6, 131, 155],⟨areaIndex (1,4,8),false,(2629/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[133, 29, 167, 7, 173, 2, 90],⟨areaIndex (2,5,8),false,(63757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, false⟩,[133, 13, 6, 74, 134, 171],⟨areaIndex (0,3,7),false,(515273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[24, 152, 19, 75, 27, 21, 29],⟨areaIndex (2,3,7),true,(259071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[25, 153, 20, 76, 27, 21, 17],⟨areaIndex (2,4,7),true,(117723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[12, 139, 21, 17, 30, 160, 25],⟨areaIndex (1,3,8),true,(261007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[13, 140, 22, 18, 30, 154, 2],⟨areaIndex (2,3,8),true,(6519/25000)⟩⟩, .regular ⟨.polynomial 36,[16, 15],⟨areaIndex (0,2,3),true,(18099/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(18099/25000)⟩, ⟨areaIndex (2,3,8),true,(6519/25000)⟩, ⟨areaIndex (1,3,8),true,(261007/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(117723/500000)⟩, ⟨areaIndex (2,3,7),true,(259071/1000000)⟩, ⟨areaIndex (0,3,7),false,(515273/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(63757/125000)⟩, ⟨areaIndex (1,4,8),false,(2629/8000)⟩, ⟨areaIndex (1,3,8),false,(205867/500000)⟩,
   ⟨areaIndex (1,2,5),true,(55753/500000)⟩, ⟨areaIndex (4,5,7),true,(9451/25000)⟩, ⟨areaIndex (1,5,8),true,(344301/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[17, 142],⟨areaIndex (0,2,4),true,(704899/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 175, 3],⟨areaIndex (0,1,3),true,(91219/125000)⟩⟩,
   .regular ⟨.polynomial 39,[142, 176, 4],⟨areaIndex (0,1,8),false,(65809/125000)⟩⟩, .regular ⟨.polynomial 49,[6, 153, 13],⟨areaIndex (2,4,5),true,(353243/500000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 161, 84, 6, 1],⟨areaIndex (1,3,7),true,(206447/1000000)⟩⟩, .regular ⟨.polynomial 6,[191, 162, 85, 27, 2],⟨areaIndex (1,4,7),true,(173863/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[194, 160, 6, 170, 141],⟨areaIndex (1,2,3),true,(14043/125000)⟩⟩, .regular ⟨.polynomial 8,[195, 158, 6, 171, 142],⟨areaIndex (1,2,4),true,(54861/500000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 153, 182, 30, 16],⟨areaIndex (0,4,8),true,(123853/1000000)⟩⟩, .regular ⟨.polynomial 46,[23, 151, 0, 166, 16],⟨areaIndex (0,7,8),true,(17673/125000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 152, 167, 106, 17],⟨areaIndex (5,7,8),true,(141719/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 24, 161, 9, 177, 187, 148],⟨areaIndex (1,5,7),true,(126169/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(126169/1000000)⟩, ⟨areaIndex (5,7,8),true,(141719/1000000)⟩, ⟨areaIndex (0,7,8),true,(17673/125000)⟩,
   ⟨areaIndex (0,4,8),true,(123853/1000000)⟩, ⟨areaIndex (1,2,4),true,(54861/500000)⟩, ⟨areaIndex (1,2,3),true,(14043/125000)⟩,
   ⟨areaIndex (1,4,7),true,(173863/1000000)⟩, ⟨areaIndex (1,3,7),true,(206447/1000000)⟩, ⟨areaIndex (2,4,5),true,(353243/500000)⟩,
   ⟨areaIndex (0,1,8),false,(65809/125000)⟩, ⟨areaIndex (0,1,3),true,(91219/125000)⟩, ⟨areaIndex (0,2,4),true,(704899/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[6, 186, 154, 10, 169, 189, 17],⟨areaIndex (1,4,8),true,(90629/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 187, 155, 13, 30, 190, 18],⟨areaIndex (2,4,8),true,(193681/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[156, 23, 171, 10, 1, 164, 20],⟨areaIndex (1,4,7),true,(45549/250000)⟩⟩, .regular ⟨.polynomial 52,[175, 189, 188, 17, 200, 160, 154],⟨areaIndex (3,5,8),true,(58321/500000)⟩⟩,
   .regular ⟨.polynomial 25,[204, 158, 8, 6, 15, 173, 155],⟨areaIndex (2,7,8),true,(107371/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 159, 180, 7, 194, 174, 156],⟨areaIndex (3,7,8),true,(29263/250000)⟩⟩,
   .regular ⟨.polynomial 45,[157, 98, 3],⟨areaIndex (0,4,7),false,(248493/500000)⟩⟩, .regular ⟨.polynomial 28,[99, 9, 176],⟨areaIndex (0,1,8),true,(78157/200000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 10, 162],⟨areaIndex (0,4,7),true,(358237/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 178, 10],⟨areaIndex (1,5,8),true,(45111/125000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 4, 11],⟨areaIndex (3,5,7),true,(375413/1000000)⟩⟩, .regular ⟨.polynomial 32,[119, 165, 12],⟨areaIndex (4,5,7),true,(391199/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(391199/1000000)⟩, ⟨areaIndex (3,5,7),true,(375413/1000000)⟩, ⟨areaIndex (1,5,8),true,(45111/125000)⟩,
   ⟨areaIndex (0,4,7),true,(358237/1000000)⟩, ⟨areaIndex (0,1,8),true,(78157/200000)⟩, ⟨areaIndex (0,4,7),false,(248493/500000)⟩,
   ⟨areaIndex (3,7,8),true,(29263/250000)⟩, ⟨areaIndex (2,7,8),true,(107371/1000000)⟩, ⟨areaIndex (3,5,8),true,(58321/500000)⟩,
   ⟨areaIndex (1,4,7),true,(45549/250000)⟩, ⟨areaIndex (2,4,8),true,(193681/1000000)⟩, ⟨areaIndex (1,4,8),true,(90629/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[17],⟨areaIndex (1,2,5),true,(14043/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,3, true⟩,[165, 27, 199, 5, 165],⟨areaIndex (1,3,8),false,(198347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, true⟩,[166, 28, 200, 6, 165, 189],⟨areaIndex (1,4,8),false,(62373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[167, 29, 201, 7, 207, 2, 124],⟨areaIndex (2,5,8),false,(100579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, false⟩,[167, 13, 7, 108, 168, 205],⟨areaIndex (0,3,7),false,(31553/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[26, 186, 19, 109, 29, 22, 30],⟨areaIndex (2,3,7),true,(132237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[27, 187, 20, 110, 29, 22, 16],⟨areaIndex (2,4,7),true,(1199/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[12, 173, 21, 22, 29, 194, 26],⟨areaIndex (1,3,8),true,(8439/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[13, 174, 22, 23, 32, 188, 2],⟨areaIndex (2,3,8),true,(268133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[130, 10, 183, 3, 221, 31, 218],⟨areaIndex (0,1,7),true,(158289/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 16],⟨areaIndex (0,2,3),true,(731273/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 209, 3],⟨areaIndex (0,1,3),true,(753833/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(753833/1000000)⟩, ⟨areaIndex (0,2,3),true,(731273/1000000)⟩, ⟨areaIndex (0,1,7),true,(158289/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(268133/1000000)⟩, ⟨areaIndex (1,3,8),true,(8439/31250)⟩, ⟨areaIndex (2,4,7),true,(1199/5000)⟩,
   ⟨areaIndex (2,3,7),true,(132237/500000)⟩, ⟨areaIndex (0,3,7),false,(31553/62500)⟩, ⟨areaIndex (2,5,8),false,(100579/200000)⟩,
   ⟨areaIndex (1,4,8),false,(62373/200000)⟩, ⟨areaIndex (1,3,8),false,(198347/500000)⟩, ⟨areaIndex (1,2,5),true,(14043/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 54,[2, 26, 193],⟨areaIndex (0,1,8),true,(392673/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 25, 13],⟨areaIndex (1,4,5),true,(174891/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 188, 14],⟨areaIndex (2,4,5),true,(723999/1000000)⟩⟩, .regular ⟨.polynomial 7,[227, 193, 4, 203, 174],⟨areaIndex (1,2,3),true,(113349/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 185, 214, 27, 14],⟨areaIndex (0,4,8),true,(134551/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 183, 0, 198, 14],⟨areaIndex (0,7,8),true,(157221/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 184, 199, 138, 15],⟨areaIndex (5,7,8),true,(77141/500000)⟩⟩, .regular ⟨.polynomial 14,[28, 217, 185, 7, 200, 220, 14],⟨areaIndex (1,4,8),true,(47743/250000)⟩⟩,
   .regular ⟨.polynomial 20,[186, 19, 201, 5, 0, 194, 16],⟨areaIndex (1,4,7),true,(9499/50000)⟩⟩, .regular ⟨.polynomial 52,[7, 219, 218, 13, 230, 190, 184],⟨areaIndex (3,5,8),true,(29567/250000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 188, 209, 4, 223, 203, 185],⟨areaIndex (3,7,8),true,(122491/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 221, 15],⟨areaIndex (0,1,3),true,(755721/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(755721/1000000)⟩, ⟨areaIndex (3,7,8),true,(122491/1000000)⟩, ⟨areaIndex (3,5,8),true,(29567/250000)⟩,
   ⟨areaIndex (1,4,7),true,(9499/50000)⟩, ⟨areaIndex (1,4,8),true,(47743/250000)⟩, ⟨areaIndex (5,7,8),true,(77141/500000)⟩,
   ⟨areaIndex (0,7,8),true,(157221/1000000)⟩, ⟨areaIndex (0,4,8),true,(134551/1000000)⟩, ⟨areaIndex (1,2,3),true,(113349/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(723999/1000000)⟩, ⟨areaIndex (1,4,5),true,(174891/250000)⟩, ⟨areaIndex (0,1,8),true,(392673/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[187, 14, 3],⟨areaIndex (0,4,7),false,(243657/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 8, 5],⟨areaIndex (0,1,4),true,(179549/250000)⟩⟩,
   .regular ⟨.polynomial 27,[189, 9, 6],⟨areaIndex (0,1,8),false,(25503/50000)⟩⟩, .regular ⟨.polynomial 28,[17, 9, 208],⟨areaIndex (0,1,8),true,(40851/100000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 10, 194],⟨areaIndex (0,4,7),true,(96193/250000)⟩⟩, .regular ⟨.polynomial 53,[7, 6, 10],⟨areaIndex (3,5,7),true,(395041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,3, true⟩,[194, 22, 228, 2, 194],⟨areaIndex (1,3,8),false,(378969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, true⟩,[195, 23, 229, 3, 194, 218],⟨areaIndex (1,4,8),false,(146057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,3, false⟩,[5, 213, 14, 22, 8, 24],⟨areaIndex (1,3,7),true,(55399/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[6, 214, 15, 23, 7, 13],⟨areaIndex (1,4,7),true,(95107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[7, 215, 16, 24, 23, 18, 25],⟨areaIndex (2,3,7),true,(5481/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[10, 201, 17, 18, 11, 222, 2],⟨areaIndex (1,3,8),true,(141497/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(141497/500000)⟩, ⟨areaIndex (2,3,7),true,(5481/20000)⟩, ⟨areaIndex (1,4,7),true,(95107/500000)⟩,
   ⟨areaIndex (1,3,7),true,(55399/250000)⟩, ⟨areaIndex (1,4,8),false,(146057/500000)⟩, ⟨areaIndex (1,3,8),false,(378969/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(395041/1000000)⟩, ⟨areaIndex (0,4,7),true,(96193/250000)⟩, ⟨areaIndex (0,1,8),true,(40851/100000)⟩,
   ⟨areaIndex (0,1,8),false,(25503/50000)⟩, ⟨areaIndex (0,1,4),true,(179549/250000)⟩, ⟨areaIndex (0,4,7),false,(243657/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[157, 6, 210, 1, 248, 12, 245],⟨areaIndex (0,1,7),true,(20119/125000)⟩⟩, .regular ⟨.polynomial 39,[201, 235, 1],⟨areaIndex (0,1,8),false,(100897/200000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 9, 4],⟨areaIndex (0,1,4),true,(367969/500000)⟩⟩, .regular ⟨.polynomial 1,[202, 2, 5],⟨areaIndex (0,4,7),false,(484417/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 22, 221],⟨areaIndex (0,1,8),true,(411173/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 4, 222],⟨areaIndex (0,7,8),false,(250533/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 223, 5, 22, 4],⟨areaIndex (1,4,7),true,(39319/200000)⟩⟩, .regular ⟨.polynomial 10,[4, 209, 26, 0, 3],⟨areaIndex (1,4,8),true,(195893/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 213, 242, 0, 13],⟨areaIndex (0,4,8),true,(5959/40000)⟩⟩, .regular ⟨.polynomial 46,[4, 211, 0, 226, 13],⟨areaIndex (0,7,8),true,(178333/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 212, 1, 227, 4],⟨areaIndex (1,4,8),true,(207931/1000000)⟩⟩, .regular ⟨.polynomial 27,[210, 2, 0],⟨areaIndex (0,1,8),false,(478677/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(478677/1000000)⟩, ⟨areaIndex (1,4,8),true,(207931/1000000)⟩, ⟨areaIndex (0,7,8),true,(178333/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(5959/40000)⟩, ⟨areaIndex (1,4,8),true,(195893/1000000)⟩, ⟨areaIndex (1,4,7),true,(39319/200000)⟩,
   ⟨areaIndex (0,7,8),false,(250533/1000000)⟩, ⟨areaIndex (0,1,8),true,(411173/1000000)⟩, ⟨areaIndex (0,4,7),false,(484417/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(367969/500000)⟩, ⟨areaIndex (0,1,8),false,(100897/200000)⟩, ⟨areaIndex (0,1,7),true,(20119/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[11, 2, 229],⟨areaIndex (0,1,8),true,(86457/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,4, true⟩,[212, 2, 4, 0, 212],⟨areaIndex (1,4,8),false,(254323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[2, 231, 4, 13, 5, 0],⟨areaIndex (4,7,8),false,(45227/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(45227/500000)⟩, ⟨areaIndex (1,4,8),false,(254323/1000000)⟩, ⟨areaIndex (0,1,8),true,(86457/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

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
  exact false_of_endpoints (l := 217) (u := 0)
    (index := areaIndex (4,7,8)) (low := (93/1000))
    (high := (45227/500000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmmStage0
