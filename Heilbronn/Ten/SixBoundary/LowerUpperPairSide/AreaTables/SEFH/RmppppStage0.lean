module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,8,9),false,(140792833779/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(60338656293/500000000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (140792833779/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (60338656293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 5 7 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 7 0 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 9 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 0 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 8 9 2 4 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (4,7,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,5) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (4,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 9 0 2 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 0 2 4 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,8,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (4,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 19],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 17, 15],⟨areaIndex (4,5,7),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 2,[2, 21, 15],⟨areaIndex (4,8,9),false,(10298/15625)⟩⟩, .regular ⟨.polynomial 3,[44, 33, 43, 35, 10],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 32, 35, 33, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 23, 35, 25, 8],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 24, 53, 41, 11],⟨areaIndex (0,5,9),true,(111403/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 22, 2, 26, 5],⟨areaIndex (2,5,8),true,(14097/125000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 22, 26, 23, 6],⟨areaIndex (5,8,9),true,(111051/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 39, 21, 41, 0, 40, 8],⟨areaIndex (5,7,9),true,(120071/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 32, 28, 59, 3, 35, 18],⟨areaIndex (3,5,7),true,(114583/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 29, 50, 41, 52, 34, 15],⟨areaIndex (1,4,9),true,(28971/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(28971/250000)⟩, ⟨areaIndex (3,5,7),true,(114583/1000000)⟩, ⟨areaIndex (5,7,9),true,(120071/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(111051/1000000)⟩, ⟨areaIndex (2,5,8),true,(14097/125000)⟩, ⟨areaIndex (0,5,9),true,(111403/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,5,9),true,(23583/250000)⟩,
   ⟨areaIndex (4,8,9),false,(10298/15625)⟩, ⟨areaIndex (4,5,7),false,(10298/15625)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 2, 37, 5, 61, 30, 14],⟨areaIndex (0,4,7),true,(106851/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 25, 9, 30, 43, 28, 13],⟨areaIndex (2,7,8),true,(9699/100000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 26, 34, 41, 45, 5, 11],⟨areaIndex (2,5,7),true,(152967/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 7, 34],⟨areaIndex (2,4,8),false,(675801/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 10, 6],⟨areaIndex (4,5,7),false,(622357/1000000)⟩⟩, .regular ⟨.polynomial 17,[34, 11, 29],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 18,[65],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[52],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[32, 52, 8, 73, 69, 54, 44],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[32, 0, 66, 71, 68, 46, 4],⟨areaIndex (4,7,8),true,(23223/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[32, 42, 68, 69, 72, 48, 12],⟨areaIndex (3,7,8),true,(47793/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(47793/500000)⟩, ⟨areaIndex (4,7,8),true,(23223/200000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(72161/250000)⟩, ⟨areaIndex (4,5,7),false,(622357/1000000)⟩, ⟨areaIndex (2,4,8),false,(675801/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(152967/1000000)⟩, ⟨areaIndex (2,7,8),true,(9699/100000)⟩, ⟨areaIndex (0,4,7),true,(106851/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[30, 13, 61, 62, 64, 57, 20],⟨areaIndex (2,7,9),true,(149/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 2, 11, 56, 58, 48, 46],⟨areaIndex (3,7,9),true,(29649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[28, 16, 0, 15, 79, 7, 77],⟨areaIndex (0,2,7),true,(18441/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[28, 39, 1, 3, 66, 63, 62],⟨areaIndex (1,5,7),true,(4357/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[11, 43, 5, 47, 60, 13],⟨areaIndex (2,5,8),true,(126563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[12, 44, 6, 48, 47, 19],⟨areaIndex (5,8,9),true,(7603/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[30, 0, 12, 49, 33, 60],⟨areaIndex (2,4,8),false,(647423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[31, 1, 13, 50, 31],⟨areaIndex (4,8,9),false,(78803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 44, 26, 9, 64, 3, 28],⟨areaIndex (2,5,7),true,(94021/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[1, 45, 27, 10, 51, 3],⟨areaIndex (5,7,9),true,(24437/200000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 49],⟨areaIndex (2,4,5),true,(17421/25000)⟩⟩, .regular ⟨.polynomial 22,[8, 84, 69],⟨areaIndex (0,2,3),true,(41691/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(41691/125000)⟩, ⟨areaIndex (2,4,5),true,(17421/25000)⟩, ⟨areaIndex (5,7,9),true,(24437/200000)⟩,
   ⟨areaIndex (2,5,7),true,(94021/500000)⟩, ⟨areaIndex (4,8,9),false,(78803/125000)⟩, ⟨areaIndex (2,4,8),false,(647423/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(7603/62500)⟩, ⟨areaIndex (2,5,8),true,(126563/1000000)⟩, ⟨areaIndex (1,5,7),true,(4357/31250)⟩,
   ⟨areaIndex (0,2,7),true,(18441/125000)⟩, ⟨areaIndex (3,7,9),true,(29649/250000)⟩, ⟨areaIndex (2,7,9),true,(149/1600)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[9, 23, 67],⟨areaIndex (0,2,4),true,(347379/1000000)⟩⟩, .regular ⟨.polynomial 24,[40, 68, 4],⟨areaIndex (4,5,7),false,(120107/200000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 15, 53],⟨areaIndex (4,5,7),true,(60423/200000)⟩⟩, .regular ⟨.polynomial 26,[95, 4, 20, 81, 50],⟨areaIndex (1,2,5),true,(3217/31250)⟩⟩,
   .regular ⟨.polynomial 27,[21, 70, 91, 5, 51],⟨areaIndex (2,5,9),true,(3217/31250)⟩⟩, .regular ⟨.polynomial 28,[20, 41, 71, 67, 6],⟨areaIndex (3,4,9),false,(358681/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[73, 60, 72, 3, 45],⟨areaIndex (4,7,9),true,(52541/500000)⟩⟩, .regular ⟨.polynomial 29,[24, 61, 90, 2, 46],⟨areaIndex (0,5,9),true,(50443/200000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 59, 11, 63, 6],⟨areaIndex (2,5,8),true,(68517/500000)⟩⟩, .regular ⟨.polynomial 8,[64, 11, 63, 60, 7],⟨areaIndex (5,8,9),true,(25279/200000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 100, 93, 86, 27, 34, 57],⟨areaIndex (1,5,9),true,(69809/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 77, 59, 12, 1, 78, 16],⟨areaIndex (5,7,9),true,(131613/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(131613/1000000)⟩, ⟨areaIndex (1,5,9),true,(69809/500000)⟩, ⟨areaIndex (5,8,9),true,(25279/200000)⟩,
   ⟨areaIndex (2,5,8),true,(68517/500000)⟩, ⟨areaIndex (0,5,9),true,(50443/200000)⟩, ⟨areaIndex (4,7,9),true,(52541/500000)⟩,
   ⟨areaIndex (3,4,9),false,(358681/1000000)⟩, ⟨areaIndex (2,5,9),true,(3217/31250)⟩, ⟨areaIndex (1,2,5),true,(3217/31250)⟩,
   ⟨areaIndex (4,5,7),true,(60423/200000)⟩, ⟨areaIndex (4,5,7),false,(120107/200000)⟩, ⟨areaIndex (0,2,4),true,(347379/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[95, 22, 66, 97, 4, 73, 56],⟨areaIndex (3,5,7),true,(17197/125000)⟩⟩, .regular ⟨.polynomial 11,[92, 67, 88, 79, 9, 72, 29],⟨areaIndex (1,4,9),true,(62183/500000)⟩⟩,
   .regular ⟨.polynomial 12,[100, 2, 75, 6, 99, 68, 52],⟨areaIndex (0,4,7),true,(31091/250000)⟩⟩, .regular ⟨.polynomial 13,[16, 63, 10, 28, 81, 66, 51],⟨areaIndex (2,7,8),true,(50533/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 4, 99, 27, 33, 9, 55],⟨areaIndex (0,7,9),true,(114589/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 27, 5],⟨areaIndex (3,5,9),true,(77557/200000)⟩⟩,
   .regular ⟨.polynomial 17,[31, 11, 66],⟨areaIndex (4,8,9),true,(314197/1000000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (2,3,4),false,(7579/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[66, 30, 3, 105, 102, 80, 1],⟨areaIndex (4,7,8),true,(59567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[66, 76, 102, 103, 106, 82, 8],⟨areaIndex (3,7,8),true,(49171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[64, 9, 30, 96, 98, 91, 17],⟨areaIndex (2,7,9),true,(93933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[62, 20, 26, 90, 92, 82, 5],⟨areaIndex (3,7,9),true,(124097/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(124097/1000000)⟩, ⟨areaIndex (2,7,9),true,(93933/1000000)⟩, ⟨areaIndex (3,7,8),true,(49171/500000)⟩,
   ⟨areaIndex (4,7,8),true,(59567/500000)⟩, ⟨areaIndex (2,3,4),false,(7579/25000)⟩, ⟨areaIndex (4,8,9),true,(314197/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(77557/200000)⟩, ⟨areaIndex (0,7,9),true,(114589/1000000)⟩, ⟨areaIndex (2,7,8),true,(50533/500000)⟩,
   ⟨areaIndex (0,4,7),true,(31091/250000)⟩, ⟨areaIndex (1,4,9),true,(62183/500000)⟩, ⟨areaIndex (3,5,7),true,(17197/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[62, 12, 0, 11, 24, 41, 111],⟨areaIndex (0,2,7),true,(160237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[62, 73, 1, 3, 100, 97, 14],⟨areaIndex (1,5,7),true,(71089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[24, 77, 5, 81, 80, 14],⟨areaIndex (5,8,9),true,(7991/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[63, 0, 8, 82, 66, 93],⟨areaIndex (2,4,8),false,(320473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,9, false⟩,[64, 1, 9, 83, 22, 66],⟨areaIndex (3,8,9),false,(655611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[65, 2, 10, 84, 65],⟨areaIndex (4,8,9),false,(78027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 78, 23, 9, 31, 21, 25],⟨areaIndex (2,5,7),true,(39433/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 82],⟨areaIndex (2,4,5),true,(175229/250000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 117, 102],⟨areaIndex (0,2,3),true,(346237/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 18, 100],⟨areaIndex (0,2,4),true,(377601/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[73, 101, 3],⟨areaIndex (4,5,7),false,(147853/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 11, 83],⟨areaIndex (3,8,9),true,(315439/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(315439/1000000)⟩, ⟨areaIndex (4,5,7),false,(147853/250000)⟩, ⟨areaIndex (0,2,4),true,(377601/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(346237/1000000)⟩, ⟨areaIndex (2,4,5),true,(175229/250000)⟩, ⟨areaIndex (2,5,7),true,(39433/200000)⟩,
   ⟨areaIndex (4,8,9),false,(78027/125000)⟩, ⟨areaIndex (3,8,9),false,(655611/1000000)⟩, ⟨areaIndex (2,4,8),false,(320473/500000)⟩,
   ⟨areaIndex (5,8,9),true,(7991/62500)⟩, ⟨areaIndex (1,5,7),true,(71089/500000)⟩, ⟨areaIndex (0,2,7),true,(160237/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[91, 15, 87],⟨areaIndex (4,5,7),true,(152567/500000)⟩⟩, .regular ⟨.polynomial 26,[129, 5, 54, 115, 84],⟨areaIndex (1,2,5),true,(51687/500000)⟩⟩,
   .regular ⟨.polynomial 27,[55, 104, 125, 6, 85],⟨areaIndex (2,5,9),true,(51687/500000)⟩⟩, .regular ⟨.polynomial 28,[19, 75, 105, 101, 7],⟨areaIndex (3,4,9),false,(353171/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[107, 94, 106, 3, 79],⟨areaIndex (4,7,9),true,(105401/1000000)⟩⟩, .regular ⟨.polynomial 29,[58, 95, 124, 2, 80],⟨areaIndex (0,5,9),true,(252351/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 93, 11, 97, 7],⟨areaIndex (2,5,8),true,(141223/1000000)⟩⟩, .regular ⟨.polynomial 8,[98, 31, 97, 94, 8],⟨areaIndex (5,8,9),true,(32457/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 134, 127, 120, 61, 30, 91],⟨areaIndex (1,5,9),true,(142733/1000000)⟩⟩, .regular ⟨.polynomial 9,[96, 111, 93, 13, 1, 112, 17],⟨areaIndex (5,7,9),true,(134033/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[129, 22, 100, 131, 4, 107, 90],⟨areaIndex (3,5,7),true,(69667/500000)⟩⟩, .regular ⟨.polynomial 11,[126, 101, 122, 113, 9, 106, 63],⟨areaIndex (1,4,9),true,(12441/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(12441/100000)⟩, ⟨areaIndex (3,5,7),true,(69667/500000)⟩, ⟨areaIndex (5,7,9),true,(134033/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(142733/1000000)⟩, ⟨areaIndex (5,8,9),true,(32457/250000)⟩, ⟨areaIndex (2,5,8),true,(141223/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(252351/1000000)⟩, ⟨areaIndex (4,7,9),true,(105401/1000000)⟩, ⟨areaIndex (3,4,9),false,(353171/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(51687/500000)⟩, ⟨areaIndex (1,2,5),true,(51687/500000)⟩, ⟨areaIndex (4,5,7),true,(152567/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[134, 2, 109, 6, 133, 102, 86],⟨areaIndex (0,4,7),true,(124679/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 97, 10, 28, 115, 100, 85],⟨areaIndex (2,7,8),true,(101943/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 4, 133, 27, 67, 9, 89],⟨areaIndex (0,7,9),true,(60247/500000)⟩⟩, .regular ⟨.polynomial 17,[30, 10, 99],⟨areaIndex (4,8,9),true,(63507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[98, 28, 1, 137, 134, 112, 0],⟨areaIndex (4,7,8),true,(14941/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[98, 108, 134, 135, 138, 114, 6],⟨areaIndex (3,7,8),true,(98553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[96, 7, 28, 128, 130, 123, 15],⟨areaIndex (2,7,9),true,(46987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[27, 2, 5, 122, 124, 114, 19],⟨areaIndex (3,7,9),true,(5011/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[94, 10, 0, 9, 23, 73, 143],⟨areaIndex (0,2,7),true,(81657/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[28, 105, 1, 3, 132, 129, 12],⟨areaIndex (1,5,7),true,(146289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 109, 5, 113, 112, 12],⟨areaIndex (5,8,9),true,(4069/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[95, 0, 7, 114, 98, 125],⟨areaIndex (2,4,8),false,(638493/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(638493/1000000)⟩, ⟨areaIndex (5,8,9),true,(4069/31250)⟩, ⟨areaIndex (1,5,7),true,(146289/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(81657/500000)⟩, ⟨areaIndex (3,7,9),true,(5011/40000)⟩, ⟨areaIndex (2,7,9),true,(46987/500000)⟩,
   ⟨areaIndex (3,7,8),true,(98553/1000000)⟩, ⟨areaIndex (4,7,8),true,(14941/125000)⟩, ⟨areaIndex (4,8,9),true,(63507/200000)⟩,
   ⟨areaIndex (0,7,9),true,(60247/500000)⟩, ⟨areaIndex (2,7,8),true,(101943/1000000)⟩, ⟨areaIndex (0,4,7),true,(124679/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,3,9, false⟩,[96, 1, 8, 115, 20, 98],⟨areaIndex (3,8,9),false,(326747/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[97, 2, 9, 116, 97],⟨areaIndex (4,8,9),false,(77733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 110, 21, 9, 30, 19, 23],⟨areaIndex (2,5,7),true,(199151/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 114],⟨areaIndex (2,4,5),true,(701793/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 149, 134],⟨areaIndex (0,2,3),true,(174657/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 16, 132],⟨areaIndex (0,2,4),true,(380993/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[105, 133, 3],⟨areaIndex (4,5,7),false,(294713/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 11, 115],⟨areaIndex (3,8,9),true,(79207/250000)⟩⟩,
   .regular ⟨.polynomial 25,[123, 15, 119],⟨areaIndex (4,5,7),true,(38191/125000)⟩⟩, .regular ⟨.polynomial 27,[86, 135, 156, 5, 116],⟨areaIndex (2,5,9),true,(51733/500000)⟩⟩,
   .regular ⟨.polynomial 5,[137, 124, 136, 1, 109],⟨areaIndex (4,7,9),true,(52721/500000)⟩⟩, .regular ⟨.polynomial 29,[88, 125, 154, 1, 110],⟨areaIndex (0,5,9),true,(12619/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(12619/50000)⟩, ⟨areaIndex (4,7,9),true,(52721/500000)⟩, ⟨areaIndex (2,5,9),true,(51733/500000)⟩,
   ⟨areaIndex (4,5,7),true,(38191/125000)⟩, ⟨areaIndex (3,8,9),true,(79207/250000)⟩, ⟨areaIndex (4,5,7),false,(294713/500000)⟩,
   ⟨areaIndex (0,2,4),true,(380993/1000000)⟩, ⟨areaIndex (0,2,3),true,(174657/500000)⟩, ⟨areaIndex (2,4,5),true,(701793/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(199151/1000000)⟩, ⟨areaIndex (4,8,9),false,(77733/125000)⟩, ⟨areaIndex (3,8,9),false,(326747/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[8, 123, 9, 127, 5],⟨areaIndex (2,5,8),true,(142151/1000000)⟩⟩, .regular ⟨.polynomial 8,[128, 27, 127, 124, 6],⟨areaIndex (5,8,9),true,(130647/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 164, 157, 150, 91, 26, 121],⟨areaIndex (1,5,9),true,(142839/1000000)⟩⟩, .regular ⟨.polynomial 9,[126, 141, 123, 11, 1, 142, 15],⟨areaIndex (5,7,9),true,(26959/200000)⟩⟩,
   .regular ⟨.polynomial 10,[159, 20, 130, 161, 4, 137, 120],⟨areaIndex (3,5,7),true,(139711/1000000)⟩⟩, .regular ⟨.polynomial 12,[163, 1, 138, 5, 162, 131, 115],⟨areaIndex (0,4,7),true,(15597/125000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 126, 8, 25, 144, 129, 114],⟨areaIndex (2,7,8),true,(102101/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 3, 162, 24, 96, 8, 118],⟨areaIndex (0,7,9),true,(24273/200000)⟩⟩,
   .regular ⟨.polynomial 17,[27, 9, 128],⟨areaIndex (4,8,9),true,(31797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[127, 25, 1, 166, 163, 141, 0],⟨areaIndex (4,7,8),true,(5979/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[127, 137, 163, 164, 167, 143, 5],⟨areaIndex (3,7,8),true,(49299/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[125, 6, 25, 157, 159, 152, 13],⟨areaIndex (2,7,9),true,(93983/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(93983/1000000)⟩, ⟨areaIndex (3,7,8),true,(49299/500000)⟩, ⟨areaIndex (4,7,8),true,(5979/50000)⟩,
   ⟨areaIndex (4,8,9),true,(31797/100000)⟩, ⟨areaIndex (0,7,9),true,(24273/200000)⟩, ⟨areaIndex (2,7,8),true,(102101/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(15597/125000)⟩, ⟨areaIndex (3,5,7),true,(139711/1000000)⟩, ⟨areaIndex (5,7,9),true,(26959/200000)⟩,
   ⟨areaIndex (1,5,9),true,(142839/1000000)⟩, ⟨areaIndex (5,8,9),true,(130647/1000000)⟩, ⟨areaIndex (2,5,8),true,(142151/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[24, 2, 5, 151, 153, 143, 16],⟨areaIndex (3,7,9),true,(125601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[123, 9, 0, 8, 20, 102, 172],⟨areaIndex (0,2,7),true,(32827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[25, 134, 1, 3, 161, 158, 11],⟨areaIndex (1,5,7),true,(146481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[20, 138, 5, 142, 141, 11],⟨areaIndex (5,8,9),true,(130767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[124, 0, 7, 143, 127, 154],⟨areaIndex (2,4,8),false,(63791/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[125, 1, 8, 144, 125],⟨areaIndex (4,8,9),false,(124261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 138, 19, 8, 26, 17, 20],⟨areaIndex (2,5,7),true,(199591/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 142],⟨areaIndex (2,4,5),true,(701951/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 177, 162],⟨areaIndex (0,2,3),true,(70027/200000)⟩⟩, .regular ⟨.polynomial 23,[7, 15, 160],⟨areaIndex (0,2,4),true,(381911/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[133, 161, 3],⟨areaIndex (4,5,7),false,(294493/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 10, 143],⟨areaIndex (3,8,9),true,(317199/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(317199/1000000)⟩, ⟨areaIndex (4,5,7),false,(294493/500000)⟩, ⟨areaIndex (0,2,4),true,(381911/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(70027/200000)⟩, ⟨areaIndex (2,4,5),true,(701951/1000000)⟩, ⟨areaIndex (2,5,7),true,(199591/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(124261/200000)⟩, ⟨areaIndex (2,4,8),false,(63791/100000)⟩, ⟨areaIndex (5,8,9),true,(130767/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(146481/1000000)⟩, ⟨areaIndex (0,2,7),true,(32827/200000)⟩, ⟨areaIndex (3,7,9),true,(125601/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[151, 14, 147],⟨areaIndex (4,5,7),true,(15279/50000)⟩⟩, .regular ⟨.polynomial 27,[114, 163, 184, 5, 144],⟨areaIndex (2,5,9),true,(103483/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[165, 152, 164, 1, 137],⟨areaIndex (4,7,9),true,(13181/125000)⟩⟩, .regular ⟨.polynomial 29,[116, 153, 182, 1, 138],⟨areaIndex (0,5,9),true,(126193/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 151, 9, 155, 5],⟨areaIndex (2,5,8),true,(8897/62500)⟩⟩, .regular ⟨.polynomial 8,[156, 25, 155, 152, 6],⟨areaIndex (5,8,9),true,(26173/200000)⟩⟩,
   .regular ⟨.polynomial 9,[153, 168, 150, 10, 0, 169, 13],⟨areaIndex (5,7,9),true,(134973/1000000)⟩⟩, .regular ⟨.polynomial 10,[186, 18, 157, 188, 3, 164, 147],⟨areaIndex (3,5,7),true,(27963/200000)⟩⟩,
   .regular ⟨.polynomial 12,[190, 1, 165, 4, 189, 158, 142],⟨areaIndex (0,4,7),true,(124799/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 153, 7, 23, 171, 156, 141],⟨areaIndex (2,7,8),true,(102127/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 3, 189, 22, 123, 7, 145],⟨areaIndex (0,7,9),true,(121587/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 8, 155],⟨areaIndex (4,8,9),true,(79507/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(79507/250000)⟩, ⟨areaIndex (0,7,9),true,(121587/1000000)⟩, ⟨areaIndex (2,7,8),true,(102127/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(124799/1000000)⟩, ⟨areaIndex (3,5,7),true,(27963/200000)⟩, ⟨areaIndex (5,7,9),true,(134973/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(26173/200000)⟩, ⟨areaIndex (2,5,8),true,(8897/62500)⟩, ⟨areaIndex (0,5,9),true,(126193/500000)⟩,
   ⟨areaIndex (4,7,9),true,(13181/125000)⟩, ⟨areaIndex (2,5,9),true,(103483/1000000)⟩, ⟨areaIndex (4,5,7),true,(15279/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[154, 23, 1, 193, 190, 168, 0],⟨areaIndex (4,7,8),true,(59793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[154, 164, 190, 191, 194, 170, 5],⟨areaIndex (3,7,8),true,(98611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[152, 6, 23, 184, 186, 179, 12],⟨areaIndex (2,7,9),true,(2937/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[22, 2, 5, 178, 180, 170, 15],⟨areaIndex (3,7,9),true,(25137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[150, 9, 0, 8, 19, 129, 199],⟨areaIndex (0,2,7),true,(82173/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[18, 164, 4, 168, 167, 10],⟨areaIndex (5,8,9),true,(130893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[150, 0, 6, 169, 153, 180],⟨areaIndex (2,4,8),false,(318889/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[151, 1, 7, 170, 151],⟨areaIndex (4,8,9),false,(621179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 164, 17, 7, 24, 15, 18],⟨areaIndex (2,5,7),true,(199681/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 168],⟨areaIndex (2,4,5),true,(701977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 203, 188],⟨areaIndex (0,2,3),true,(175173/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 14, 186],⟨areaIndex (0,2,4),true,(76429/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(76429/200000)⟩, ⟨areaIndex (0,2,3),true,(175173/500000)⟩, ⟨areaIndex (2,4,5),true,(701977/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(199681/1000000)⟩, ⟨areaIndex (4,8,9),false,(621179/1000000)⟩, ⟨areaIndex (2,4,8),false,(318889/500000)⟩,
   ⟨areaIndex (5,8,9),true,(130893/1000000)⟩, ⟨areaIndex (0,2,7),true,(82173/500000)⟩, ⟨areaIndex (3,7,9),true,(25137/200000)⟩,
   ⟨areaIndex (2,7,9),true,(2937/31250)⟩, ⟨areaIndex (3,7,8),true,(98611/1000000)⟩, ⟨areaIndex (4,7,8),true,(59793/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[159, 187, 3],⟨areaIndex (4,5,7),false,(18403/31250)⟩⟩, .regular ⟨.polynomial 33,[11, 9, 169],⟨areaIndex (3,8,9),true,(19831/62500)⟩⟩,
   .regular ⟨.polynomial 25,[177, 13, 173],⟨areaIndex (4,5,7),true,(152793/500000)⟩⟩, .regular ⟨.polynomial 27,[140, 189, 210, 5, 170],⟨areaIndex (2,5,9),true,(20697/200000)⟩⟩,
   .regular ⟨.polynomial 5,[191, 178, 190, 1, 163],⟨areaIndex (4,7,9),true,(105449/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 176, 8, 180, 4],⟨areaIndex (2,5,8),true,(17799/125000)⟩⟩,
   .regular ⟨.polynomial 8,[181, 23, 180, 177, 5],⟨areaIndex (5,8,9),true,(130913/1000000)⟩⟩, .regular ⟨.polynomial 9,[178, 193, 175, 9, 0, 194, 12],⟨areaIndex (5,7,9),true,(33753/250000)⟩⟩,
   .regular ⟨.polynomial 10,[211, 16, 182, 213, 28, 189, 172],⟨areaIndex (3,5,7),true,(139841/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 177, 5, 20, 195, 180, 165],⟨areaIndex (2,7,8),true,(102131/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 2, 213, 19, 147, 5, 169],⟨areaIndex (0,7,9),true,(121641/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 6, 179],⟨areaIndex (4,8,9),true,(63607/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(63607/200000)⟩, ⟨areaIndex (0,7,9),true,(121641/1000000)⟩, ⟨areaIndex (2,7,8),true,(102131/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(139841/1000000)⟩, ⟨areaIndex (5,7,9),true,(33753/250000)⟩, ⟨areaIndex (5,8,9),true,(130913/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(17799/125000)⟩, ⟨areaIndex (4,7,9),true,(105449/1000000)⟩, ⟨areaIndex (2,5,9),true,(20697/200000)⟩,
   ⟨areaIndex (4,5,7),true,(152793/500000)⟩, ⟨areaIndex (3,8,9),true,(19831/62500)⟩, ⟨areaIndex (4,5,7),false,(18403/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[178, 20, 1, 217, 214, 192, 0],⟨areaIndex (4,7,8),true,(119587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[178, 188, 214, 215, 218, 194, 4],⟨areaIndex (3,7,8),true,(49307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 1, 4, 201, 203, 193, 12],⟨areaIndex (3,7,9),true,(62853/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[173, 7, 0, 6, 16, 152, 222],⟨areaIndex (0,2,7),true,(82199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[15, 187, 3, 191, 190, 8],⟨areaIndex (5,8,9),true,(130919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[173, 0, 5, 192, 176, 203],⟨areaIndex (2,4,8),false,(637751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[174, 1, 6, 193, 174],⟨areaIndex (4,8,9),false,(621153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 187, 14, 6, 21, 13, 15],⟨areaIndex (2,5,7),true,(199697/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 191],⟨areaIndex (2,4,5),true,(701981/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 226, 211],⟨areaIndex (0,2,3),true,(175199/500000)⟩⟩,
   .regular ⟨.polynomial 24,[181, 209, 2],⟨areaIndex (4,5,7),false,(7361/12500)⟩⟩, .regular ⟨.polynomial 34,[210, 13, 10],⟨areaIndex (2,4,8),true,(157359/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(157359/500000)⟩, ⟨areaIndex (4,5,7),false,(7361/12500)⟩, ⟨areaIndex (0,2,3),true,(175199/500000)⟩,
   ⟨areaIndex (2,4,5),true,(701981/1000000)⟩, ⟨areaIndex (2,5,7),true,(199697/1000000)⟩, ⟨areaIndex (4,8,9),false,(621153/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(637751/1000000)⟩, ⟨areaIndex (5,8,9),true,(130919/1000000)⟩, ⟨areaIndex (0,2,7),true,(82199/500000)⟩,
   ⟨areaIndex (3,7,9),true,(62853/500000)⟩, ⟨areaIndex (3,7,8),true,(49307/500000)⟩, ⟨areaIndex (4,7,8),true,(119587/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[10, 9, 192],⟨areaIndex (3,8,9),true,(7933/25000)⟩⟩, .regular ⟨.polynomial 25,[200, 12, 196],⟨areaIndex (4,5,7),true,(305587/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 21, 194],⟨areaIndex (4,8,9),true,(79509/250000)⟩⟩, .regular ⟨.polynomial 26,[239, 6, 164, 225, 194],⟨areaIndex (1,2,5),true,(51743/500000)⟩⟩,
   .regular ⟨.polynomial 27,[165, 214, 235, 7, 195],⟨areaIndex (2,5,9),true,(51743/500000)⟩⟩, .regular ⟨.polynomial 29,[166, 203, 232, 0, 188],⟨areaIndex (0,5,9),true,(252387/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 201, 10, 205, 7],⟨areaIndex (2,5,8),true,(142399/1000000)⟩⟩, .regular ⟨.polynomial 8,[206, 23, 205, 202, 8],⟨areaIndex (5,8,9),true,(130923/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[203, 218, 200, 11, 0, 219, 14],⟨areaIndex (5,7,9),true,(135019/1000000)⟩⟩, .regular ⟨.polynomial 10,[236, 18, 207, 238, 3, 214, 197],⟨areaIndex (3,5,7),true,(17481/125000)⟩⟩,
   .regular ⟨.polynomial 12,[240, 1, 215, 4, 239, 208, 192],⟨areaIndex (0,4,7),true,(24961/200000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,3,4),false,(298019/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(298019/1000000)⟩, ⟨areaIndex (0,4,7),true,(24961/200000)⟩, ⟨areaIndex (3,5,7),true,(17481/125000)⟩,
   ⟨areaIndex (5,7,9),true,(135019/1000000)⟩, ⟨areaIndex (5,8,9),true,(130923/1000000)⟩, ⟨areaIndex (2,5,8),true,(142399/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(252387/1000000)⟩, ⟨areaIndex (2,5,9),true,(51743/500000)⟩, ⟨areaIndex (1,2,5),true,(51743/500000)⟩,
   ⟨areaIndex (4,8,9),true,(79509/250000)⟩, ⟨areaIndex (4,5,7),true,(305587/1000000)⟩, ⟨areaIndex (3,8,9),true,(7933/25000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[201, 211, 237, 238, 241, 217, 2],⟨areaIndex (3,7,8),true,(19723/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 24, 27, 224, 226, 216, 12],⟨areaIndex (3,7,9),true,(125711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[196, 5, 0, 4, 16, 175, 245],⟨areaIndex (0,2,7),true,(16441/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[197, 6, 1, 5, 238, 11, 235],⟨areaIndex (1,2,7),true,(94619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[17, 211, 27, 215, 214, 7],⟨areaIndex (5,8,9),true,(32731/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[197, 0, 14, 216, 200, 227],⟨areaIndex (2,4,8),false,(318873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[198, 1, 15, 217, 198],⟨areaIndex (4,8,9),false,(155287/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 211, 38, 30, 22, 12, 14],⟨areaIndex (2,5,7),true,(1997/10000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 249, 234],⟨areaIndex (0,2,3),true,(35041/100000)⟩⟩, .regular ⟨.polynomial 24,[204, 232, 1],⟨areaIndex (4,5,7),false,(588877/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 8, 214],⟨areaIndex (3,8,9),true,(158663/500000)⟩⟩, .regular ⟨.polynomial 36,[184, 21, 250, 3, 206],⟨areaIndex (0,5,7),true,(19989/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(19989/125000)⟩, ⟨areaIndex (3,8,9),true,(158663/500000)⟩, ⟨areaIndex (4,5,7),false,(588877/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(35041/100000)⟩, ⟨areaIndex (2,5,7),true,(1997/10000)⟩, ⟨areaIndex (4,8,9),false,(155287/250000)⟩,
   ⟨areaIndex (2,4,8),false,(318873/500000)⟩, ⟨areaIndex (5,8,9),true,(32731/250000)⟩, ⟨areaIndex (1,2,7),true,(94619/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(16441/100000)⟩, ⟨areaIndex (3,7,9),true,(125711/1000000)⟩, ⟨areaIndex (3,7,8),true,(19723/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 8,[223, 15, 222, 219, 2],⟨areaIndex (5,8,9),true,(5237/40000)⟩⟩, .regular ⟨.polynomial 9,[220, 235, 217, 28, 0, 236, 7],⟨areaIndex (5,7,9),true,(135021/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[253, 12, 224, 255, 20, 231, 214],⟨areaIndex (3,5,7),true,(2797/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 38, 41, 238, 240, 230, 4],⟨areaIndex (3,7,9),true,(7857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[210, 2, 0, 1, 7, 189, 259],⟨areaIndex (0,2,7),true,(164413/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 18, 240],⟨areaIndex (0,2,4),true,(191109/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 2, 4],⟨areaIndex (3,5,9),true,(400583/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 3, 223],⟨areaIndex (3,8,9),true,(317327/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 6, 259, 65, 193, 51, 215],⟨areaIndex (0,7,9),true,(15207/125000)⟩⟩, .regular ⟨.polynomial 38,[262, 0, 5],⟨areaIndex (0,3,9),true,(21273/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(21273/62500)⟩, ⟨areaIndex (0,7,9),true,(15207/125000)⟩, ⟨areaIndex (3,8,9),true,(317327/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(400583/1000000)⟩, ⟨areaIndex (0,2,4),true,(191109/500000)⟩, ⟨areaIndex (0,2,7),true,(164413/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(7857/62500)⟩, ⟨areaIndex (3,5,7),true,(2797/20000)⟩, ⟨areaIndex (5,7,9),true,(135021/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(5237/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(21273/62500)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(19989/125000)⟩, ⟨areaIndex (0,7,9),true,(15207/125000)⟩,
   ⟨areaIndex (1,2,7),true,(94619/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(298019/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(701981/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(157359/500000)⟩,
   ⟨areaIndex (3,5,9),true,(400583/1000000)⟩, ⟨areaIndex (3,8,9),true,(317327/1000000)⟩, ⟨areaIndex (4,5,7),true,(305587/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,7,8),true,(119587/1000000)⟩, ⟨areaIndex (5,7,9),true,(135021/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(5237/40000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppStage0
