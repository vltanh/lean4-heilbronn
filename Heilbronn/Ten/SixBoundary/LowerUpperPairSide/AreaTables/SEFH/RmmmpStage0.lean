module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmmpStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,9),false,(230839248817/500000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (230839248817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,3,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 5 7 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 0 2 3 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 7 0 3 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 2 3 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 3 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 2 3 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 3 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 3 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 8 9 0 2 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,7,8,9)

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

def terms35 : SignedPoly := [((1),[(1,2,5),(1,2,9)]), ((-3171961/1000000),[(1,2,5)]), ((-3171961/1000000),[(1,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 5) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (1,3,5) true true
          [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((161/250) : ℝ)^2 ≤ sarea (W 3) (W 5) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (833/1000))
        (w := (161/250)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 3 2 5 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 2 3 5 7 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 7 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 8 9 2 3 5 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,3,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,4,5) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (4,5,9) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 37, 16],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 47, 37],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 18, 13],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 48, 56, 53, 12],⟨areaIndex (0,1,9),true,(12577/125000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 32, 55, 38, 10],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[52, 33, 50, 34, 14],⟨areaIndex (3,7,9),true,(12577/125000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 21, 52, 24, 13],⟨areaIndex (3,5,8),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 18, 25, 19, 4],⟨areaIndex (5,8,9),true,(119777/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 26, 47, 40, 15],⟨areaIndex (1,5,9),true,(60837/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 28, 51, 37, 16],⟨areaIndex (2,4,9),true,(11807/125000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 2, 49, 25, 11],⟨areaIndex (0,8,9),true,(133977/1000000)⟩⟩, .regular ⟨.polynomial 11,[56, 21, 0, 5, 9],⟨areaIndex (0,7,9),true,(129791/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(129791/1000000)⟩, ⟨areaIndex (0,8,9),true,(133977/1000000)⟩, ⟨areaIndex (2,4,9),true,(11807/125000)⟩,
   ⟨areaIndex (1,5,9),true,(60837/500000)⟩, ⟨areaIndex (5,8,9),true,(119777/1000000)⟩, ⟨areaIndex (3,5,8),true,(114959/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12577/125000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,1,9),true,(12577/125000)⟩,
   ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,3,7),false,(601137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 30, 3, 40, 16],⟨areaIndex (2,5,9),true,(107761/1000000)⟩⟩, .regular ⟨.polynomial 13,[31, 23, 7, 5, 11],⟨areaIndex (5,7,9),true,(63707/500000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 59, 24, 62, 0, 60, 13],⟨areaIndex (5,8,9),true,(70733/500000)⟩⟩, .regular ⟨.polynomial 15,[63, 40, 55, 46, 61, 42, 23],⟨areaIndex (3,5,8),true,(115137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 6, 4, 47, 61, 42, 24],⟨areaIndex (3,7,9),true,(6027/50000)⟩⟩, .regular ⟨.polynomial 17,[45, 60, 62, 43, 12, 38, 26],⟨areaIndex (4,7,9),true,(55761/500000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 4, 33, 59, 63, 30, 15],⟨areaIndex (0,8,9),true,(162931/1000000)⟩⟩, .regular ⟨.polynomial 19,[70, 4, 47, 59, 14, 3, 26],⟨areaIndex (2,5,8),true,(151141/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 5, 40, 59, 66, 34, 21],⟨areaIndex (0,4,8),true,(53697/500000)⟩⟩, .regular ⟨.polynomial 21,[52, 7, 42, 8, 47, 39, 21],⟨areaIndex (2,3,7),true,(13261/125000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 32, 50, 60, 17, 39, 29],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩, .regular ⟨.polynomial 23,[71, 33, 62, 40, 68, 35, 24],⟨areaIndex (0,7,8),true,(100527/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(100527/1000000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩, ⟨areaIndex (2,3,7),true,(13261/125000)⟩,
   ⟨areaIndex (0,4,8),true,(53697/500000)⟩, ⟨areaIndex (2,5,8),true,(151141/1000000)⟩, ⟨areaIndex (0,8,9),true,(162931/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(55761/500000)⟩, ⟨areaIndex (3,7,9),true,(6027/50000)⟩, ⟨areaIndex (3,5,8),true,(115137/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(70733/500000)⟩, ⟨areaIndex (5,7,9),true,(63707/500000)⟩, ⟨areaIndex (2,5,9),true,(107761/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[75, 34, 2, 5, 71, 47, 22],⟨areaIndex (0,2,7),true,(179283/1000000)⟩⟩, .regular ⟨.polynomial 25,[71, 1, 42],⟨areaIndex (0,3,7),true,(286527/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 33, 7],⟨areaIndex (3,8,9),false,(265603/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 3, 40],⟨areaIndex (0,4,7),true,(300921/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[63, 61, 6],⟨areaIndex (1,2,3),true,(36511/125000)⟩⟩, .regular ⟨.polynomial 29,[13, 46, 41],⟨areaIndex (3,5,7),true,(301137/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 13, 16],⟨areaIndex (3,5,7),false,(566153/1000000)⟩⟩, .regular ⟨.polynomial 31,[48, 14, 41],⟨areaIndex (3,8,9),true,(15327/50000)⟩⟩,
   .regular ⟨.polynomial 32,[45, 14, 42],⟨areaIndex (4,8,9),true,(148761/500000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (1,2,5),true,(36511/125000)⟩⟩,
   .regular ⟨.polynomial 34,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 34,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(36511/125000)⟩,
   ⟨areaIndex (4,8,9),true,(148761/500000)⟩, ⟨areaIndex (3,8,9),true,(15327/50000)⟩, ⟨areaIndex (3,5,7),false,(566153/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(301137/1000000)⟩, ⟨areaIndex (1,2,3),true,(36511/125000)⟩, ⟨areaIndex (0,4,7),true,(300921/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(265603/500000)⟩, ⟨areaIndex (0,3,7),true,(286527/1000000)⟩, ⟨areaIndex (0,2,7),true,(179283/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[44, 62, 8, 11, 81, 64, 55],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,9, true⟩,[44, 0, 25, 11, 76, 38],⟨areaIndex (5,7,9),false,(13501/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[45, 6, 19, 84, 45],⟨areaIndex (0,8,9),false,(387597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[46, 7, 20, 85, 87, 57],⟨areaIndex (3,5,8),true,(118213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[47, 8, 21, 86, 84, 62, 54],⟨areaIndex (4,5,8),true,(164007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[10, 53, 58, 1, 86, 80, 29],⟨areaIndex (0,8,9),true,(99703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[43, 28, 5, 12, 13, 8, 76],⟨areaIndex (1,2,7),true,(81203/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[44, 29, 6, 13, 7, 43],⟨areaIndex (4,5,7),false,(299177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[17, 54, 7, 61, 89, 2],⟨areaIndex (0,7,9),true,(180211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[18, 55, 8, 62, 75, 25, 32],⟨areaIndex (2,5,7),true,(3487/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[19, 56, 9, 63, 64, 31],⟨areaIndex (5,7,9),true,(10197/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[3, 59, 60, 6, 89, 86, 2],⟨areaIndex (0,8,9),true,(42063/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(42063/200000)⟩, ⟨areaIndex (5,7,9),true,(10197/62500)⟩, ⟨areaIndex (2,5,7),true,(3487/15625)⟩,
   ⟨areaIndex (0,7,9),true,(180211/1000000)⟩, ⟨areaIndex (4,5,7),false,(299177/500000)⟩, ⟨areaIndex (1,2,7),true,(81203/500000)⟩,
   ⟨areaIndex (0,8,9),true,(99703/500000)⟩, ⟨areaIndex (4,5,8),true,(164007/1000000)⟩, ⟨areaIndex (3,5,8),true,(118213/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(387597/1000000)⟩, ⟨areaIndex (5,7,9),false,(13501/40000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 60, 61, 7, 75, 2],⟨areaIndex (2,5,8),true,(33807/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[5, 61, 62, 8, 39, 36, 73],⟨areaIndex (2,8,9),true,(597/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[6, 62, 63, 9, 64, 3],⟨areaIndex (5,8,9),true,(30517/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[51, 0, 18, 10, 51],⟨areaIndex (4,8,9),false,(3303/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 62, 34, 65, 79, 3, 39],⟨areaIndex (2,5,7),true,(44771/200000)⟩⟩, .support 35 ⟨areaIndex (1,2,5), areaIndex (1,2,9), areaIndex (1,5,9), (3171961/1000000)⟩ [19, 58] ⟨areaIndex (1,5,9),true,(124787/500000)⟩,
   .regular ⟨.polynomial 36,[30, 31],⟨areaIndex (0,2,3),true,(712821/1000000)⟩⟩, .regular ⟨.polynomial 37,[31, 65],⟨areaIndex (0,3,9),true,(700377/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 68],⟨areaIndex (2,3,5),true,(352647/500000)⟩⟩, .regular ⟨.polynomial 0,[64, 12, 20],⟨areaIndex (0,3,7),false,(18021/40000)⟩⟩,
   .regular ⟨.polynomial 1,[65, 104, 10],⟨areaIndex (3,8,9),false,(241911/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 92, 37],⟨areaIndex (1,2,3),true,(180747/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(180747/500000)⟩, ⟨areaIndex (3,8,9),false,(241911/500000)⟩, ⟨areaIndex (0,3,7),false,(18021/40000)⟩,
   ⟨areaIndex (2,3,5),true,(352647/500000)⟩, ⟨areaIndex (0,3,9),true,(700377/1000000)⟩, ⟨areaIndex (0,2,3),true,(712821/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(124787/500000)⟩, ⟨areaIndex (2,5,7),true,(44771/200000)⟩, ⟨areaIndex (4,8,9),false,(3303/6250)⟩,
   ⟨areaIndex (5,8,9),true,(30517/200000)⟩, ⟨areaIndex (2,8,9),true,(597/6250)⟩, ⟨areaIndex (2,5,8),true,(33807/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[20, 77, 72],⟨areaIndex (3,5,7),true,(304213/1000000)⟩⟩, .regular ⟨.polynomial 2,[62, 24, 14],⟨areaIndex (3,5,7),false,(247277/500000)⟩⟩,
   .regular ⟨.polynomial 41,[79, 25, 72],⟨areaIndex (3,8,9),true,(342401/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 26, 73],⟨areaIndex (3,7,8),false,(234421/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 77, 76],⟨areaIndex (4,5,7),true,(350007/1000000)⟩⟩, .regular ⟨.polynomial 43,[31, 93, 99, 8, 71],⟨areaIndex (2,5,9),true,(66827/500000)⟩⟩,
   .regular ⟨.polynomial 6,[114, 3, 112, 84, 73],⟨areaIndex (3,5,8),true,(2449/20000)⟩⟩, .regular ⟨.polynomial 44,[119, 81, 111, 13, 70],⟨areaIndex (0,5,9),true,(4977/50000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 21, 86, 80, 6],⟨areaIndex (5,8,9),true,(170901/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 79, 32, 81, 31],⟨areaIndex (3,7,8),true,(25383/200000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 80, 52, 82, 32],⟨areaIndex (4,7,8),true,(127167/1000000)⟩⟩, .regular ⟨.polynomial 47,[117, 2, 111, 8, 32],⟨areaIndex (3,5,8),true,(123161/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(123161/1000000)⟩, ⟨areaIndex (4,7,8),true,(127167/1000000)⟩, ⟨areaIndex (3,7,8),true,(25383/200000)⟩,
   ⟨areaIndex (5,8,9),true,(170901/1000000)⟩, ⟨areaIndex (0,5,9),true,(4977/50000)⟩, ⟨areaIndex (3,5,8),true,(2449/20000)⟩,
   ⟨areaIndex (2,5,9),true,(66827/500000)⟩, ⟨areaIndex (4,5,7),true,(350007/1000000)⟩, ⟨areaIndex (3,7,8),false,(234421/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(342401/1000000)⟩, ⟨areaIndex (3,5,7),false,(247277/500000)⟩, ⟨areaIndex (3,5,7),true,(304213/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[0, 82, 9, 84, 8],⟨areaIndex (5,8,9),true,(92349/500000)⟩⟩, .regular ⟨.polynomial 11,[17, 83, 25, 36, 14],⟨areaIndex (0,7,9),true,(50653/250000)⟩⟩,
   .regular ⟨.polynomial 13,[92, 84, 37, 1, 15],⟨areaIndex (5,7,9),true,(96553/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 121, 87, 20, 52, 123, 17],⟨areaIndex (2,5,8),true,(2689/12500)⟩⟩,
   .regular ⟨.polynomial 14,[88, 20, 86, 124, 1, 122, 18],⟨areaIndex (5,8,9),true,(40727/200000)⟩⟩, .regular ⟨.polynomial 50,[16, 111, 2, 17, 40, 43, 78],⟨areaIndex (1,2,7),true,(44153/250000)⟩⟩,
   .regular ⟨.polynomial 51,[96, 104, 12, 99, 106, 13, 43],⟨areaIndex (4,7,9),true,(7547/62500)⟩⟩, .regular ⟨.polynomial 18,[125, 4, 16, 120, 23, 91, 17],⟨areaIndex (0,8,9),true,(46481/200000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 3, 100, 12, 126, 94, 81],⟨areaIndex (0,4,8),true,(28957/250000)⟩⟩, .regular ⟨.polynomial 21,[112, 6, 102, 15, 107, 99, 81],⟨areaIndex (2,3,7),true,(118143/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[130, 92, 14, 12, 26, 94, 83],⟨areaIndex (0,7,8),true,(106149/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 93, 1, 3, 57, 33, 24],⟨areaIndex (0,2,7),true,(7823/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7823/31250)⟩, ⟨areaIndex (0,7,8),true,(106149/1000000)⟩, ⟨areaIndex (2,3,7),true,(118143/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(28957/250000)⟩, ⟨areaIndex (0,8,9),true,(46481/200000)⟩, ⟨areaIndex (4,7,9),true,(7547/62500)⟩,
   ⟨areaIndex (1,2,7),true,(44153/250000)⟩, ⟨areaIndex (5,8,9),true,(40727/200000)⟩, ⟨areaIndex (2,5,8),true,(2689/12500)⟩,
   ⟨areaIndex (5,7,9),true,(96553/500000)⟩, ⟨areaIndex (0,7,9),true,(50653/250000)⟩, ⟨areaIndex (5,8,9),true,(92349/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[27, 94, 23, 34, 2, 7, 25],⟨areaIndex (2,5,7),true,(61339/250000)⟩⟩, .regular ⟨.polynomial 25,[131, 2, 15],⟨areaIndex (0,3,7),true,(20379/62500)⟩⟩,
   .regular ⟨.polynomial 26,[132, 93, 6],⟨areaIndex (3,8,9),false,(115433/250000)⟩⟩, .regular ⟨.polynomial 27,[6, 4, 16],⟨areaIndex (0,4,7),true,(43643/125000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 121, 6],⟨areaIndex (1,2,3),true,(77551/200000)⟩⟩, .regular ⟨.polynomial 29,[17, 19, 101],⟨areaIndex (3,5,7),true,(85769/250000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 53, 15],⟨areaIndex (3,5,7),false,(2323/5000)⟩⟩, .regular ⟨.polynomial 31,[21, 54, 101],⟨areaIndex (3,8,9),true,(94079/250000)⟩⟩,
   .regular ⟨.polynomial 53,[51, 21, 104],⟨areaIndex (4,5,7),true,(192087/500000)⟩⟩, .regular ⟨.polynomial 54,[0, 14, 18],⟨areaIndex (4,5,9),true,(43627/62500)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (1,2,5),true,(77551/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[103, 121, 7, 11, 39, 123, 114],⟨areaIndex (3,7,9),true,(157073/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(157073/1000000)⟩, ⟨areaIndex (1,2,5),true,(77551/200000)⟩, ⟨areaIndex (4,5,9),true,(43627/62500)⟩,
   ⟨areaIndex (4,5,7),true,(192087/500000)⟩, ⟨areaIndex (3,8,9),true,(94079/250000)⟩, ⟨areaIndex (3,5,7),false,(2323/5000)⟩,
   ⟨areaIndex (3,5,7),true,(85769/250000)⟩, ⟨areaIndex (1,2,3),true,(77551/200000)⟩, ⟨areaIndex (0,4,7),true,(43643/125000)⟩,
   ⟨areaIndex (3,8,9),false,(115433/250000)⟩, ⟨areaIndex (0,3,7),true,(20379/62500)⟩, ⟨areaIndex (2,5,7),true,(61339/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,9, true⟩,[103, 0, 22, 10, 28, 97],⟨areaIndex (5,7,9),false,(294553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[104, 5, 17, 143, 104],⟨areaIndex (0,8,9),false,(317821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[105, 6, 18, 144, 146, 116],⟨areaIndex (3,5,8),true,(126457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[106, 7, 19, 145, 143, 121, 5],⟨areaIndex (4,5,8),true,(41121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,5,9, true⟩,[107, 8, 20, 146, 32, 101],⟨areaIndex (5,8,9),false,(281123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[103, 8, 16, 127, 103],⟨areaIndex (2,5,7),false,(404403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,9, false⟩,[11, 114, 32, 3, 46, 34, 28],⟨areaIndex (0,8,9),true,(49573/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,8, false⟩,[16, 113, 7, 33, 149, 5],⟨areaIndex (0,7,8),false,(126959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[17, 114, 8, 34, 47, 28, 38],⟨areaIndex (2,5,7),true,(34563/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[18, 115, 9, 35, 123, 28],⟨areaIndex (5,7,9),true,(41811/200000)⟩⟩,
   .regular ⟨.polynomial 1,[152, 3, 14],⟨areaIndex (0,3,9),true,(717181/1000000)⟩⟩, .regular ⟨.polynomial 1,[114, 153, 4],⟨areaIndex (3,8,9),false,(6973/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(6973/15625)⟩, ⟨areaIndex (0,3,9),true,(717181/1000000)⟩, ⟨areaIndex (5,7,9),true,(41811/200000)⟩,
   ⟨areaIndex (2,5,7),true,(34563/125000)⟩, ⟨areaIndex (0,7,8),false,(126959/1000000)⟩, ⟨areaIndex (0,8,9),true,(49573/200000)⟩,
   ⟨areaIndex (2,5,7),false,(404403/1000000)⟩, ⟨areaIndex (5,8,9),false,(281123/1000000)⟩, ⟨areaIndex (4,5,8),true,(41121/250000)⟩,
   ⟨areaIndex (3,5,8),true,(126457/1000000)⟩, ⟨areaIndex (0,8,9),false,(317821/1000000)⟩, ⟨areaIndex (5,7,9),false,(294553/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 55,[26, 3, 18],⟨areaIndex (2,3,5),true,(737723/1000000)⟩⟩, .regular ⟨.polynomial 56,[135, 4, 16],⟨areaIndex (2,4,5),true,(376839/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 40, 122],⟨areaIndex (3,5,7),true,(86593/250000)⟩⟩, .regular ⟨.polynomial 41,[41, 15, 121],⟨areaIndex (3,8,9),true,(94247/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 16, 122],⟨areaIndex (3,7,8),false,(196199/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 42, 125],⟨areaIndex (4,5,7),true,(384651/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 35, 8],⟨areaIndex (4,5,9),true,(357229/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 143, 149, 6, 121],⟨areaIndex (2,5,9),true,(7541/50000)⟩⟩,
   .regular ⟨.polynomial 58,[168, 6, 160, 21, 119],⟨areaIndex (0,2,5),true,(30103/250000)⟩⟩, .regular ⟨.polynomial 59,[0, 2, 161, 1, 119],⟨areaIndex (0,5,9),true,(14187/125000)⟩⟩,
   .regular ⟨.polynomial 60,[158, 12, 0, 130, 17],⟨areaIndex (0,5,7),true,(21341/200000)⟩⟩, .regular ⟨.polynomial 61,[33, 129, 36, 23, 6],⟨areaIndex (0,7,9),true,(239537/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(239537/1000000)⟩, ⟨areaIndex (0,5,7),true,(21341/200000)⟩, ⟨areaIndex (0,5,9),true,(14187/125000)⟩,
   ⟨areaIndex (0,2,5),true,(30103/250000)⟩, ⟨areaIndex (2,5,9),true,(7541/50000)⟩, ⟨areaIndex (4,5,9),true,(357229/500000)⟩,
   ⟨areaIndex (4,5,7),true,(384651/1000000)⟩, ⟨areaIndex (3,7,8),false,(196199/1000000)⟩, ⟨areaIndex (3,8,9),true,(94247/250000)⟩,
   ⟨areaIndex (3,5,7),true,(86593/250000)⟩, ⟨areaIndex (2,4,5),true,(376839/500000)⟩, ⟨areaIndex (2,3,5),true,(737723/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 62,[1, 130, 0, 132, 16],⟨areaIndex (5,7,9),true,(253629/1000000)⟩⟩, .regular ⟨.polynomial 63,[147, 0, 145, 7, 19],⟨areaIndex (4,7,9),true,(4587/31250)⟩⟩,
   .regular ⟨.polynomial 45,[11, 132, 26, 134, 25],⟨areaIndex (3,7,8),true,(79477/500000)⟩⟩, .regular ⟨.polynomial 64,[169, 135, 163, 0, 19],⟨areaIndex (3,5,8),true,(184561/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[20, 23, 164, 134, 136],⟨areaIndex (0,8,9),false,(36347/125000)⟩⟩, .regular ⟨.polynomial 48,[1, 135, 13, 137, 12],⟨areaIndex (5,8,9),true,(266179/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 0, 8, 14, 127],⟨areaIndex (0,8,9),true,(71761/250000)⟩⟩, .regular ⟨.polynomial 10,[20, 1, 9, 15, 2],⟨areaIndex (3,5,9),true,(40183/50000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 129, 21, 2, 10],⟨areaIndex (3,8,9),false,(403753/1000000)⟩⟩, .regular ⟨.polynomial 11,[22, 139, 2, 33, 0],⟨areaIndex (0,7,9),true,(4326/15625)⟩⟩,
   .regular ⟨.polynomial 66,[12, 140, 0, 4, 5],⟨areaIndex (5,7,9),true,(289743/1000000)⟩⟩, .regular ⟨.polynomial 67,[150, 0, 3, 9, 131],⟨areaIndex (3,7,9),true,(171477/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(171477/1000000)⟩, ⟨areaIndex (5,7,9),true,(289743/1000000)⟩, ⟨areaIndex (0,7,9),true,(4326/15625)⟩,
   ⟨areaIndex (3,8,9),false,(403753/1000000)⟩, ⟨areaIndex (3,5,9),true,(40183/50000)⟩, ⟨areaIndex (0,8,9),true,(71761/250000)⟩,
   ⟨areaIndex (5,8,9),true,(266179/1000000)⟩, ⟨areaIndex (0,8,9),false,(36347/125000)⟩, ⟨areaIndex (3,5,8),true,(184561/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(79477/500000)⟩, ⟨areaIndex (4,7,9),true,(4587/31250)⟩, ⟨areaIndex (5,7,9),true,(253629/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[4, 142, 0, 6, 35],⟨areaIndex (3,8,9),true,(4087/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4087/10000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (3,8,9)) (low := (4087/10000))
    (high := (403753/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmmmpStage0
