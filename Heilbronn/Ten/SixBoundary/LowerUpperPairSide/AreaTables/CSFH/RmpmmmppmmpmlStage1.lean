module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(463351/1000000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((614811/1000000),(1)), ((21133/200000),(675113/1000000)), ((119863/1000000),(774649/1000000)), ((56737/125000),(170339/200000)), ((212863/1000000),(277349/500000)), ((39739/200000),(60683/100000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(588507/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(152980798489/250000000000)⟩, ⟨areaIndex (3,5,9),false,(161153073/200000000)⟩, ⟨areaIndex (2,4,5),false,(15530420943/25000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(9376942807/25000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(293268839/2500000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(21883231/40000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (152980798489/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (161153073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (15530420943/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9376942807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (293268839/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21883231/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 3 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 9 0 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 9 1 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 9 1 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,7,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,4,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (0,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 44, 13],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[33, 32, 12],⟨areaIndex (1,5,9),true,(303307/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 35, 52, 40, 7],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 3,[40, 29, 37, 33, 8],⟨areaIndex (3,4,8),true,(110533/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 29, 37, 30, 9],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 15, 29, 23, 6],⟨areaIndex (2,5,8),true,(112301/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 31, 49, 44, 9],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 16, 48, 2, 6],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 34, 20, 38, 26, 35, 10],⟨areaIndex (3,7,8),true,(55921/500000)⟩⟩, .regular ⟨.polynomial 9,[27, 34, 19, 39, 26, 35, 11],⟨areaIndex (3,8,9),true,(139687/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 20, 24, 52, 54, 21, 10],⟨areaIndex (0,7,8),true,(49469/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 21, 37, 9, 45, 35, 11],⟨areaIndex (1,2,8),true,(130901/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(130901/1000000)⟩, ⟨areaIndex (0,7,8),true,(49469/500000)⟩, ⟨areaIndex (3,8,9),true,(139687/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(55921/500000)⟩, ⟨areaIndex (4,7,9),true,(108607/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(112301/1000000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),true,(110533/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,5,9),true,(303307/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 22, 26, 10, 46, 23, 12],⟨areaIndex (1,7,8),true,(102633/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 2, 27],⟨areaIndex (0,4,7),true,(142469/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 55, 23],⟨areaIndex (0,8,9),true,(142469/500000)⟩⟩, .regular ⟨.polynomial 15,[3, 49, 41],⟨areaIndex (1,2,4),true,(316901/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 3, 30],⟨areaIndex (1,4,7),true,(288633/1000000)⟩⟩, .regular ⟨.polynomial 17,[45, 40, 8],⟨areaIndex (2,3,8),true,(148921/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 12, 33],⟨areaIndex (2,4,5),true,(298301/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 41, 11],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 11, 32],⟨areaIndex (3,5,7),true,(148921/500000)⟩⟩, .regular ⟨.polynomial 21,[39, 11, 31],⟨areaIndex (3,5,9),true,(325687/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[62],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(325687/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(148921/500000)⟩, ⟨areaIndex (2,4,9),true,(294607/1000000)⟩, ⟨areaIndex (2,4,5),true,(298301/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(148921/500000)⟩, ⟨areaIndex (1,4,7),true,(288633/1000000)⟩, ⟨areaIndex (1,2,4),true,(316901/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(142469/500000)⟩, ⟨areaIndex (0,4,7),true,(142469/500000)⟩, ⟨areaIndex (1,7,8),true,(102633/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,3,4),false,(701699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[34, 22, 70, 72, 74, 62, 9],⟨areaIndex (1,7,8),true,(114953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[34, 19, 68, 13, 79, 11, 65],⟨areaIndex (1,2,7),true,(58329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[35, 23, 13, 72, 80, 12, 66],⟨areaIndex (1,2,8),true,(82743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[34, 55, 63, 0, 26, 22, 36],⟨areaIndex (0,8,9),false,(645421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[35, 56, 64, 1, 68, 33],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[36, 57, 65, 2, 37, 5],⟨areaIndex (2,3,8),false,(616669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[37, 58, 66, 3, 65, 12],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[37, 49, 64, 69, 80, 79, 18],⟨areaIndex (0,7,8),true,(118357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 43, 65, 7, 71, 30, 54],⟨areaIndex (3,4,7),true,(158583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[4, 44, 66, 8, 68, 2],⟨areaIndex (4,7,9),true,(112987/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(112987/1000000)⟩, ⟨areaIndex (3,4,7),true,(158583/1000000)⟩, ⟨areaIndex (0,7,8),true,(118357/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(118497/1000000)⟩, ⟨areaIndex (2,3,8),false,(616669/1000000)⟩, ⟨areaIndex (1,8,9),false,(668769/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(645421/1000000)⟩, ⟨areaIndex (1,2,8),true,(82743/500000)⟩, ⟨areaIndex (1,2,7),true,(58329/500000)⟩,
   ⟨areaIndex (1,7,8),true,(114953/1000000)⟩, ⟨areaIndex (2,3,4),false,(701699/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 1, 63, 64, 65, 17],⟨areaIndex (2,5,7),true,(26303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 2, 64, 65, 13, 58],⟨areaIndex (3,5,7),false,(130851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 3, 65, 66, 40, 13],⟨areaIndex (4,5,7),false,(497107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 57, 33, 21, 91, 90, 88],⟨areaIndex (0,1,8),true,(3209/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 31, 63, 68, 92, 91, 0],⟨areaIndex (0,1,7),true,(53131/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 53, 32, 59, 92, 90, 0],⟨areaIndex (0,1,8),true,(13251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 54, 33, 60, 71, 5],⟨areaIndex (2,5,8),true,(117343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 55, 57, 58, 27, 20, 15],⟨areaIndex (1,2,8),true,(184491/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[88, 10, 58],⟨areaIndex (0,4,7),true,(304357/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 86, 54],⟨areaIndex (0,8,9),true,(304357/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 82, 74],⟨areaIndex (1,2,3),true,(151329/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 81, 73],⟨areaIndex (1,2,4),true,(370491/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(370491/1000000)⟩, ⟨areaIndex (1,2,3),true,(151329/500000)⟩, ⟨areaIndex (0,8,9),true,(304357/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(304357/1000000)⟩, ⟨areaIndex (1,2,8),true,(184491/1000000)⟩, ⟨areaIndex (2,5,8),true,(117343/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(13251/125000)⟩, ⟨areaIndex (0,1,7),true,(53131/500000)⟩, ⟨areaIndex (0,1,8),true,(3209/31250)⟩,
   ⟨areaIndex (4,5,7),false,(497107/1000000)⟩, ⟨areaIndex (3,5,7),false,(130851/200000)⟩, ⟨areaIndex (2,5,7),true,(26303/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[74, 5, 63],⟨areaIndex (2,4,5),true,(303343/1000000)⟩⟩, .regular ⟨.polynomial 30,[76, 71, 13],⟨areaIndex (2,4,9),true,(298987/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[79, 77, 78, 1, 24],⟨areaIndex (2,5,7),true,(132183/1000000)⟩⟩, .regular ⟨.polynomial 4,[85, 1, 84, 77, 56],⟨areaIndex (4,8,9),true,(59511/500000)⟩⟩,
   .regular ⟨.polynomial 32,[81, 64, 1, 70, 14],⟨areaIndex (2,5,8),true,(58719/500000)⟩⟩, .regular ⟨.polynomial 6,[50, 3, 96, 91, 56],⟨areaIndex (0,2,9),true,(13027/125000)⟩⟩,
   .regular ⟨.polynomial 7,[97, 63, 95, 2, 24],⟨areaIndex (4,7,9),true,(117149/1000000)⟩⟩, .regular ⟨.polynomial 8,[34, 81, 67, 85, 73, 82, 57],⟨areaIndex (3,7,8),true,(57331/500000)⟩⟩,
   .regular ⟨.polynomial 9,[74, 6, 66, 86, 34, 82, 58],⟨areaIndex (3,8,9),true,(149669/1000000)⟩⟩, .regular ⟨.polynomial 18,[83, 4, 72],⟨areaIndex (2,4,5),true,(151719/500000)⟩⟩,
   .regular ⟨.polynomial 19,[85, 80, 3],⟨areaIndex (2,4,9),true,(303149/1000000)⟩⟩, .regular ⟨.polynomial 20,[77, 3, 71],⟨areaIndex (3,5,7),true,(150331/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(150331/500000)⟩, ⟨areaIndex (2,4,9),true,(303149/1000000)⟩, ⟨areaIndex (2,4,5),true,(151719/500000)⟩,
   ⟨areaIndex (3,8,9),true,(149669/1000000)⟩, ⟨areaIndex (3,7,8),true,(57331/500000)⟩, ⟨areaIndex (4,7,9),true,(117149/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(13027/125000)⟩, ⟨areaIndex (2,5,8),true,(58719/500000)⟩, ⟨areaIndex (4,8,9),true,(59511/500000)⟩,
   ⟨areaIndex (2,5,7),true,(132183/1000000)⟩, ⟨areaIndex (2,4,9),true,(298987/1000000)⟩, ⟨areaIndex (2,4,5),true,(303343/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[78, 3, 70],⟨areaIndex (3,5,9),true,(335669/1000000)⟩⟩, .regular ⟨.polynomial 22,[14],⟨areaIndex (1,2,5),true,(151329/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(348281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[70, 8, 104, 18, 115, 15, 101],⟨areaIndex (1,2,7),true,(122321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[71, 12, 18, 108, 116, 16, 102],⟨areaIndex (1,2,8),true,(94479/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[70, 91, 99, 0, 62, 11, 72],⟨areaIndex (0,8,9),false,(161291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[71, 92, 100, 1, 72, 3],⟨areaIndex (2,3,8),false,(612763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[72, 93, 101, 2, 100, 8],⟨areaIndex (4,8,9),true,(119521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[72, 84, 99, 104, 26, 114, 22],⟨areaIndex (0,7,8),true,(122641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 34, 96, 97, 98, 11],⟨areaIndex (2,5,7),true,(13317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 35, 97, 98, 46, 91],⟨areaIndex (3,5,7),false,(652391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 36, 98, 99, 73, 46],⟨areaIndex (4,5,7),false,(496191/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(496191/1000000)⟩, ⟨areaIndex (3,5,7),false,(652391/1000000)⟩, ⟨areaIndex (2,5,7),true,(13317/100000)⟩,
   ⟨areaIndex (0,7,8),true,(122641/1000000)⟩, ⟨areaIndex (4,8,9),true,(119521/1000000)⟩, ⟨areaIndex (2,3,8),false,(612763/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(161291/250000)⟩, ⟨areaIndex (1,2,8),true,(94479/500000)⟩, ⟨areaIndex (1,2,7),true,(122321/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(348281/500000)⟩, ⟨areaIndex (1,2,5),true,(151329/500000)⟩, ⟨areaIndex (3,5,9),true,(335669/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 16, 95, 100, 124, 123, 30],⟨areaIndex (0,1,7),true,(2137/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 85, 17, 91, 124, 122, 0],⟨areaIndex (0,1,8),true,(106129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 86, 18, 92, 103, 4],⟨areaIndex (2,5,8),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 87, 89, 90, 27, 13, 11],⟨areaIndex (1,2,8),true,(40527/200000)⟩⟩,
   .regular ⟨.polynomial 25,[120, 7, 90],⟨areaIndex (0,4,7),true,(308641/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 118, 86],⟨areaIndex (0,8,9),true,(308641/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 114, 106],⟨areaIndex (1,2,3),true,(308321/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 113, 105],⟨areaIndex (1,2,4),true,(77727/200000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 5, 95],⟨areaIndex (2,4,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 31,[110, 108, 109, 0, 18],⟨areaIndex (2,5,7),true,(66617/500000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 94, 0, 100, 11],⟨areaIndex (2,5,8),true,(29481/250000)⟩⟩, .regular ⟨.polynomial 6,[80, 24, 126, 121, 86],⟨areaIndex (0,2,9),true,(52331/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(52331/500000)⟩, ⟨areaIndex (2,5,8),true,(29481/250000)⟩, ⟨areaIndex (2,5,7),true,(66617/500000)⟩,
   ⟨areaIndex (2,4,5),true,(60783/200000)⟩, ⟨areaIndex (1,2,4),true,(77727/200000)⟩, ⟨areaIndex (1,2,3),true,(308321/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(308641/1000000)⟩, ⟨areaIndex (0,4,7),true,(308641/1000000)⟩, ⟨areaIndex (1,2,8),true,(40527/200000)⟩,
   ⟨areaIndex (2,5,8),true,(23583/200000)⟩, ⟨areaIndex (0,1,8),true,(106129/1000000)⟩, ⟨areaIndex (0,1,7),true,(2137/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[127, 93, 125, 16, 18],⟨areaIndex (4,7,9),true,(29317/250000)⟩⟩, .regular ⟨.polynomial 8,[25, 111, 97, 115, 103, 112, 87],⟨areaIndex (3,7,8),true,(23017/200000)⟩⟩,
   .regular ⟨.polynomial 9,[104, 27, 96, 116, 25, 112, 88],⟨areaIndex (3,8,9),true,(75893/500000)⟩⟩, .regular ⟨.polynomial 18,[113, 4, 102],⟨areaIndex (2,4,5),true,(75981/250000)⟩⟩,
   .regular ⟨.polynomial 19,[115, 110, 3],⟨areaIndex (2,4,9),true,(75817/250000)⟩⟩, .regular ⟨.polynomial 21,[107, 2, 99],⟨areaIndex (3,5,9),true,(168893/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (1,2,5),true,(308321/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(174019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[99, 7, 133, 15, 144, 12, 130],⟨areaIndex (1,2,7),true,(62119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[98, 119, 127, 17, 90, 9, 100],⟨areaIndex (0,8,9),false,(64511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[99, 120, 128, 18, 127, 5],⟨areaIndex (4,8,9),true,(7471/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[99, 111, 126, 131, 21, 141, 17],⟨areaIndex (0,7,8),true,(123223/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(123223/1000000)⟩, ⟨areaIndex (4,8,9),true,(7471/62500)⟩, ⟨areaIndex (0,8,9),false,(64511/100000)⟩,
   ⟨areaIndex (1,2,7),true,(62119/500000)⟩, ⟨areaIndex (2,3,4),false,(174019/250000)⟩, ⟨areaIndex (1,2,5),true,(308321/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(168893/500000)⟩, ⟨areaIndex (2,4,9),true,(75817/250000)⟩, ⟨areaIndex (2,4,5),true,(75981/250000)⟩,
   ⟨areaIndex (3,8,9),true,(75893/500000)⟩, ⟨areaIndex (3,7,8),true,(23017/200000)⟩, ⟨areaIndex (4,7,9),true,(29317/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 61, 123, 124, 125, 8],⟨areaIndex (2,5,7),true,(8333/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 62, 124, 125, 73, 118],⟨areaIndex (3,5,7),false,(326107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 63, 125, 126, 100, 73],⟨areaIndex (4,5,7),false,(62013/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 111, 13, 117, 128, 2],⟨areaIndex (2,5,8),true,(117969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 112, 114, 115, 20, 9, 7],⟨areaIndex (1,2,8),true,(20831/100000)⟩⟩, .regular ⟨.polynomial 25,[145, 5, 115],⟨areaIndex (0,4,7),true,(309223/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 138, 130],⟨areaIndex (1,2,3),true,(155119/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 137, 129],⟨areaIndex (1,2,4),true,(39431/100000)⟩⟩,
   .regular ⟨.polynomial 29,[130, 4, 119],⟨areaIndex (2,4,5),true,(303969/1000000)⟩⟩, .regular ⟨.polynomial 31,[134, 132, 133, 0, 13],⟨areaIndex (2,5,7),true,(66667/500000)⟩⟩,
   .regular ⟨.polynomial 32,[135, 118, 0, 124, 8],⟨areaIndex (2,5,8),true,(11797/100000)⟩⟩, .regular ⟨.polynomial 7,[150, 116, 148, 12, 13],⟨areaIndex (4,7,9),true,(733/6250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(733/6250)⟩, ⟨areaIndex (2,5,8),true,(11797/100000)⟩, ⟨areaIndex (2,5,7),true,(66667/500000)⟩,
   ⟨areaIndex (2,4,5),true,(303969/1000000)⟩, ⟨areaIndex (1,2,4),true,(39431/100000)⟩, ⟨areaIndex (1,2,3),true,(155119/500000)⟩,
   ⟨areaIndex (0,4,7),true,(309223/1000000)⟩, ⟨areaIndex (1,2,8),true,(20831/100000)⟩, ⟨areaIndex (2,5,8),true,(117969/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(62013/125000)⟩, ⟨areaIndex (3,5,7),false,(326107/500000)⟩, ⟨areaIndex (2,5,7),true,(8333/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[126, 19, 118, 138, 18, 134, 110],⟨areaIndex (3,8,9),true,(152121/1000000)⟩⟩, .regular ⟨.polynomial 18,[135, 2, 124],⟨areaIndex (2,4,5),true,(30397/100000)⟩⟩,
   .regular ⟨.polynomial 19,[137, 132, 2],⟨areaIndex (2,4,9),true,(3791/12500)⟩⟩, .regular ⟨.polynomial 21,[129, 2, 121],⟨areaIndex (3,5,9),true,(338121/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(155119/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(69603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[121, 6, 155, 12, 166, 10, 152],⟨areaIndex (1,2,7),true,(62419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[120, 141, 149, 14, 148, 4],⟨areaIndex (4,8,9),true,(119537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 81, 143, 144, 118, 91],⟨areaIndex (4,5,7),false,(15503/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 129, 131, 132, 13, 4, 2],⟨areaIndex (1,2,8),true,(210109/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[115, 7, 161, 156, 121],⟨areaIndex (0,2,9),true,(26169/250000)⟩⟩, .regular ⟨.polynomial 9,[137, 8, 129, 149, 7, 145, 121],⟨areaIndex (3,8,9),true,(152173/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(152173/1000000)⟩, ⟨areaIndex (0,2,9),true,(26169/250000)⟩, ⟨areaIndex (1,2,8),true,(210109/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(15503/31250)⟩, ⟨areaIndex (4,8,9),true,(119537/1000000)⟩, ⟨areaIndex (1,2,7),true,(62419/500000)⟩,
   ⟨areaIndex (2,3,4),false,(69603/100000)⟩, ⟨areaIndex (1,2,5),true,(155119/500000)⟩, ⟨areaIndex (3,5,9),true,(338121/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3791/12500)⟩, ⟨areaIndex (2,4,5),true,(30397/100000)⟩, ⟨areaIndex (3,8,9),true,(152121/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[138, 0, 130],⟨areaIndex (3,5,9),true,(338173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[126, 147, 155, 3, 118, 2, 128],⟨areaIndex (0,8,9),false,(161277/250000)⟩⟩,
   .regular ⟨.polynomial 7,[165, 131, 163, 6, 0],⟨areaIndex (4,7,9),true,(117281/1000000)⟩⟩, .regular ⟨.polynomial 9,[141, 12, 133, 153, 2, 149, 125],⟨areaIndex (3,8,9),true,(7609/50000)⟩⟩,
   .regular ⟨.polynomial 19,[151, 146, 1],⟨areaIndex (2,4,9),true,(303281/1000000)⟩⟩, .regular ⟨.polynomial 21,[143, 1, 135],⟨areaIndex (3,5,9),true,(16909/50000)⟩⟩,
   .regular ⟨.polynomial 9,[144, 1, 136, 156, 0, 152, 128],⟨areaIndex (3,8,9),true,(76091/500000)⟩⟩, .regular ⟨.polynomial 21,[145, 0, 137],⟨areaIndex (3,5,9),true,(169091/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(169091/500000)⟩, ⟨areaIndex (3,8,9),true,(76091/500000)⟩, ⟨areaIndex (3,5,9),true,(16909/50000)⟩,
   ⟨areaIndex (2,4,9),true,(303281/1000000)⟩, ⟨areaIndex (3,8,9),true,(7609/50000)⟩, ⟨areaIndex (4,7,9),true,(117281/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(161277/250000)⟩, ⟨areaIndex (3,5,9),true,(338173/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(169091/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlStage1
