module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((206651/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11329/50000),(7533/10000)), ((119863/1000000),(667273/1000000)), ((30113/125000),(907/1000)), ((35959/100000),(907/1000)), ((593371/1000000),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(224012190193/250000000000)⟩, ⟨areaIndex (2,4,9),false,(408468766501/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,9),false,(33140515317/40000000000)⟩, ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (224012190193/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (408468766501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (33140515317/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (87759157513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 4 0 3 8 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 9 1 3 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 1 2 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 9 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,4,8,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,4,8,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,3,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,2,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,7) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 7 1 3 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 1 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 4 3 5 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (2,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 7 2 3 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 36, 21],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[47, 39, 44, 43, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 36, 42, 38, 1],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 3,[1, 22, 42, 35, 7],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 17, 39, 32, 5],⟨areaIndex (1,4,8),true,(55383/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 40, 22, 62, 55, 0, 10],⟨areaIndex (0,8,9),true,(2367/25000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 49, 1, 37, 45, 33, 11],⟨areaIndex (2,8,9),true,(10823/100000)⟩⟩, .regular ⟨.polynomial 7,[53, 26, 35, 48, 51, 30, 9],⟨areaIndex (1,4,8),true,(12109/100000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 55, 60, 41, 64, 26, 19],⟨areaIndex (5,7,9),true,(22593/200000)⟩⟩, .regular ⟨.polynomial 9,[57, 3, 22],⟨areaIndex (0,4,9),true,(7017/25000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 2, 31],⟨areaIndex (1,3,8),false,(136043/200000)⟩⟩, .regular ⟨.polynomial 11,[3, 14, 24],⟨areaIndex (1,8,9),false,(136043/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(136043/200000)⟩, ⟨areaIndex (1,3,8),false,(136043/200000)⟩, ⟨areaIndex (0,4,9),true,(7017/25000)⟩,
   ⟨areaIndex (5,7,9),true,(22593/200000)⟩, ⟨areaIndex (1,4,8),true,(12109/100000)⟩, ⟨areaIndex (2,8,9),true,(10823/100000)⟩,
   ⟨areaIndex (0,8,9),true,(2367/25000)⟩, ⟨areaIndex (1,4,8),true,(55383/500000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 40, 33],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 6, 26],⟨areaIndex (2,4,9),true,(29423/100000)⟩⟩,
   .regular ⟨.polynomial 14,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 14,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩, .regular ⟨.polynomial 15,[47],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[28, 51, 65, 73, 69, 57, 35],⟨areaIndex (3,7,8),true,(56939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[28, 40, 67, 70, 66, 37, 33],⟨areaIndex (7,8,9),true,(56689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 44, 54, 65, 57, 50, 36],⟨areaIndex (4,5,7),true,(59629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[26, 43, 18, 61, 64, 52, 7],⟨areaIndex (2,7,9),true,(56963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[27, 43, 14, 61, 78, 74, 71],⟨areaIndex (0,5,8),true,(14773/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[12, 4, 57, 63, 79, 75, 0],⟨areaIndex (0,5,7),true,(121873/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(121873/1000000)⟩, ⟨areaIndex (0,5,8),true,(14773/125000)⟩, ⟨areaIndex (2,7,9),true,(56963/500000)⟩,
   ⟨areaIndex (4,5,7),true,(59629/500000)⟩, ⟨areaIndex (7,8,9),true,(56689/500000)⟩, ⟨areaIndex (3,7,8),true,(56939/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(29423/100000)⟩, ⟨areaIndex (2,3,4),true,(391051/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[13, 5, 58, 64, 66, 16],⟨areaIndex (1,4,7),true,(1393/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 5, 58, 59, 82, 73, 15],⟨areaIndex (0,4,7),true,(4831/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 47, 54, 22, 34, 33],⟨areaIndex (1,2,8),false,(332621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[12, 46, 52, 23, 25, 31],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 7, 54, 57, 10, 12],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[29, 20, 7, 55, 87, 85, 83],⟨areaIndex (0,1,7),true,(7019/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 45, 11, 51, 82, 79, 6],⟨areaIndex (0,5,8),true,(64749/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 46, 12, 52, 73, 6],⟨areaIndex (1,4,8),true,(34203/250000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 13],⟨areaIndex (2,3,5),true,(11152/15625)⟩⟩, .regular ⟨.polynomial 17,[84, 2, 52],⟨areaIndex (0,3,5),true,(157749/500000)⟩⟩,
   .regular ⟨.polynomial 18,[79, 9, 63],⟨areaIndex (1,2,4),true,(1859/6250)⟩⟩, .regular ⟨.polynomial 19,[75, 69, 16],⟨areaIndex (1,3,8),true,(149939/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(149939/500000)⟩, ⟨areaIndex (1,2,4),true,(1859/6250)⟩, ⟨areaIndex (0,3,5),true,(157749/500000)⟩,
   ⟨areaIndex (2,3,5),true,(11152/15625)⟩, ⟨areaIndex (1,4,8),true,(34203/250000)⟩, ⟨areaIndex (0,5,8),true,(64749/500000)⟩,
   ⟨areaIndex (0,1,7),true,(7019/62500)⟩, ⟨areaIndex (3,4,7),false,(136877/250000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩,
   ⟨areaIndex (1,2,8),false,(332621/500000)⟩, ⟨areaIndex (0,4,7),true,(4831/40000)⟩, ⟨areaIndex (1,4,7),true,(1393/12500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[65, 62, 15],⟨areaIndex (2,4,5),true,(152629/500000)⟩⟩, .regular ⟨.polynomial 21,[56, 18, 49],⟨areaIndex (3,5,7),true,(149939/500000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 76, 81, 80, 41],⟨areaIndex (1,2,3),true,(103101/1000000)⟩⟩, .regular ⟨.polynomial 2,[81, 73, 79, 7, 11],⟨areaIndex (1,4,7),true,(134683/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 66, 7, 69, 23],⟨areaIndex (2,3,7),true,(42181/250000)⟩⟩, .regular ⟨.polynomial 23,[2, 61, 83, 72, 23],⟨areaIndex (1,3,9),true,(3213/31250)⟩⟩,
   .regular ⟨.polynomial 3,[3, 61, 6, 9, 46],⟨areaIndex (2,3,8),true,(225839/1000000)⟩⟩, .regular ⟨.polynomial 24,[85, 62, 7, 66, 47],⟨areaIndex (3,4,8),true,(23337/250000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 59, 4, 0, 15],⟨areaIndex (1,4,8),true,(70423/500000)⟩⟩, .regular ⟨.polynomial 26,[87, 92, 65, 15, 3, 19, 48],⟨areaIndex (0,3,7),true,(97733/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[87, 74, 65, 11, 10, 9, 28],⟨areaIndex (1,5,8),true,(127423/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 75, 28, 10, 66, 76, 29],⟨areaIndex (5,7,8),true,(9889/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(9889/100000)⟩, ⟨areaIndex (1,5,8),true,(127423/500000)⟩, ⟨areaIndex (0,3,7),true,(97733/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(70423/500000)⟩, ⟨areaIndex (3,4,8),true,(23337/250000)⟩, ⟨areaIndex (2,3,8),true,(225839/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3213/31250)⟩, ⟨areaIndex (2,3,7),true,(42181/250000)⟩, ⟨areaIndex (1,4,7),true,(134683/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(103101/1000000)⟩, ⟨areaIndex (3,5,7),true,(149939/500000)⟩, ⟨areaIndex (2,4,5),true,(152629/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[18, 2, 88],⟨areaIndex (0,1,3),true,(303037/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 77, 5],⟨areaIndex (2,3,4),true,(412187/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[76, 74, 2],⟨areaIndex (2,5,8),true,(28489/100000)⟩⟩, .regular ⟨.polynomial 31,[70, 32, 3],⟨areaIndex (3,5,7),true,(38221/125000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [96, 24] ⟨areaIndex (1,2,3),true,(6127/50000)⟩, .regular ⟨.polynomial 14,[20],⟨areaIndex (3,4,5),false,(4473/15625)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(587813/1000000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (2,3,4),false,(347371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[66, 89, 103, 26, 107, 20, 73],⟨areaIndex (3,7,8),true,(116221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[30, 81, 91, 102, 94, 20, 73],⟨areaIndex (4,5,7),true,(3889/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[62, 77, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(45533/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 2, 93, 99, 115, 25, 28],⟨areaIndex (0,5,7),true,(26997/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(26997/200000)⟩, ⟨areaIndex (2,3,8),true,(45533/200000)⟩, ⟨areaIndex (4,5,7),true,(3889/31250)⟩,
   ⟨areaIndex (3,7,8),true,(116221/1000000)⟩, ⟨areaIndex (2,3,4),false,(347371/500000)⟩, ⟨areaIndex (2,4,5),false,(587813/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(4473/15625)⟩, ⟨areaIndex (1,2,3),true,(6127/50000)⟩, ⟨areaIndex (3,5,7),true,(38221/125000)⟩,
   ⟨areaIndex (2,5,8),true,(28489/100000)⟩, ⟨areaIndex (2,3,4),true,(412187/1000000)⟩, ⟨areaIndex (0,1,3),true,(303037/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 3, 94, 100, 102, 15],⟨areaIndex (1,4,7),true,(135337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 17, 89, 2, 69, 68],⟨areaIndex (1,2,8),false,(660671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[47, 10, 88, 21, 120, 13, 118],⟨areaIndex (0,1,7),true,(14317/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[48, 82, 12, 4, 10, 67],⟨areaIndex (1,3,8),false,(70633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 90, 93, 8, 10],⟨areaIndex (3,4,7),false,(520199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 80, 8, 21, 31, 114, 5],⟨areaIndex (0,5,8),true,(140311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 81, 9, 22, 108, 5],⟨areaIndex (1,4,8),true,(148357/1000000)⟩⟩, .regular ⟨.polynomial 33,[101, 19],⟨areaIndex (1,3,5),true,(34937/50000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 11],⟨areaIndex (2,3,5),true,(716071/1000000)⟩⟩, .regular ⟨.polynomial 17,[120, 3, 88],⟨areaIndex (0,3,5),true,(326311/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[115, 9, 99],⟨areaIndex (1,2,4),true,(321337/1000000)⟩⟩, .regular ⟨.polynomial 19,[111, 105, 14],⟨areaIndex (1,3,8),true,(302221/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(302221/1000000)⟩, ⟨areaIndex (1,2,4),true,(321337/1000000)⟩, ⟨areaIndex (0,3,5),true,(326311/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(716071/1000000)⟩, ⟨areaIndex (1,3,5),true,(34937/50000)⟩, ⟨areaIndex (1,4,8),true,(148357/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(140311/1000000)⟩, ⟨areaIndex (3,4,7),false,(520199/1000000)⟩, ⟨areaIndex (1,3,8),false,(70633/125000)⟩,
   ⟨areaIndex (0,1,7),true,(14317/125000)⟩, ⟨areaIndex (1,2,8),false,(660671/1000000)⟩, ⟨areaIndex (1,4,7),true,(135337/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 34,[13, 100, 28],⟨areaIndex (2,3,4),true,(414013/1000000)⟩⟩, .regular ⟨.polynomial 20,[102, 99, 15],⟨areaIndex (2,4,5),true,(19403/62500)⟩⟩,
   .regular ⟨.polynomial 21,[93, 17, 26],⟨areaIndex (3,5,7),true,(308111/1000000)⟩⟩, .regular ⟨.polynomial 2,[117, 109, 115, 8, 11],⟨areaIndex (1,4,7),true,(138637/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 102, 7, 105, 21],⟨areaIndex (2,3,7),true,(89397/500000)⟩⟩, .regular ⟨.polynomial 3,[24, 96, 5, 8, 81],⟨areaIndex (2,3,8),true,(230069/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[120, 97, 6, 101, 82],⟨areaIndex (3,4,8),true,(1462/15625)⟩⟩, .regular ⟨.polynomial 35,[10, 99, 110, 102, 23],⟨areaIndex (3,5,9),true,(6769/62500)⟩⟩,
   .regular ⟨.polynomial 25,[122, 95, 4, 1, 15],⟨areaIndex (1,4,8),true,(9313/62500)⟩⟩, .regular ⟨.polynomial 36,[12, 128, 1, 134, 112, 21, 81],⟨areaIndex (0,3,7),true,(99571/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 110, 101, 11, 10, 8, 26],⟨areaIndex (1,5,8),true,(135799/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 111, 26, 9, 102, 112, 27],⟨areaIndex (5,7,8),true,(105627/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105627/1000000)⟩, ⟨areaIndex (1,5,8),true,(135799/500000)⟩, ⟨areaIndex (0,3,7),true,(99571/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(9313/62500)⟩, ⟨areaIndex (3,5,9),true,(6769/62500)⟩, ⟨areaIndex (3,4,8),true,(1462/15625)⟩,
   ⟨areaIndex (2,3,8),true,(230069/1000000)⟩, ⟨areaIndex (2,3,7),true,(89397/500000)⟩, ⟨areaIndex (1,4,7),true,(138637/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308111/1000000)⟩, ⟨areaIndex (2,4,5),true,(19403/62500)⟩, ⟨areaIndex (2,3,4),true,(414013/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[21, 2, 124],⟨areaIndex (0,1,3),true,(307107/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 113, 6],⟨areaIndex (2,3,4),true,(416637/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[112, 110, 2],⟨areaIndex (2,5,8),true,(291627/1000000)⟩⟩, .regular ⟨.polynomial 31,[106, 30, 3],⟨areaIndex (3,5,7),true,(9839/31250)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [132, 24] ⟨areaIndex (1,2,3),true,(124891/1000000)⟩, .regular ⟨.polynomial 14,[20],⟨areaIndex (3,4,5),false,(283929/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(583363/1000000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (2,3,4),false,(43097/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[102, 125, 139, 29, 143, 20, 109],⟨areaIndex (3,7,8),true,(29121/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 117, 127, 138, 130, 19, 109],⟨areaIndex (4,5,7),true,(31349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[98, 113, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(23029/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 2, 129, 135, 151, 25, 29],⟨areaIndex (0,5,7),true,(27837/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(27837/200000)⟩, ⟨areaIndex (2,3,8),true,(23029/100000)⟩, ⟨areaIndex (4,5,7),true,(31349/250000)⟩,
   ⟨areaIndex (3,7,8),true,(29121/250000)⟩, ⟨areaIndex (2,3,4),false,(43097/62500)⟩, ⟨areaIndex (2,4,5),false,(583363/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(283929/1000000)⟩, ⟨areaIndex (1,2,3),true,(124891/1000000)⟩, ⟨areaIndex (3,5,7),true,(9839/31250)⟩,
   ⟨areaIndex (2,5,8),true,(291627/1000000)⟩, ⟨areaIndex (2,3,4),true,(416637/1000000)⟩, ⟨areaIndex (0,1,3),true,(307107/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 3, 130, 136, 138, 15],⟨areaIndex (1,4,7),true,(17343/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 18, 125, 2, 105, 104],⟨areaIndex (1,2,8),false,(659557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[83, 10, 124, 21, 156, 13, 154],⟨areaIndex (0,1,7),true,(114953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[84, 118, 12, 4, 10, 103],⟨areaIndex (1,3,8),false,(139367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 126, 129, 8, 10],⟨areaIndex (3,4,7),false,(514959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 116, 8, 22, 31, 150, 5],⟨areaIndex (0,5,8),true,(143527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 117, 9, 23, 144, 5],⟨areaIndex (1,4,8),true,(9409/62500)⟩⟩, .regular ⟨.polynomial 33,[137, 19],⟨areaIndex (1,3,5),true,(705477/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[128, 11],⟨areaIndex (2,3,5),true,(358167/500000)⟩⟩, .regular ⟨.polynomial 17,[156, 3, 124],⟨areaIndex (0,3,5),true,(329527/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[151, 9, 135],⟨areaIndex (1,2,4),true,(40593/125000)⟩⟩, .regular ⟨.polynomial 19,[147, 141, 14],⟨areaIndex (1,3,8),true,(75621/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(75621/250000)⟩, ⟨areaIndex (1,2,4),true,(40593/125000)⟩, ⟨areaIndex (0,3,5),true,(329527/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(358167/500000)⟩, ⟨areaIndex (1,3,5),true,(705477/1000000)⟩, ⟨areaIndex (1,4,8),true,(9409/62500)⟩,
   ⟨areaIndex (0,5,8),true,(143527/1000000)⟩, ⟨areaIndex (3,4,7),false,(514959/1000000)⟩, ⟨areaIndex (1,3,8),false,(139367/250000)⟩,
   ⟨areaIndex (0,1,7),true,(114953/1000000)⟩, ⟨areaIndex (1,2,8),false,(659557/1000000)⟩, ⟨areaIndex (1,4,7),true,(17343/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[13, 136, 29],⟨areaIndex (2,3,4),true,(208429/500000)⟩⟩, .regular ⟨.polynomial 20,[138, 135, 15],⟨areaIndex (2,4,5),true,(77849/250000)⟩⟩,
   .regular ⟨.polynomial 21,[129, 17, 26],⟨areaIndex (3,5,7),true,(315111/1000000)⟩⟩, .regular ⟨.polynomial 2,[153, 145, 151, 8, 11],⟨areaIndex (1,4,7),true,(140891/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 138, 7, 141, 21],⟨areaIndex (2,3,7),true,(180653/1000000)⟩⟩, .regular ⟨.polynomial 3,[24, 132, 5, 8, 117],⟨areaIndex (2,3,8),true,(1441/6250)⟩⟩,
   .regular ⟨.polynomial 24,[156, 133, 6, 137, 118],⟨areaIndex (3,4,8),true,(11699/125000)⟩⟩, .regular ⟨.polynomial 35,[10, 135, 146, 138, 23],⟨areaIndex (3,5,9),true,(21831/200000)⟩⟩,
   .regular ⟨.polynomial 25,[158, 131, 4, 1, 15],⟨areaIndex (1,4,8),true,(7547/50000)⟩⟩, .regular ⟨.polynomial 36,[12, 164, 1, 170, 148, 21, 117],⟨areaIndex (0,3,7),true,(50061/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 146, 137, 11, 10, 8, 26],⟨areaIndex (1,5,8),true,(55109/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 147, 26, 9, 138, 148, 27],⟨areaIndex (5,7,8),true,(21529/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(21529/200000)⟩, ⟨areaIndex (1,5,8),true,(55109/200000)⟩, ⟨areaIndex (0,3,7),true,(50061/500000)⟩,
   ⟨areaIndex (1,4,8),true,(7547/50000)⟩, ⟨areaIndex (3,5,9),true,(21831/200000)⟩, ⟨areaIndex (3,4,8),true,(11699/125000)⟩,
   ⟨areaIndex (2,3,8),true,(1441/6250)⟩, ⟨areaIndex (2,3,7),true,(180653/1000000)⟩, ⟨areaIndex (1,4,7),true,(140891/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(315111/1000000)⟩, ⟨areaIndex (2,4,5),true,(77849/250000)⟩, ⟨areaIndex (2,3,4),true,(208429/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[21, 2, 160],⟨areaIndex (0,1,3),true,(12323/40000)⟩⟩, .regular ⟨.polynomial 12,[7, 149, 6],⟨areaIndex (2,3,4),true,(6518/15625)⟩⟩,
   .regular ⟨.polynomial 30,[148, 146, 2],⟨areaIndex (2,5,8),true,(58729/200000)⟩⟩, .regular ⟨.polynomial 31,[142, 30, 3],⟨areaIndex (3,5,7),true,(317129/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [168, 24] ⟨areaIndex (1,2,3),true,(126963/1000000)⟩, .regular ⟨.polynomial 14,[20],⟨areaIndex (3,4,5),false,(141833/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(9107/15625)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (2,3,4),false,(172151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[138, 161, 175, 29, 179, 20, 145],⟨areaIndex (3,7,8),true,(58257/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 153, 163, 174, 166, 19, 145],⟨areaIndex (4,5,7),true,(7849/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[134, 149, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(46151/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 2, 165, 171, 187, 25, 29],⟨areaIndex (0,5,7),true,(140887/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(140887/1000000)⟩, ⟨areaIndex (2,3,8),true,(46151/200000)⟩, ⟨areaIndex (4,5,7),true,(7849/62500)⟩,
   ⟨areaIndex (3,7,8),true,(58257/500000)⟩, ⟨areaIndex (2,3,4),false,(172151/250000)⟩, ⟨areaIndex (2,4,5),false,(9107/15625)⟩,
   ⟨areaIndex (3,4,5),false,(141833/500000)⟩, ⟨areaIndex (1,2,3),true,(126963/1000000)⟩, ⟨areaIndex (3,5,7),true,(317129/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58729/200000)⟩, ⟨areaIndex (2,3,4),true,(6518/15625)⟩, ⟨areaIndex (0,1,3),true,(12323/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 3, 166, 172, 174, 15],⟨areaIndex (1,4,7),true,(140957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 18, 161, 2, 141, 140],⟨areaIndex (1,2,8),false,(659369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[119, 10, 160, 21, 192, 13, 190],⟨areaIndex (0,1,7),true,(28763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[120, 154, 12, 4, 10, 139],⟨areaIndex (1,3,8),false,(555053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 162, 165, 8, 10],⟨areaIndex (3,4,7),false,(514117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 152, 8, 22, 31, 186, 5],⟨areaIndex (0,5,8),true,(144503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 153, 9, 23, 180, 5],⟨areaIndex (1,4,8),true,(151199/1000000)⟩⟩, .regular ⟨.polynomial 33,[173, 19],⟨areaIndex (1,3,5),true,(141499/200000)⟩⟩,
   .regular ⟨.polynomial 16,[164, 11],⟨areaIndex (2,3,5),true,(179091/250000)⟩⟩, .regular ⟨.polynomial 17,[192, 3, 160],⟨areaIndex (0,3,5),true,(330503/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[187, 9, 171],⟨areaIndex (1,2,4),true,(326957/1000000)⟩⟩, .regular ⟨.polynomial 19,[183, 177, 14],⟨areaIndex (1,3,8),true,(151257/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(151257/500000)⟩, ⟨areaIndex (1,2,4),true,(326957/1000000)⟩, ⟨areaIndex (0,3,5),true,(330503/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(179091/250000)⟩, ⟨areaIndex (1,3,5),true,(141499/200000)⟩, ⟨areaIndex (1,4,8),true,(151199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(144503/1000000)⟩, ⟨areaIndex (3,4,7),false,(514117/1000000)⟩, ⟨areaIndex (1,3,8),false,(555053/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28763/250000)⟩, ⟨areaIndex (1,2,8),false,(659369/1000000)⟩, ⟨areaIndex (1,4,7),true,(140957/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[13, 172, 29],⟨areaIndex (2,3,4),true,(417347/1000000)⟩⟩, .regular ⟨.polynomial 20,[174, 171, 15],⟨areaIndex (2,4,5),true,(9737/31250)⟩⟩,
   .regular ⟨.polynomial 21,[165, 17, 26],⟨areaIndex (3,5,7),true,(317159/1000000)⟩⟩, .regular ⟨.polynomial 2,[189, 181, 187, 8, 11],⟨areaIndex (1,4,7),true,(70807/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 174, 7, 177, 21],⟨areaIndex (2,3,7),true,(5653/31250)⟩⟩, .regular ⟨.polynomial 3,[24, 168, 5, 8, 153],⟨areaIndex (2,3,8),true,(115393/500000)⟩⟩,
   .regular ⟨.polynomial 24,[192, 169, 6, 173, 154],⟨areaIndex (3,4,8),true,(18719/200000)⟩⟩, .regular ⟨.polynomial 35,[10, 171, 182, 174, 23],⟨areaIndex (3,5,9),true,(109309/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[194, 167, 4, 1, 15],⟨areaIndex (1,4,8),true,(3783/25000)⟩⟩, .regular ⟨.polynomial 36,[12, 200, 1, 206, 184, 21, 153],⟨areaIndex (0,3,7),true,(50159/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 182, 173, 11, 10, 8, 26],⟨areaIndex (1,5,8),true,(17287/62500)⟩⟩, .regular ⟨.polynomial 28,[8, 183, 26, 9, 174, 184, 27],⟨areaIndex (5,7,8),true,(21623/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(21623/200000)⟩, ⟨areaIndex (1,5,8),true,(17287/62500)⟩, ⟨areaIndex (0,3,7),true,(50159/500000)⟩,
   ⟨areaIndex (1,4,8),true,(3783/25000)⟩, ⟨areaIndex (3,5,9),true,(109309/1000000)⟩, ⟨areaIndex (3,4,8),true,(18719/200000)⟩,
   ⟨areaIndex (2,3,8),true,(115393/500000)⟩, ⟨areaIndex (2,3,7),true,(5653/31250)⟩, ⟨areaIndex (1,4,7),true,(70807/500000)⟩,
   ⟨areaIndex (3,5,7),true,(317159/1000000)⟩, ⟨areaIndex (2,4,5),true,(9737/31250)⟩, ⟨areaIndex (2,3,4),true,(417347/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[21, 2, 196],⟨areaIndex (0,1,3),true,(30837/100000)⟩⟩, .regular ⟨.polynomial 12,[7, 185, 6],⟨areaIndex (2,3,4),true,(417381/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[184, 182, 2],⟨areaIndex (2,5,8),true,(58823/200000)⟩⟩, .regular ⟨.polynomial 31,[178, 30, 3],⟨areaIndex (3,5,7),true,(317629/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [204, 24] ⟨areaIndex (1,2,3),true,(127621/1000000)⟩, .regular ⟨.polynomial 14,[20],⟨areaIndex (3,4,5),false,(70909/250000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(582619/1000000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (2,3,4),false,(21513/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[174, 197, 211, 29, 215, 20, 181],⟨areaIndex (3,7,8),true,(116517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 189, 199, 210, 202, 19, 181],⟨areaIndex (4,5,7),true,(6281/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[170, 185, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(3607/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 2, 201, 207, 223, 25, 29],⟨areaIndex (0,5,7),true,(141423/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(141423/1000000)⟩, ⟨areaIndex (2,3,8),true,(3607/15625)⟩, ⟨areaIndex (4,5,7),true,(6281/50000)⟩,
   ⟨areaIndex (3,7,8),true,(116517/1000000)⟩, ⟨areaIndex (2,3,4),false,(21513/31250)⟩, ⟨areaIndex (2,4,5),false,(582619/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(70909/250000)⟩, ⟨areaIndex (1,2,3),true,(127621/1000000)⟩, ⟨areaIndex (3,5,7),true,(317629/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58823/200000)⟩, ⟨areaIndex (2,3,4),true,(417381/1000000)⟩, ⟨areaIndex (0,1,3),true,(30837/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 3, 202, 208, 210, 15],⟨areaIndex (1,4,7),true,(70817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 18, 197, 2, 177, 176],⟨areaIndex (1,2,8),false,(329667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[155, 10, 196, 21, 228, 13, 226],⟨areaIndex (0,1,7),true,(115083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[156, 190, 12, 4, 10, 175],⟨areaIndex (1,3,8),false,(69309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 198, 201, 8, 10],⟨areaIndex (3,4,7),false,(128479/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 188, 8, 22, 31, 222, 5],⟨areaIndex (0,5,8),true,(72399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 189, 9, 23, 216, 5],⟨areaIndex (1,4,8),true,(151383/1000000)⟩⟩, .regular ⟨.polynomial 33,[209, 19],⟨areaIndex (1,3,5),true,(141593/200000)⟩⟩,
   .regular ⟨.polynomial 16,[200, 11],⟨areaIndex (2,3,5),true,(716367/1000000)⟩⟩, .regular ⟨.polynomial 17,[228, 3, 196],⟨areaIndex (0,3,5),true,(165399/500000)⟩⟩,
   .regular ⟨.polynomial 18,[223, 9, 207],⟨areaIndex (1,2,4),true,(163817/500000)⟩⟩, .regular ⟨.polynomial 19,[219, 213, 14],⟨areaIndex (1,3,8),true,(302517/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(302517/1000000)⟩, ⟨areaIndex (1,2,4),true,(163817/500000)⟩, ⟨areaIndex (0,3,5),true,(165399/500000)⟩,
   ⟨areaIndex (2,3,5),true,(716367/1000000)⟩, ⟨areaIndex (1,3,5),true,(141593/200000)⟩, ⟨areaIndex (1,4,8),true,(151383/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(72399/500000)⟩, ⟨areaIndex (3,4,7),false,(128479/250000)⟩, ⟨areaIndex (1,3,8),false,(69309/125000)⟩,
   ⟨areaIndex (0,1,7),true,(115083/1000000)⟩, ⟨areaIndex (1,2,8),false,(329667/500000)⟩, ⟨areaIndex (1,4,7),true,(70817/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[209, 206, 14],⟨areaIndex (2,4,5),true,(15581/50000)⟩⟩, .regular ⟨.polynomial 21,[200, 16, 25],⟨areaIndex (3,5,7),true,(4963/15625)⟩⟩,
   .regular ⟨.polynomial 2,[224, 216, 222, 7, 10],⟨areaIndex (1,4,7),true,(141793/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 202, 3, 6, 187],⟨areaIndex (2,3,8),true,(230851/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[226, 203, 4, 207, 188],⟨areaIndex (3,4,8),true,(23399/250000)⟩⟩, .regular ⟨.polynomial 25,[227, 200, 2, 0, 12],⟨areaIndex (1,4,8),true,(37853/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 214, 205, 7, 6, 5, 22],⟨areaIndex (1,5,8),true,(276839/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 215, 22, 6, 206, 216, 23],⟨areaIndex (5,7,8),true,(13527/125000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 216, 3],⟨areaIndex (2,3,4),true,(417447/1000000)⟩⟩, .regular ⟨.polynomial 30,[215, 213, 1],⟨areaIndex (2,5,8),true,(36777/125000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [234, 18] ⟨areaIndex (1,2,3),true,(6389/50000)⟩, .regular ⟨.polynomial 14,[14],⟨areaIndex (3,4,5),false,(283633/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(283633/1000000)⟩, ⟨areaIndex (1,2,3),true,(6389/50000)⟩, ⟨areaIndex (2,5,8),true,(36777/125000)⟩,
   ⟨areaIndex (2,3,4),true,(417447/1000000)⟩, ⟨areaIndex (5,7,8),true,(13527/125000)⟩, ⟨areaIndex (1,5,8),true,(276839/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(37853/250000)⟩, ⟨areaIndex (3,4,8),true,(23399/250000)⟩, ⟨areaIndex (2,3,8),true,(230851/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(141793/1000000)⟩, ⟨areaIndex (3,5,7),true,(4963/15625)⟩, ⟨areaIndex (2,4,5),true,(15581/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(582553/1000000)⟩⟩, .regular ⟨.polynomial 15,[12],⟨areaIndex (2,3,4),false,(34419/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[204, 227, 241, 23, 245, 14, 211],⟨areaIndex (3,7,8),true,(58259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[25, 219, 229, 240, 232, 14, 211],⟨areaIndex (4,5,7),true,(125627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[200, 215, 9, 16, 5, 19],⟨areaIndex (2,3,8),true,(115433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[25, 2, 231, 237, 253, 19, 23],⟨areaIndex (0,5,7),true,(141573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[26, 3, 232, 238, 240, 12],⟨areaIndex (1,4,7),true,(70899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 14, 227, 2, 207, 206],⟨areaIndex (1,2,8),false,(659327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[185, 219, 10, 3, 9, 204],⟨areaIndex (1,3,8),false,(277173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 5, 227, 230, 7, 9],⟨areaIndex (3,4,7),false,(513871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 217, 7, 17, 24, 251, 4],⟨areaIndex (0,5,8),true,(144883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 218, 8, 18, 245, 4],⟨areaIndex (1,4,8),true,(75713/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(75713/500000)⟩, ⟨areaIndex (0,5,8),true,(144883/1000000)⟩, ⟨areaIndex (3,4,7),false,(513871/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(277173/500000)⟩, ⟨areaIndex (1,2,8),false,(659327/1000000)⟩, ⟨areaIndex (1,4,7),true,(70899/500000)⟩,
   ⟨areaIndex (0,5,7),true,(141573/1000000)⟩, ⟨areaIndex (2,3,8),true,(115433/500000)⟩, ⟨areaIndex (4,5,7),true,(125627/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(58259/500000)⟩, ⟨areaIndex (2,3,4),false,(34419/50000)⟩, ⟨areaIndex (2,4,5),false,(582553/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[238, 16],⟨areaIndex (1,3,5),true,(354033/500000)⟩⟩, .regular ⟨.polynomial 16,[229, 10],⟨areaIndex (2,3,5),true,(44773/62500)⟩⟩,
   .regular ⟨.polynomial 17,[257, 3, 225],⟨areaIndex (0,3,5),true,(330883/1000000)⟩⟩, .regular ⟨.polynomial 18,[252, 8, 236],⟨areaIndex (1,2,4),true,(163899/500000)⟩⟩,
   .regular ⟨.polynomial 19,[248, 242, 13],⟨areaIndex (1,3,8),true,(151259/500000)⟩⟩, .regular ⟨.polynomial 20,[238, 235, 13],⟨areaIndex (2,4,5),true,(311627/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[229, 15, 22],⟨areaIndex (3,5,7),true,(158867/500000)⟩⟩, .regular ⟨.polynomial 2,[253, 245, 251, 7, 10],⟨areaIndex (1,4,7),true,(141833/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 231, 3, 6, 216],⟨areaIndex (2,3,8),true,(230867/1000000)⟩⟩, .regular ⟨.polynomial 25,[255, 228, 1, 28, 11],⟨areaIndex (1,4,8),true,(18929/125000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 242, 233, 6, 5, 4, 20],⟨areaIndex (1,5,8),true,(276893/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 243, 20, 5, 234, 244, 21],⟨areaIndex (5,7,8),true,(108237/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(108237/1000000)⟩, ⟨areaIndex (1,5,8),true,(276893/1000000)⟩, ⟨areaIndex (1,4,8),true,(18929/125000)⟩,
   ⟨areaIndex (2,3,8),true,(230867/1000000)⟩, ⟨areaIndex (1,4,7),true,(141833/1000000)⟩, ⟨areaIndex (3,5,7),true,(158867/500000)⟩,
   ⟨areaIndex (2,4,5),true,(311627/1000000)⟩, ⟨areaIndex (1,3,8),true,(151259/500000)⟩, ⟨areaIndex (1,2,4),true,(163899/500000)⟩,
   ⟨areaIndex (0,3,5),true,(330883/1000000)⟩, ⟨areaIndex (2,3,5),true,(44773/62500)⟩, ⟨areaIndex (1,3,5),true,(354033/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[3, 244, 31],⟨areaIndex (2,3,4),true,(417463/1000000)⟩⟩, .regular ⟨.polynomial 30,[243, 241, 1],⟨areaIndex (2,5,8),true,(294237/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[237, 23, 2],⟨areaIndex (3,5,7),true,(63551/200000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [263, 18] ⟨areaIndex (1,2,3),true,(63907/500000)⟩,
   .regular ⟨.polynomial 14,[14],⟨areaIndex (3,4,5),false,(17727/62500)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(582537/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12],⟨areaIndex (2,3,4),false,(688373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 247, 257, 268, 260, 13, 239],⟨areaIndex (4,5,7),true,(31407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[228, 243, 9, 15, 4, 18],⟨areaIndex (2,3,8),true,(23087/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[24, 30, 259, 265, 281, 18, 22],⟨areaIndex (0,5,7),true,(35403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[25, 31, 260, 266, 268, 12],⟨areaIndex (1,4,7),true,(70917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[212, 246, 9, 2, 7, 231],⟨areaIndex (1,3,8),false,(554319/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(554319/1000000)⟩, ⟨areaIndex (1,4,7),true,(70917/500000)⟩, ⟨areaIndex (0,5,7),true,(35403/250000)⟩,
   ⟨areaIndex (2,3,8),true,(23087/100000)⟩, ⟨areaIndex (4,5,7),true,(31407/250000)⟩, ⟨areaIndex (2,3,4),false,(688373/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(582537/1000000)⟩, ⟨areaIndex (3,4,5),false,(17727/62500)⟩, ⟨areaIndex (1,2,3),true,(63907/500000)⟩,
   ⟨areaIndex (3,5,7),true,(63551/200000)⟩, ⟨areaIndex (2,5,8),true,(294237/1000000)⟩, ⟨areaIndex (2,3,4),true,(417463/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 4, 254, 257, 5, 7],⟨areaIndex (3,4,7),false,(256931/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 244, 34, 44, 22, 278, 3],⟨areaIndex (0,5,8),true,(72453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 245, 35, 45, 272, 3],⟨areaIndex (1,4,8),true,(30287/200000)⟩⟩, .regular ⟨.polynomial 33,[265, 15],⟨areaIndex (1,3,5),true,(708087/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[283, 2, 251],⟨areaIndex (0,3,5),true,(165453/500000)⟩⟩, .regular ⟨.polynomial 18,[278, 6, 262],⟨areaIndex (1,2,4),true,(163917/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 262, 49],⟨areaIndex (2,3,4),true,(208733/500000)⟩⟩, .regular ⟨.polynomial 20,[264, 261, 11],⟨areaIndex (2,4,5),true,(77907/250000)⟩⟩,
   .regular ⟨.polynomial 2,[278, 270, 276, 5, 8],⟨areaIndex (1,4,7),true,(141841/1000000)⟩⟩, .regular ⟨.polynomial 25,[279, 252, 0, 52, 8],⟨areaIndex (1,4,8),true,(151437/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 266, 257, 4, 29, 2, 15],⟨areaIndex (1,5,8),true,(34613/125000)⟩⟩, .regular ⟨.polynomial 28,[20, 267, 44, 3, 258, 268, 16],⟨areaIndex (5,7,8),true,(108241/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(108241/1000000)⟩, ⟨areaIndex (1,5,8),true,(34613/125000)⟩, ⟨areaIndex (1,4,8),true,(151437/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(141841/1000000)⟩, ⟨areaIndex (2,4,5),true,(77907/250000)⟩, ⟨areaIndex (2,3,4),true,(208733/500000)⟩,
   ⟨areaIndex (1,2,4),true,(163917/500000)⟩, ⟨areaIndex (0,3,5),true,(165453/500000)⟩, ⟨areaIndex (1,3,5),true,(708087/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30287/200000)⟩, ⟨areaIndex (0,5,8),true,(72453/500000)⟩, ⟨areaIndex (3,4,7),false,(256931/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[266, 264, 0],⟨areaIndex (2,5,8),true,(294241/1000000)⟩⟩, .regular ⟨.polynomial 31,[260, 46, 1],⟨areaIndex (3,5,7),true,(317759/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [286, 14] ⟨areaIndex (1,2,3),true,(63911/500000)⟩, .regular ⟨.polynomial 15,[8],⟨areaIndex (2,4,5),false,(291267/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8],⟨areaIndex (2,3,4),false,(172093/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[249, 264, 6, 36, 2, 39],⟨areaIndex (2,3,8),true,(230871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[18, 51, 280, 286, 302, 13, 16],⟨areaIndex (0,5,7),true,(70811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[232, 266, 6, 1, 4, 251],⟨areaIndex (1,3,8),false,(277157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 24, 274, 277, 3, 27],⟨areaIndex (3,4,7),false,(25693/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 264, 54, 64, 16, 298, 2],⟨areaIndex (0,5,8),true,(144913/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[301, 0, 269],⟨areaIndex (0,3,5),true,(330913/1000000)⟩⟩, .regular ⟨.polynomial 2,[293, 285, 291, 13, 3],⟨areaIndex (1,4,7),true,(141843/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(141843/1000000)⟩, ⟨areaIndex (0,3,5),true,(330913/1000000)⟩, ⟨areaIndex (0,5,8),true,(144913/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(25693/50000)⟩, ⟨areaIndex (1,3,8),false,(277157/500000)⟩, ⟨areaIndex (0,5,7),true,(70811/500000)⟩,
   ⟨areaIndex (2,3,8),true,(230871/1000000)⟩, ⟨areaIndex (2,3,4),false,(172093/250000)⟩, ⟨areaIndex (2,4,5),false,(291267/500000)⟩,
   ⟨areaIndex (1,2,3),true,(63911/500000)⟩, ⟨areaIndex (3,5,7),true,(317759/1000000)⟩, ⟨areaIndex (2,5,8),true,(294241/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[294, 267, 0, 67, 3],⟨areaIndex (1,4,8),true,(75719/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 281, 58, 17, 272, 282, 8],⟨areaIndex (5,7,8),true,(54121/500000)⟩⟩,
   .regular ⟨.polynomial 37,[299, 2, 283],⟨areaIndex (1,2,4),true,(327843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[7, 60, 289, 295, 311, 4, 5],⟨areaIndex (0,5,7),true,(1133/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 271, 61, 71, 5, 305, 0],⟨areaIndex (0,5,8),true,(72457/500000)⟩⟩, .regular ⟨.polynomial 33,[291, 3],⟨areaIndex (1,3,5),true,(177023/250000)⟩⟩,
   .regular ⟨.polynomial 17,[309, 1, 277],⟨areaIndex (0,3,5),true,(165457/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(165457/500000)⟩, ⟨areaIndex (1,3,5),true,(177023/250000)⟩, ⟨areaIndex (0,5,8),true,(72457/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1133/8000)⟩, ⟨areaIndex (1,2,4),true,(327843/1000000)⟩, ⟨areaIndex (5,7,8),true,(54121/500000)⟩,
   ⟨areaIndex (1,4,8),true,(75719/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(165457/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(327843/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(177023/250000)⟩, ⟨areaIndex (1,4,7),true,(141843/1000000)⟩, ⟨areaIndex (1,4,8),true,(75719/500000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppStage0
