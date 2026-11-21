module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(145543/250000)), ((21139/200000),(291353/1000000)), ((451079/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(291353/1000000)), ((606427/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((338687/1000000),(102997/125000)), ((119863/1000000),(594481/1000000)), ((495121/1000000),(907/1000)), ((113351/250000),(13368/15625)), ((624263/1000000),(1)), ((119863/1000000),(722937/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(958049653/1000000000)⟩, ⟨areaIndex (2,3,4),false,(26943259/31250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(735689/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(38451776213/50000000000)⟩, ⟨areaIndex (0,1,4),false,(291353/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303160182401/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(708647/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(80797096929/250000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(7812690811/31250000000)⟩, ⟨areaIndex (0,2,3),true,(169588353821/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(47300152209/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (958049653/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (26943259/31250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (735689/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (38451776213/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (291353/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303160182401/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (708647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (80797096929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7812690811/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (169588353821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (47300152209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 4 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 4 0 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 7 1 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 0 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,4,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,2,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 27, 17],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[50, 36, 47, 44, 12],⟨areaIndex (0,2,5),true,(109487/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 19, 39, 32, 11],⟨areaIndex (1,3,8),true,(98739/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 20, 40, 27, 12],⟨areaIndex (2,3,8),true,(5797/50000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 22, 39, 28, 13],⟨areaIndex (2,4,5),true,(105933/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 2, 24, 35, 25, 33, 10],⟨areaIndex (4,7,8),true,(145581/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 26, 21, 49, 43, 1, 7],⟨areaIndex (0,5,8),true,(128677/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 26, 24, 39, 4, 28, 6],⟨areaIndex (2,3,7),true,(5911/50000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 23, 28, 47, 49, 26, 8],⟨areaIndex (0,4,8),true,(132601/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 2, 24],⟨areaIndex (0,3,5),true,(314677/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 38, 2],⟨areaIndex (1,2,3),true,(15211/50000)⟩⟩, .regular ⟨.polynomial 11,[12, 3, 32],⟨areaIndex (3,4,7),false,(130193/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(130193/200000)⟩, ⟨areaIndex (1,2,3),true,(15211/50000)⟩, ⟨areaIndex (0,3,5),true,(314677/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(132601/1000000)⟩, ⟨areaIndex (2,3,7),true,(5911/50000)⟩, ⟨areaIndex (0,5,8),true,(128677/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(145581/1000000)⟩, ⟨areaIndex (2,4,5),true,(105933/1000000)⟩, ⟨areaIndex (2,3,8),true,(5797/50000)⟩,
   ⟨areaIndex (1,3,8),true,(98739/1000000)⟩, ⟨areaIndex (0,2,5),true,(109487/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 31, 6],⟨areaIndex (2,4,8),true,(331581/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 27, 7],⟨areaIndex (3,4,7),true,(331581/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(15211/50000)⟩⟩, .regular ⟨.polynomial 15,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[39],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 36, 51, 59, 53, 39, 30],⟨areaIndex (3,7,9),true,(115493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[27, 35, 9, 55, 65, 21],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[28, 36, 10, 56, 62, 20],⟨areaIndex (2,4,8),false,(320313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[27, 2, 53, 58, 69, 9, 51],⟨areaIndex (1,2,7),true,(23591/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[26, 13, 49, 0, 66, 62, 58],⟨areaIndex (0,7,8),true,(118197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[23, 8, 43, 14, 71, 70, 69],⟨areaIndex (0,1,7),true,(103181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[24, 9, 44, 15, 8, 52, 49],⟨areaIndex (1,5,7),true,(59011/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(59011/250000)⟩, ⟨areaIndex (0,1,7),true,(103181/1000000)⟩, ⟨areaIndex (0,7,8),true,(118197/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(23591/200000)⟩, ⟨areaIndex (2,4,8),false,(320313/500000)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(115493/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(15211/50000)⟩, ⟨areaIndex (3,4,7),true,(331581/1000000)⟩, ⟨areaIndex (2,4,8),true,(331581/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[25, 41, 11, 20, 73, 72, 71],⟨areaIndex (0,1,8),true,(124801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[26, 42, 12, 21, 68, 65],⟨areaIndex (0,4,8),true,(151259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[27, 43, 13, 22, 24, 16, 61],⟨areaIndex (0,5,8),true,(180031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[28, 44, 14, 23, 32, 31],⟨areaIndex (1,2,8),false,(660701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[8, 22, 47, 49, 50, 44, 41],⟨areaIndex (3,7,9),true,(120001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[17, 23, 43, 46, 53, 21],⟨areaIndex (2,3,8),true,(116037/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 8, 49],⟨areaIndex (0,2,8),true,(304197/1000000)⟩⟩, .regular ⟨.polynomial 17,[68, 5, 48],⟨areaIndex (0,3,4),true,(337259/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 5, 47],⟨areaIndex (0,3,5),true,(366031/1000000)⟩⟩, .regular ⟨.polynomial 19,[61, 58, 4],⟨areaIndex (1,3,9),true,(306001/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[82, 20, 2, 62, 37],⟨areaIndex (0,3,7),true,(49283/500000)⟩⟩, .regular ⟨.polynomial 21,[81, 58, 2, 20, 37],⟨areaIndex (0,2,5),true,(88821/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(88821/500000)⟩, ⟨areaIndex (0,3,7),true,(49283/500000)⟩, ⟨areaIndex (1,3,9),true,(306001/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(366031/1000000)⟩, ⟨areaIndex (0,3,4),true,(337259/1000000)⟩, ⟨areaIndex (0,2,8),true,(304197/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(116037/1000000)⟩, ⟨areaIndex (3,7,9),true,(120001/1000000)⟩, ⟨areaIndex (1,2,8),false,(660701/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(180031/1000000)⟩, ⟨areaIndex (0,4,8),true,(151259/1000000)⟩, ⟨areaIndex (0,1,8),true,(124801/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 5,[57, 33, 55, 66, 23, 64, 41],⟨areaIndex (4,7,8),true,(38157/250000)⟩⟩, .regular ⟨.polynomial 7,[67, 56, 54, 16, 34, 58, 18],⟨areaIndex (2,3,7),true,(15779/125000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 53, 25, 5, 7, 56, 22],⟨areaIndex (0,4,8),true,(190639/1000000)⟩⟩, .regular ⟨.polynomial 22,[76, 0, 56],⟨areaIndex (0,3,4),true,(376639/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 68, 2],⟨areaIndex (1,2,3),true,(337187/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 3, 62],⟨areaIndex (3,4,7),false,(642953/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[63, 61, 5],⟨areaIndex (2,4,8),true,(84657/250000)⟩⟩, .regular ⟨.polynomial 13,[60, 57, 6],⟨areaIndex (3,4,7),true,(84657/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(337187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[53, 60, 18, 82, 22, 73, 21],⟨areaIndex (1,7,8),true,(10919/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[53, 17, 79, 11, 95, 5, 77],⟨areaIndex (1,2,7),true,(2437/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[52, 9, 75, 0, 22, 16, 84],⟨areaIndex (0,7,8),true,(25417/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25417/200000)⟩, ⟨areaIndex (1,2,7),true,(2437/20000)⟩, ⟨areaIndex (1,7,8),true,(10919/100000)⟩,
   ⟨areaIndex (1,2,5),true,(337187/1000000)⟩, ⟨areaIndex (3,4,7),true,(84657/250000)⟩, ⟨areaIndex (2,4,8),true,(84657/250000)⟩,
   ⟨areaIndex (3,4,7),false,(642953/1000000)⟩, ⟨areaIndex (1,2,3),true,(337187/1000000)⟩, ⟨areaIndex (0,3,4),true,(376639/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(190639/1000000)⟩, ⟨areaIndex (2,3,7),true,(15779/125000)⟩, ⟨areaIndex (4,7,8),true,(38157/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[20, 67, 2, 1, 14, 70, 61],⟨areaIndex (3,7,9),true,(122981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[50, 5, 70, 11, 98, 97, 96],⟨areaIndex (0,1,7),true,(103299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[51, 6, 71, 12, 5, 79, 76],⟨areaIndex (1,5,7),true,(50123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[52, 68, 8, 21, 100, 99, 98],⟨areaIndex (0,1,8),true,(62721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[53, 69, 9, 22, 16, 19, 87],⟨areaIndex (0,5,8),true,(52341/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[54, 70, 10, 23, 58, 57],⟨areaIndex (1,2,8),false,(10313/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 17, 68, 71, 78, 16],⟨areaIndex (2,3,8),true,(59321/500000)⟩⟩, .regular ⟨.polynomial 16,[97, 7, 74],⟨areaIndex (0,2,8),true,(62617/200000)⟩⟩,
   .regular ⟨.polynomial 18,[93, 3, 71],⟨areaIndex (0,3,5),true,(98841/250000)⟩⟩, .regular ⟨.polynomial 19,[85, 82, 8],⟨areaIndex (1,3,9),true,(308981/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[106, 14, 18, 86, 61],⟨areaIndex (0,3,7),true,(104011/1000000)⟩⟩, .regular ⟨.polynomial 21,[105, 82, 2, 14, 61],⟨areaIndex (0,2,5),true,(199817/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(199817/1000000)⟩, ⟨areaIndex (0,3,7),true,(104011/1000000)⟩, ⟨areaIndex (1,3,9),true,(308981/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(98841/250000)⟩, ⟨areaIndex (0,2,8),true,(62617/200000)⟩, ⟨areaIndex (2,3,8),true,(59321/500000)⟩,
   ⟨areaIndex (1,2,8),false,(10313/15625)⟩, ⟨areaIndex (0,5,8),true,(52341/250000)⟩, ⟨areaIndex (0,1,8),true,(62721/500000)⟩,
   ⟨areaIndex (1,5,7),true,(50123/200000)⟩, ⟨areaIndex (0,1,7),true,(103299/1000000)⟩, ⟨areaIndex (3,7,9),true,(122981/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[81, 57, 79, 90, 17, 88, 65],⟨areaIndex (4,7,8),true,(38393/250000)⟩⟩, .regular ⟨.polynomial 7,[91, 80, 78, 14, 58, 82, 42],⟨areaIndex (2,3,7),true,(126763/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 90, 0],⟨areaIndex (1,2,3),true,(341613/1000000)⟩⟩, .regular ⟨.polynomial 11,[64, 1, 84],⟨areaIndex (3,4,7),false,(321211/500000)⟩⟩,
   .regular ⟨.polynomial 12,[85, 83, 3],⟨areaIndex (2,4,8),true,(84893/250000)⟩⟩, .regular ⟨.polynomial 13,[82, 79, 4],⟨areaIndex (3,4,7),true,(84893/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(341613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[75, 82, 14, 104, 17, 95, 16],⟨areaIndex (1,7,8),true,(55371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[75, 19, 101, 9, 117, 5, 99],⟨areaIndex (1,2,7),true,(122373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[74, 7, 97, 0, 17, 13, 106],⟨areaIndex (0,7,8),true,(64209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[16, 89, 2, 1, 12, 92, 83],⟨areaIndex (3,7,9),true,(15429/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[72, 5, 92, 9, 120, 119, 118],⟨areaIndex (0,1,7),true,(103307/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(103307/1000000)⟩, ⟨areaIndex (3,7,9),true,(15429/125000)⟩, ⟨areaIndex (0,7,8),true,(64209/500000)⟩,
   ⟨areaIndex (1,2,7),true,(122373/1000000)⟩, ⟨areaIndex (1,7,8),true,(55371/500000)⟩, ⟨areaIndex (1,2,5),true,(341613/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(84893/250000)⟩, ⟨areaIndex (2,4,8),true,(84893/250000)⟩, ⟨areaIndex (3,4,7),false,(321211/500000)⟩,
   ⟨areaIndex (1,2,3),true,(341613/1000000)⟩, ⟨areaIndex (2,3,7),true,(126763/1000000)⟩, ⟨areaIndex (4,7,8),true,(38393/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[73, 6, 93, 10, 5, 101, 98],⟨areaIndex (1,5,7),true,(252611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[74, 90, 8, 18, 122, 121, 120],⟨areaIndex (0,1,8),true,(62783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[75, 91, 9, 19, 14, 17, 109],⟨areaIndex (0,5,8),true,(27951/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[76, 92, 10, 20, 80, 79],⟨areaIndex (1,2,8),false,(329971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 15, 90, 93, 100, 14],⟨areaIndex (2,3,8),true,(118817/1000000)⟩⟩, .regular ⟨.polynomial 16,[119, 7, 96],⟨areaIndex (0,2,8),true,(157209/500000)⟩⟩,
   .regular ⟨.polynomial 18,[115, 3, 93],⟨areaIndex (0,3,5),true,(51201/125000)⟩⟩, .regular ⟨.polynomial 23,[10, 11, 98],⟨areaIndex (1,2,8),true,(65223/200000)⟩⟩,
   .regular ⟨.polynomial 19,[108, 105, 9],⟨areaIndex (1,3,9),true,(38679/125000)⟩⟩, .regular ⟨.polynomial 21,[127, 104, 2, 14, 83],⟨areaIndex (0,2,5),true,(206499/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[103, 79, 101, 112, 17, 110, 87],⟨areaIndex (4,7,8),true,(76849/500000)⟩⟩, .regular ⟨.polynomial 7,[113, 102, 100, 14, 80, 104, 64],⟨areaIndex (2,3,7),true,(25367/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25367/200000)⟩, ⟨areaIndex (4,7,8),true,(76849/500000)⟩, ⟨areaIndex (0,2,5),true,(206499/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(38679/125000)⟩, ⟨areaIndex (1,2,8),true,(65223/200000)⟩, ⟨areaIndex (0,3,5),true,(51201/125000)⟩,
   ⟨areaIndex (0,2,8),true,(157209/500000)⟩, ⟨areaIndex (2,3,8),true,(118817/1000000)⟩, ⟨areaIndex (1,2,8),false,(329971/500000)⟩,
   ⟨areaIndex (0,5,8),true,(27951/125000)⟩, ⟨areaIndex (0,1,8),true,(62783/500000)⟩, ⟨areaIndex (1,5,7),true,(252611/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[15, 112, 0],⟨areaIndex (1,2,3),true,(5347/15625)⟩⟩, .regular ⟨.polynomial 11,[86, 1, 106],⟨areaIndex (3,4,7),false,(12847/20000)⟩⟩,
   .regular ⟨.polynomial 12,[107, 105, 3],⟨areaIndex (2,4,8),true,(169849/500000)⟩⟩, .regular ⟨.polynomial 13,[104, 101, 4],⟨areaIndex (3,4,7),true,(169849/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(5347/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[97, 104, 14, 126, 17, 117, 16],⟨areaIndex (1,7,8),true,(55477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[96, 102, 123, 20, 139, 10, 121],⟨areaIndex (1,2,7),true,(30617/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[96, 7, 119, 0, 17, 13, 128],⟨areaIndex (0,7,8),true,(128623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[16, 111, 2, 1, 11, 114, 105],⟨areaIndex (3,7,9),true,(123499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[94, 5, 114, 9, 142, 141, 140],⟨areaIndex (0,1,7),true,(25827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[95, 6, 115, 10, 5, 123, 120],⟨areaIndex (1,5,7),true,(3161/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[96, 112, 8, 18, 144, 143, 142],⟨areaIndex (0,1,8),true,(6279/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(6279/50000)⟩, ⟨areaIndex (1,5,7),true,(3161/12500)⟩, ⟨areaIndex (0,1,7),true,(25827/250000)⟩,
   ⟨areaIndex (3,7,9),true,(123499/1000000)⟩, ⟨areaIndex (0,7,8),true,(128623/1000000)⟩, ⟨areaIndex (1,2,7),true,(30617/250000)⟩,
   ⟨areaIndex (1,7,8),true,(55477/500000)⟩, ⟨areaIndex (1,2,5),true,(5347/15625)⟩, ⟨areaIndex (3,4,7),true,(169849/500000)⟩,
   ⟨areaIndex (2,4,8),true,(169849/500000)⟩, ⟨areaIndex (3,4,7),false,(12847/20000)⟩, ⟨areaIndex (1,2,3),true,(5347/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[97, 113, 9, 19, 14, 17, 131],⟨areaIndex (0,5,8),true,(45997/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[98, 114, 10, 20, 102, 101],⟨areaIndex (1,2,8),false,(65993/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 15, 112, 115, 122, 14],⟨areaIndex (2,3,8),true,(118841/1000000)⟩⟩, .regular ⟨.polynomial 16,[141, 7, 118],⟨areaIndex (0,2,8),true,(314623/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[137, 3, 115],⟨areaIndex (0,3,5),true,(83197/200000)⟩⟩, .regular ⟨.polynomial 23,[10, 11, 120],⟨areaIndex (1,2,8),true,(163211/500000)⟩⟩,
   .regular ⟨.polynomial 19,[130, 127, 9],⟨areaIndex (1,3,9),true,(309499/1000000)⟩⟩, .regular ⟨.polynomial 21,[149, 126, 2, 14, 105],⟨areaIndex (0,2,5),true,(208949/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[125, 101, 123, 134, 17, 132, 109],⟨areaIndex (4,7,8),true,(30743/200000)⟩⟩, .regular ⟨.polynomial 7,[135, 124, 122, 14, 102, 126, 86],⟨areaIndex (2,3,7),true,(1982/15625)⟩⟩,
   .regular ⟨.polynomial 10,[15, 134, 0],⟨areaIndex (1,2,3),true,(85579/250000)⟩⟩, .regular ⟨.polynomial 11,[108, 1, 128],⟨areaIndex (3,4,7),false,(642337/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(642337/1000000)⟩, ⟨areaIndex (1,2,3),true,(85579/250000)⟩, ⟨areaIndex (2,3,7),true,(1982/15625)⟩,
   ⟨areaIndex (4,7,8),true,(30743/200000)⟩, ⟨areaIndex (0,2,5),true,(208949/1000000)⟩, ⟨areaIndex (1,3,9),true,(309499/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(163211/500000)⟩, ⟨areaIndex (0,3,5),true,(83197/200000)⟩, ⟨areaIndex (0,2,8),true,(314623/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(118841/1000000)⟩, ⟨areaIndex (1,2,8),false,(65993/100000)⟩, ⟨areaIndex (0,5,8),true,(45997/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[129, 127, 3],⟨areaIndex (2,4,8),true,(67943/200000)⟩⟩, .regular ⟨.polynomial 13,[126, 123, 4],⟨areaIndex (3,4,7),true,(67943/200000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(85579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[119, 126, 14, 148, 17, 139, 16],⟨areaIndex (1,7,8),true,(55491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[118, 124, 145, 20, 161, 10, 143],⟨areaIndex (1,2,7),true,(122507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[118, 7, 141, 0, 17, 13, 150],⟨areaIndex (0,7,8),true,(128653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[16, 133, 2, 1, 11, 136, 127],⟨areaIndex (3,7,9),true,(123509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[116, 5, 136, 9, 4, 144, 141],⟨areaIndex (1,5,7),true,(252927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[117, 133, 7, 17, 165, 164, 163],⟨areaIndex (0,1,8),true,(62791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[118, 134, 8, 18, 13, 16, 152],⟨areaIndex (0,5,8),true,(3637/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[119, 135, 9, 19, 123, 122],⟨areaIndex (1,2,8),false,(659929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[11, 14, 133, 136, 143, 13],⟨areaIndex (2,3,8),true,(23769/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(23769/200000)⟩, ⟨areaIndex (1,2,8),false,(659929/1000000)⟩, ⟨areaIndex (0,5,8),true,(3637/15625)⟩,
   ⟨areaIndex (0,1,8),true,(62791/500000)⟩, ⟨areaIndex (1,5,7),true,(252927/1000000)⟩, ⟨areaIndex (3,7,9),true,(123509/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128653/1000000)⟩, ⟨areaIndex (1,2,7),true,(122507/1000000)⟩, ⟨areaIndex (1,7,8),true,(55491/500000)⟩,
   ⟨areaIndex (1,2,5),true,(85579/250000)⟩, ⟨areaIndex (3,4,7),true,(67943/200000)⟩, ⟨areaIndex (2,4,8),true,(67943/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[162, 6, 139],⟨areaIndex (0,2,8),true,(314653/1000000)⟩⟩, .regular ⟨.polynomial 18,[158, 3, 136],⟨areaIndex (0,3,5),true,(26173/62500)⟩⟩,
   .regular ⟨.polynomial 23,[9, 10, 141],⟨areaIndex (1,2,8),true,(326489/1000000)⟩⟩, .regular ⟨.polynomial 19,[151, 148, 8],⟨areaIndex (1,3,9),true,(309509/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[170, 147, 2, 13, 126],⟨areaIndex (0,2,5),true,(52489/250000)⟩⟩, .regular ⟨.polynomial 5,[146, 122, 144, 155, 16, 153, 130],⟨areaIndex (4,7,8),true,(76859/500000)⟩⟩,
   .regular ⟨.polynomial 7,[156, 145, 143, 13, 123, 147, 107],⟨areaIndex (2,3,7),true,(126853/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 155, 0],⟨areaIndex (1,2,3),true,(8559/25000)⟩⟩,
   .regular ⟨.polynomial 11,[129, 1, 149],⟨areaIndex (3,4,7),false,(160583/250000)⟩⟩, .regular ⟨.polynomial 12,[150, 148, 3],⟨areaIndex (2,4,8),true,(169859/500000)⟩⟩,
   .regular ⟨.polynomial 13,[147, 144, 4],⟨areaIndex (3,4,7),true,(169859/500000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(8559/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(8559/25000)⟩, ⟨areaIndex (3,4,7),true,(169859/500000)⟩, ⟨areaIndex (2,4,8),true,(169859/500000)⟩,
   ⟨areaIndex (3,4,7),false,(160583/250000)⟩, ⟨areaIndex (1,2,3),true,(8559/25000)⟩, ⟨areaIndex (2,3,7),true,(126853/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(76859/500000)⟩, ⟨areaIndex (0,2,5),true,(52489/250000)⟩, ⟨areaIndex (1,3,9),true,(309509/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(326489/1000000)⟩, ⟨areaIndex (0,3,5),true,(26173/62500)⟩, ⟨areaIndex (0,2,8),true,(314653/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[140, 147, 14, 169, 38, 160, 16],⟨areaIndex (1,7,8),true,(110987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[139, 145, 166, 19, 182, 10, 164],⟨areaIndex (1,2,7),true,(24503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[139, 7, 162, 0, 17, 13, 171],⟨areaIndex (0,7,8),true,(64329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[16, 154, 2, 1, 11, 157, 148],⟨areaIndex (3,7,9),true,(123511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[137, 153, 6, 16, 11, 14, 171],⟨areaIndex (0,5,8),true,(116987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[8, 11, 151, 154, 161, 10],⟨areaIndex (2,3,8),true,(118847/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[180, 3, 157],⟨areaIndex (0,2,8),true,(157329/500000)⟩⟩, .regular ⟨.polynomial 18,[176, 2, 154],⟨areaIndex (0,3,5),true,(209987/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 7, 159],⟨areaIndex (1,2,8),true,(163251/500000)⟩⟩, .regular ⟨.polynomial 19,[169, 166, 5],⟨areaIndex (1,3,9),true,(309511/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[188, 165, 2, 10, 144],⟨areaIndex (0,2,5),true,(26299/125000)⟩⟩, .regular ⟨.polynomial 7,[173, 162, 160, 9, 140, 164, 124],⟨areaIndex (2,3,7),true,(63427/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(63427/500000)⟩, ⟨areaIndex (0,2,5),true,(26299/125000)⟩, ⟨areaIndex (1,3,9),true,(309511/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(163251/500000)⟩, ⟨areaIndex (0,3,5),true,(209987/500000)⟩, ⟨areaIndex (0,2,8),true,(157329/500000)⟩,
   ⟨areaIndex (2,3,8),true,(118847/1000000)⟩, ⟨areaIndex (0,5,8),true,(116987/500000)⟩, ⟨areaIndex (3,7,9),true,(123511/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64329/500000)⟩, ⟨areaIndex (1,2,7),true,(24503/200000)⟩, ⟨areaIndex (1,7,8),true,(110987/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[10, 172, 0],⟨areaIndex (1,2,3),true,(342369/1000000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (1,2,5),true,(342369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[152, 158, 179, 11, 195, 5, 177],⟨areaIndex (1,2,7),true,(122517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[152, 3, 175, 0, 30, 8, 184],⟨areaIndex (0,7,8),true,(128659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[149, 17, 169, 4, 2, 177, 174],⟨areaIndex (1,5,7),true,(252949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[150, 166, 19, 11, 6, 9, 184],⟨areaIndex (0,5,8),true,(3664/15625)⟩⟩,
   .regular ⟨.polynomial 16,[192, 2, 169],⟨areaIndex (0,2,8),true,(314659/1000000)⟩⟩, .regular ⟨.polynomial 18,[188, 1, 166],⟨areaIndex (0,3,5),true,(26281/62500)⟩⟩,
   .regular ⟨.polynomial 24,[5, 180, 8],⟨areaIndex (1,2,3),true,(342371/1000000)⟩⟩, .regular ⟨.polynomial 21,[199, 176, 1, 7, 155],⟨areaIndex (0,2,5),true,(13161/62500)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(342371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[163, 170, 5, 192, 61, 183, 6],⟨areaIndex (1,7,8),true,(11099/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(11099/100000)⟩, ⟨areaIndex (1,2,5),true,(342371/1000000)⟩, ⟨areaIndex (0,2,5),true,(13161/62500)⟩,
   ⟨areaIndex (1,2,3),true,(342371/1000000)⟩, ⟨areaIndex (0,3,5),true,(26281/62500)⟩, ⟨areaIndex (0,2,8),true,(314659/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3664/15625)⟩, ⟨areaIndex (1,5,7),true,(252949/1000000)⟩, ⟨areaIndex (0,7,8),true,(128659/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(122517/1000000)⟩, ⟨areaIndex (1,2,5),true,(342369/1000000)⟩, ⟨areaIndex (1,2,3),true,(342369/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[157, 173, 26, 18, 2, 4, 191],⟨areaIndex (0,5,8),true,(117361/500000)⟩⟩, .regular ⟨.polynomial 18,[194, 0, 172],⟨areaIndex (0,3,5),true,(210361/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 2, 177],⟨areaIndex (1,2,8),true,(326507/1000000)⟩⟩, .regular ⟨.polynomial 21,[205, 182, 1, 4, 161],⟨areaIndex (0,2,5),true,(42131/200000)⟩⟩,
   .regular ⟨.polynomial 8,[203, 175, 30, 2, 9, 178, 144],⟨areaIndex (0,4,8),true,(5387/25000)⟩⟩, .regular ⟨.polynomial 22,[198, 0, 178],⟨areaIndex (0,3,4),true,(10037/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[168, 174, 195, 14, 211, 3, 193],⟨areaIndex (1,2,7),true,(61259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[164, 180, 33, 25, 3, 5, 198],⟨areaIndex (0,5,8),true,(11741/50000)⟩⟩,
   .regular ⟨.polynomial 18,[201, 0, 179],⟨areaIndex (0,3,5),true,(21041/50000)⟩⟩, .regular ⟨.polynomial 23,[2, 9, 184],⟨areaIndex (1,2,8),true,(81627/250000)⟩⟩,
   .regular ⟨.polynomial 20,[214, 35, 4, 194, 169],⟨areaIndex (0,3,7),true,(106803/1000000)⟩⟩, .regular ⟨.polynomial 7,[197, 186, 184, 4, 164, 188, 148],⟨areaIndex (2,3,7),true,(25371/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25371/200000)⟩, ⟨areaIndex (0,3,7),true,(106803/1000000)⟩, ⟨areaIndex (1,2,8),true,(81627/250000)⟩,
   ⟨areaIndex (0,3,5),true,(21041/50000)⟩, ⟨areaIndex (0,5,8),true,(11741/50000)⟩, ⟨areaIndex (1,2,7),true,(61259/500000)⟩,
   ⟨areaIndex (0,3,4),true,(10037/25000)⟩, ⟨areaIndex (0,4,8),true,(5387/25000)⟩, ⟨areaIndex (0,2,5),true,(42131/200000)⟩,
   ⟨areaIndex (1,2,8),true,(326507/1000000)⟩, ⟨areaIndex (0,3,5),true,(210361/500000)⟩, ⟨areaIndex (0,5,8),true,(117361/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[1, 201, 32],⟨areaIndex (0,3,9),true,(161657/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 197, 1],⟨areaIndex (1,2,3),true,(342373/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(342373/1000000)⟩, ⟨areaIndex (0,3,9),true,(161657/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(21041/50000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(161657/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(342373/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(61259/500000)⟩, ⟨areaIndex (1,2,8),true,(81627/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(309511/1000000)⟩, ⟨areaIndex (1,7,8),true,(11099/100000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,7),true,(25371/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(169859/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpStage0
