module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((271157/500000),(881577/1000000)), ((813863/1000000),(907/1000)), ((97577/500000),(761867/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((29257/125000),(645551/1000000)), ((278863/1000000),(634071/1000000)), ((9778/15625),(866169/1000000)), ((183711/500000),(333639/500000)), ((352667/500000),(1)), ((119863/1000000),(213/1000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false,
   Bracket.fact (5,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(105533449201/200000000000)⟩, ⟨areaIndex (3,5,9),false,(407270469/500000000)⟩, ⟨areaIndex (3,4,9),false,(330464001951/500000000000)⟩,
   ⟨areaIndex (2,5,8),false,(171432300323/250000000000)⟩, ⟨areaIndex (1,4,5),false,(761867/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(109483/200000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(76360788849/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(11237/62500)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(147382188621/500000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1258861673/10000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (105533449201/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (407270469/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (330464001951/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (171432300323/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (761867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (109483/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (76360788849/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (11237/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (147382188621/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1258861673/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 4 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 2 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 5 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 1 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 9 0 3 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 9 1 2 3 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 1 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (5,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,7,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (5,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,1,4,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 2 3 5 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 7 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 1 3 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 8 0 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,4,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,5,8) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 1 3 7 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,4,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 9 1 2 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,1,7,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,2,3) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,1,2,4,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,3,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,8,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21],⟨areaIndex (5,7,8),false,(214691/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 39, 33],⟨areaIndex (1,2,8),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 18],⟨areaIndex (3,7,9),false,(541749/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 22, 18],⟨areaIndex (3,5,8),false,(442541/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 47, 50, 48, 13],⟨areaIndex (0,3,7),true,(66851/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 45, 57, 47, 18],⟨areaIndex (1,2,5),true,(123273/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 37, 56, 47, 14],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 38, 48, 41, 15],⟨areaIndex (2,5,9),true,(125581/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 27, 54, 29, 5],⟨areaIndex (0,3,8),true,(17761/125000)⟩⟩, .regular ⟨.polynomial 9,[49, 41, 47, 43, 5],⟨areaIndex (1,2,3),true,(171033/500000)⟩⟩,
   .regular ⟨.polynomial 9,[50, 42, 48, 44, 18],⟨areaIndex (3,5,8),true,(54531/250000)⟩⟩, .regular ⟨.polynomial 10,[63, 36, 56, 51, 15],⟨areaIndex (0,3,5),true,(110699/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(110699/1000000)⟩, ⟨areaIndex (3,5,8),true,(54531/250000)⟩, ⟨areaIndex (1,2,3),true,(171033/500000)⟩,
   ⟨areaIndex (0,3,8),true,(17761/125000)⟩, ⟨areaIndex (2,5,9),true,(125581/1000000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,5),true,(123273/1000000)⟩, ⟨areaIndex (0,3,7),true,(66851/500000)⟩, ⟨areaIndex (3,5,8),false,(442541/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(541749/1000000)⟩, ⟨areaIndex (1,2,8),false,(127/250)⟩, ⟨areaIndex (5,7,8),false,(214691/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[64, 34, 0, 48, 18],⟨areaIndex (0,5,9),true,(12267/125000)⟩⟩, .regular ⟨.polynomial 12,[53, 29, 49, 36, 14],⟨areaIndex (1,5,7),true,(31597/200000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 30, 6, 37, 15],⟨areaIndex (2,5,7),true,(120641/1000000)⟩⟩, .regular ⟨.polynomial 14,[61, 31, 2, 35, 16],⟨areaIndex (0,7,9),true,(112851/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 38, 52, 47, 21],⟨areaIndex (2,5,9),true,(130629/1000000)⟩⟩, .regular ⟨.polynomial 16,[47, 63, 44, 65, 46, 12, 29],⟨areaIndex (4,7,9),true,(24893/250000)⟩⟩,
   .regular ⟨.polynomial 17,[39, 67, 62, 52, 9, 3, 21],⟨areaIndex (0,3,7),true,(36997/250000)⟩⟩, .regular ⟨.polynomial 18,[36, 53, 45, 44, 48, 8, 20],⟨areaIndex (2,4,8),true,(25689/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 38, 40, 65, 4, 45, 30],⟨areaIndex (4,5,7),true,(98751/1000000)⟩⟩, .regular ⟨.polynomial 20,[56, 8, 65, 57, 72, 37, 21],⟨areaIndex (0,1,7),true,(5921/50000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 38, 55, 9, 3, 5, 23],⟨areaIndex (0,2,7),true,(17073/125000)⟩⟩, .regular ⟨.polynomial 22,[44, 10, 67, 45, 14, 39, 23],⟨areaIndex (0,3,7),true,(82327/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(82327/500000)⟩, ⟨areaIndex (0,2,7),true,(17073/125000)⟩, ⟨areaIndex (0,1,7),true,(5921/50000)⟩,
   ⟨areaIndex (4,5,7),true,(98751/1000000)⟩, ⟨areaIndex (2,4,8),true,(25689/200000)⟩, ⟨areaIndex (0,3,7),true,(36997/250000)⟩,
   ⟨areaIndex (4,7,9),true,(24893/250000)⟩, ⟨areaIndex (2,5,9),true,(130629/1000000)⟩, ⟨areaIndex (0,7,9),true,(112851/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(120641/1000000)⟩, ⟨areaIndex (1,5,7),true,(31597/200000)⟩, ⟨areaIndex (0,5,9),true,(12267/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[14, 39, 56, 60, 62, 7, 25],⟨areaIndex (1,2,8),true,(33147/200000)⟩⟩, .regular ⟨.polynomial 24,[65, 69, 13, 60, 77, 46, 24],⟨areaIndex (0,1,3),true,(110197/250000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 70, 14, 61, 78, 47, 39],⟨areaIndex (5,7,8),true,(5739/50000)⟩⟩, .regular ⟨.polynomial 25,[5, 71, 62],⟨areaIndex (0,1,8),true,(15221/50000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 12, 42],⟨areaIndex (0,8,9),true,(298851/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 67, 61],⟨areaIndex (1,2,3),true,(70347/200000)⟩⟩,
   .regular ⟨.polynomial 28,[62, 10, 54],⟨areaIndex (2,3,4),true,(62889/200000)⟩⟩, .regular ⟨.polynomial 29,[16, 59, 4],⟨areaIndex (2,5,8),true,(328421/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 14, 48],⟨areaIndex (4,5,9),true,(291323/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 49, 47],⟨areaIndex (5,8,9),true,(15039/50000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 43] ⟨areaIndex (0,1,9),true,(70761/500000)⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (1,2,5),true,(70347/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(70347/200000)⟩, ⟨areaIndex (0,1,9),true,(70761/500000)⟩, ⟨areaIndex (5,8,9),true,(15039/50000)⟩,
   ⟨areaIndex (4,5,9),true,(291323/1000000)⟩, ⟨areaIndex (2,5,8),true,(328421/1000000)⟩, ⟨areaIndex (2,3,4),true,(62889/200000)⟩,
   ⟨areaIndex (1,2,3),true,(70347/200000)⟩, ⟨areaIndex (0,8,9),true,(298851/1000000)⟩, ⟨areaIndex (0,1,8),true,(15221/50000)⟩,
   ⟨areaIndex (5,7,8),true,(5739/50000)⟩, ⟨areaIndex (0,1,3),true,(110197/250000)⟩, ⟨areaIndex (1,2,8),true,(33147/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(137111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[49, 66, 82, 15, 26, 72, 27],⟨areaIndex (3,5,7),true,(48353/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[49, 59, 23, 15, 84, 64, 6],⟨areaIndex (4,5,7),true,(26897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[50, 59, 11, 31, 93, 10, 81],⟨areaIndex (1,2,8),true,(191233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,1,5, false⟩,[49, 73, 79, 0, 48, 47],⟨areaIndex (1,5,8),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,1,9, true⟩,[50, 74, 80, 1, 83, 47],⟨areaIndex (1,8,9),false,(251407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[1, 16, 78, 29, 84, 26, 69],⟨areaIndex (2,7,9),true,(48611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[7, 33, 12, 76, 7],⟨areaIndex (2,5,8),false,(148969/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[8, 34, 13, 77, 76, 67],⟨areaIndex (3,8,9),true,(3741/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[8, 6, 31, 76, 72, 63, 12],⟨areaIndex (7,8,9),true,(60593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 20, 75, 32, 16, 72, 71],⟨areaIndex (3,4,7),true,(27131/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(27131/200000)⟩, ⟨areaIndex (7,8,9),true,(60593/500000)⟩, ⟨areaIndex (3,8,9),true,(3741/40000)⟩,
   ⟨areaIndex (2,5,8),false,(148969/250000)⟩, ⟨areaIndex (2,7,9),true,(48611/500000)⟩, ⟨areaIndex (1,8,9),false,(251407/500000)⟩,
   ⟨areaIndex (1,5,8),false,(414383/500000)⟩, ⟨areaIndex (1,2,8),true,(191233/1000000)⟩, ⟨areaIndex (4,5,7),true,(26897/200000)⟩,
   ⟨areaIndex (3,5,7),true,(48353/200000)⟩, ⟨areaIndex (2,4,5),false,(137111/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[50, 65, 2, 72, 81, 78, 4],⟨areaIndex (2,7,8),true,(59883/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[50, 65, 69, 10, 23, 101, 14],⟨areaIndex (0,1,7),true,(14711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[51, 66, 70, 11, 100, 99, 43],⟨areaIndex (0,2,7),true,(165317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[52, 67, 71, 12, 21, 15, 92],⟨areaIndex (1,2,7),true,(52791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[53, 68, 72, 13, 53],⟨areaIndex (3,7,9),false,(14993/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[54, 19, 7, 42, 23, 17, 94],⟨areaIndex (1,2,8),true,(218249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[55, 20, 8, 43, 55],⟨areaIndex (5,8,9),false,(125723/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[2, 8, 9, 76, 31, 101],⟨areaIndex (0,3,8),true,(83311/500000)⟩⟩,
   .regular ⟨.polynomial 0,[77, 29],⟨areaIndex (3,5,9),true,(71463/100000)⟩⟩, .regular ⟨.polynomial 36,[7, 101, 92],⟨areaIndex (0,1,8),true,(33311/100000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 96, 90],⟨areaIndex (1,2,3),true,(404249/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 96, 89],⟨areaIndex (1,2,4),true,(99291/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(99291/250000)⟩, ⟨areaIndex (1,2,3),true,(404249/1000000)⟩, ⟨areaIndex (0,1,8),true,(33311/100000)⟩,
   ⟨areaIndex (3,5,9),true,(71463/100000)⟩, ⟨areaIndex (0,3,8),true,(83311/500000)⟩, ⟨areaIndex (5,8,9),false,(125723/250000)⟩,
   ⟨areaIndex (1,2,8),true,(218249/1000000)⟩, ⟨areaIndex (3,7,9),false,(14993/31250)⟩, ⟨areaIndex (1,2,7),true,(52791/250000)⟩,
   ⟨areaIndex (0,2,7),true,(165317/1000000)⟩, ⟨areaIndex (0,1,7),true,(14711/100000)⟩, ⟨areaIndex (2,7,8),true,(59883/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[92, 11, 81],⟨areaIndex (2,3,7),true,(152883/500000)⟩⟩, .regular ⟨.polynomial 39,[82, 15, 14],⟨areaIndex (3,7,9),true,(307711/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 78, 15],⟨areaIndex (5,8,9),true,(164483/500000)⟩⟩, .regular ⟨.polynomial 7,[27, 94, 104, 97, 71],⟨areaIndex (2,5,9),true,(39049/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 90, 105, 44, 62],⟨areaIndex (2,4,9),true,(96223/1000000)⟩⟩, .regular ⟨.polynomial 42,[97, 8, 96, 54, 28],⟨areaIndex (3,8,9),true,(2391/25000)⟩⟩,
   .regular ⟨.polynomial 43,[118, 100, 54, 30, 72],⟨areaIndex (0,2,5),true,(115763/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 92, 112, 101, 29],⟨areaIndex (0,3,5),true,(126109/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 11, 0, 4, 31],⟨areaIndex (0,5,9),true,(112927/1000000)⟩⟩, .regular ⟨.polynomial 46,[33, 12, 109, 5, 32],⟨areaIndex (1,5,9),true,(41729/100000)⟩⟩,
   .regular ⟨.polynomial 12,[110, 86, 0, 31, 71],⟨areaIndex (1,5,7),true,(216779/1000000)⟩⟩, .regular ⟨.polynomial 13,[105, 87, 7, 32, 72],⟨areaIndex (2,5,7),true,(139283/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(139283/1000000)⟩, ⟨areaIndex (1,5,7),true,(216779/1000000)⟩, ⟨areaIndex (1,5,9),true,(41729/100000)⟩,
   ⟨areaIndex (0,5,9),true,(112927/1000000)⟩, ⟨areaIndex (0,3,5),true,(126109/1000000)⟩, ⟨areaIndex (0,2,5),true,(115763/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2391/25000)⟩, ⟨areaIndex (2,4,9),true,(96223/1000000)⟩, ⟨areaIndex (2,5,9),true,(39049/250000)⟩,
   ⟨areaIndex (5,8,9),true,(164483/500000)⟩, ⟨areaIndex (3,7,9),true,(307711/1000000)⟩, ⟨areaIndex (2,3,7),true,(152883/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[37, 103, 118, 113, 77],⟨areaIndex (0,2,9),true,(110383/1000000)⟩⟩, .regular ⟨.polynomial 48,[62, 114, 10, 14, 7, 37, 74],⟨areaIndex (1,2,8),true,(114733/500000)⟩⟩,
   .regular ⟨.polynomial 17,[95, 7, 118, 108, 18, 2, 29],⟨areaIndex (0,3,7),true,(46009/250000)⟩⟩, .regular ⟨.polynomial 18,[92, 109, 101, 100, 10, 64, 76],⟨areaIndex (2,4,8),true,(32327/250000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 106, 12, 28, 107, 36, 39],⟨areaIndex (4,7,9),true,(55213/500000)⟩⟩, .regular ⟨.polynomial 20,[112, 8, 121, 7, 19, 93, 22],⟨areaIndex (0,1,7),true,(31931/200000)⟩⟩,
   .regular ⟨.polynomial 50,[117, 15, 99, 8, 116, 94, 79],⟨areaIndex (1,7,8),true,(95821/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 32, 22, 123, 10, 100, 89],⟨areaIndex (5,7,8),true,(117191/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[130, 96, 12, 36, 13, 18, 43],⟨areaIndex (0,7,9),true,(123951/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 125, 2],⟨areaIndex (0,1,8),true,(87119/250000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 92, 16],⟨areaIndex (0,8,9),false,(4199/8000)⟩⟩, .regular ⟨.polynomial 27,[9, 121, 115],⟨areaIndex (1,2,3),true,(207733/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(207733/500000)⟩, ⟨areaIndex (0,8,9),false,(4199/8000)⟩, ⟨areaIndex (0,1,8),true,(87119/250000)⟩,
   ⟨areaIndex (0,7,9),true,(123951/1000000)⟩, ⟨areaIndex (5,7,8),true,(117191/1000000)⟩, ⟨areaIndex (1,7,8),true,(95821/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31931/200000)⟩, ⟨areaIndex (4,7,9),true,(55213/500000)⟩, ⟨areaIndex (2,4,8),true,(32327/250000)⟩,
   ⟨areaIndex (0,3,7),true,(46009/250000)⟩, ⟨areaIndex (1,2,8),true,(114733/500000)⟩, ⟨areaIndex (0,2,9),true,(110383/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[116, 8, 108],⟨areaIndex (2,3,4),true,(78827/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 36, 5],⟨areaIndex (2,5,8),true,(4703/12500)⟩⟩,
   .regular ⟨.polynomial 54,[110, 20, 103],⟨areaIndex (3,4,9),true,(7041/25000)⟩⟩, .regular ⟨.polynomial 55,[108, 21, 40],⟨areaIndex (3,7,9),true,(154913/500000)⟩⟩,
   .regular ⟨.polynomial 30,[48, 11, 104],⟨areaIndex (4,5,9),true,(337911/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 105, 42],⟨areaIndex (5,8,9),true,(331377/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 7] ⟨areaIndex (0,1,9),true,(169681/1000000)⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (1,2,5),true,(207733/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(171173/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[104, 44, 137, 42, 25, 127, 82],⟨areaIndex (3,5,7),true,(7991/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[104, 6, 13, 19, 139, 119, 5],⟨areaIndex (4,5,7),true,(150261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[53, 15, 16, 24, 136, 31, 121],⟨areaIndex (2,7,9),true,(50153/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(50153/500000)⟩, ⟨areaIndex (4,5,7),true,(150261/1000000)⟩, ⟨areaIndex (3,5,7),true,(7991/31250)⟩,
   ⟨areaIndex (2,4,5),false,(171173/250000)⟩, ⟨areaIndex (1,2,5),true,(207733/500000)⟩, ⟨areaIndex (0,1,9),true,(169681/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(331377/1000000)⟩, ⟨areaIndex (4,5,9),true,(337911/1000000)⟩, ⟨areaIndex (3,7,9),true,(154913/500000)⟩,
   ⟨areaIndex (3,4,9),true,(7041/25000)⟩, ⟨areaIndex (2,5,8),true,(4703/12500)⟩, ⟨areaIndex (2,3,4),true,(78827/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[59, 85, 10, 128, 32, 97],⟨areaIndex (5,8,9),false,(49757/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[4, 2, 25, 127, 123, 114, 7],⟨areaIndex (7,8,9),true,(62689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[100, 115, 32, 122, 37, 128, 2],⟨areaIndex (2,7,8),true,(61983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[100, 115, 11, 5, 149, 32, 26],⟨areaIndex (0,2,7),true,(179063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,3, false⟩,[101, 116, 12, 6, 32, 110],⟨areaIndex (0,3,7),false,(43737/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[102, 117, 13, 7, 17, 9, 142],⟨areaIndex (1,2,7),true,(252473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[103, 118, 14, 8, 65, 133],⟨areaIndex (2,3,7),false,(48951/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[104, 119, 15, 9, 137, 39],⟨areaIndex (2,5,7),true,(141957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[105, 120, 16, 10, 105],⟨areaIndex (3,7,9),false,(465829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[106, 15, 39, 94, 21, 13, 146],⟨areaIndex (1,2,8),true,(5241/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[1, 8, 40, 127, 31, 152],⟨areaIndex (0,3,8),true,(176337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[10, 9, 123, 27, 132, 131, 20],⟨areaIndex (3,4,7),true,(137429/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(137429/1000000)⟩, ⟨areaIndex (0,3,8),true,(176337/1000000)⟩, ⟨areaIndex (1,2,8),true,(5241/20000)⟩,
   ⟨areaIndex (3,7,9),false,(465829/1000000)⟩, ⟨areaIndex (2,5,7),true,(141957/1000000)⟩, ⟨areaIndex (2,3,7),false,(48951/100000)⟩,
   ⟨areaIndex (1,2,7),true,(252473/1000000)⟩, ⟨areaIndex (0,3,7),false,(43737/125000)⟩, ⟨areaIndex (0,2,7),true,(179063/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(61983/500000)⟩, ⟨areaIndex (7,8,9),true,(62689/500000)⟩, ⟨areaIndex (5,8,9),false,(49757/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[129, 28],⟨areaIndex (3,5,9),true,(717041/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 147, 141],⟨areaIndex (1,2,3),true,(8961/20000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 147, 140],⟨areaIndex (1,2,4),true,(438473/1000000)⟩⟩, .regular ⟨.polynomial 38,[143, 12, 132],⟨areaIndex (2,3,7),true,(154983/500000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 13, 32],⟨areaIndex (2,5,8),true,(191557/500000)⟩⟩, .regular ⟨.polynomial 39,[134, 47, 15],⟨areaIndex (3,7,9),true,(157009/500000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 130, 16],⟨areaIndex (5,8,9),true,(335569/1000000)⟩⟩, .regular ⟨.polynomial 7,[23, 146, 156, 149, 123],⟨areaIndex (2,5,9),true,(164737/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 142, 157, 40, 114],⟨areaIndex (2,4,9),true,(12993/125000)⟩⟩, .regular ⟨.polynomial 42,[149, 8, 148, 106, 80],⟨areaIndex (3,8,9),true,(95887/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[170, 152, 50, 26, 124],⟨areaIndex (0,2,5),true,(64677/500000)⟩⟩, .regular ⟨.polynomial 44,[0, 144, 164, 153, 26],⟨areaIndex (0,3,5),true,(64057/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(64057/500000)⟩, ⟨areaIndex (0,2,5),true,(64677/500000)⟩, ⟨areaIndex (3,8,9),true,(95887/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(12993/125000)⟩, ⟨areaIndex (2,5,9),true,(164737/1000000)⟩, ⟨areaIndex (5,8,9),true,(335569/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(157009/500000)⟩, ⟨areaIndex (2,5,8),true,(191557/500000)⟩, ⟨areaIndex (2,3,7),true,(154983/500000)⟩,
   ⟨areaIndex (1,2,4),true,(438473/1000000)⟩, ⟨areaIndex (1,2,3),true,(8961/20000)⟩, ⟨areaIndex (3,5,9),true,(717041/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[1, 11, 0, 4, 83],⟨areaIndex (0,5,9),true,(125531/1000000)⟩⟩, .regular ⟨.polynomial 57,[29, 27, 161, 17, 84],⟨areaIndex (1,5,7),true,(7641/31250)⟩⟩,
   .regular ⟨.polynomial 46,[30, 13, 162, 6, 85],⟨areaIndex (1,5,9),true,(29767/62500)⟩⟩, .regular ⟨.polynomial 13,[157, 139, 7, 29, 124],⟨areaIndex (2,5,7),true,(144639/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 145, 168, 12, 23],⟨areaIndex (2,7,8),true,(6499/50000)⟩⟩, .regular ⟨.polynomial 47,[34, 156, 171, 166, 130],⟨areaIndex (0,2,9),true,(114103/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[165, 13, 147, 34, 164, 2, 89],⟨areaIndex (1,7,8),true,(96713/1000000)⟩⟩, .regular ⟨.polynomial 18,[144, 161, 153, 152, 10, 116, 128],⟨areaIndex (2,4,8),true,(1051/8000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 158, 12, 20, 159, 33, 91],⟨areaIndex (4,7,9),true,(11389/100000)⟩⟩, .regular ⟨.polynomial 20,[2, 8, 173, 6, 47, 145, 32],⟨areaIndex (0,1,7),true,(178551/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[151, 9, 174, 21, 23, 146, 33],⟨areaIndex (0,3,7),true,(95221/500000)⟩⟩, .regular ⟨.polynomial 50,[170, 16, 152, 8, 169, 147, 132],⟨areaIndex (1,7,8),true,(103309/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(103309/1000000)⟩, ⟨areaIndex (0,3,7),true,(95221/500000)⟩, ⟨areaIndex (0,1,7),true,(178551/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11389/100000)⟩, ⟨areaIndex (2,4,8),true,(1051/8000)⟩, ⟨areaIndex (1,7,8),true,(96713/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(114103/1000000)⟩, ⟨areaIndex (2,7,8),true,(6499/50000)⟩, ⟨areaIndex (2,5,7),true,(144639/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(29767/62500)⟩, ⟨areaIndex (1,5,7),true,(7641/31250)⟩, ⟨areaIndex (0,5,9),true,(125531/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[12, 34, 23, 176, 11, 153, 142],⟨areaIndex (5,7,8),true,(29989/250000)⟩⟩, .regular ⟨.polynomial 52,[183, 149, 13, 37, 14, 19, 96],⟨areaIndex (0,7,9),true,(2033/15625)⟩⟩,
   .regular ⟨.polynomial 25,[4, 178, 2],⟨areaIndex (0,1,8),true,(18743/50000)⟩⟩, .regular ⟨.polynomial 53,[28, 145, 17],⟨areaIndex (0,8,9),false,(514913/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[168, 8, 160],⟨areaIndex (2,3,4),true,(2539/8000)⟩⟩, .regular ⟨.polynomial 60,[169, 12, 158],⟨areaIndex (2,3,7),true,(15799/50000)⟩⟩,
   .regular ⟨.polynomial 61,[168, 14, 43],⟨areaIndex (2,4,5),true,(3879/10000)⟩⟩, .regular ⟨.polynomial 29,[15, 14, 6],⟨areaIndex (2,5,8),true,(15783/40000)⟩⟩,
   .regular ⟨.polynomial 54,[164, 22, 157],⟨areaIndex (3,4,9),true,(281887/1000000)⟩⟩, .regular ⟨.polynomial 55,[162, 23, 43],⟨areaIndex (3,7,9),true,(62853/200000)⟩⟩,
   .regular ⟨.polynomial 30,[47, 13, 158],⟨areaIndex (4,5,9),true,(357151/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 159, 45],⟨areaIndex (5,8,9),true,(169167/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(169167/500000)⟩, ⟨areaIndex (4,5,9),true,(357151/1000000)⟩, ⟨areaIndex (3,7,9),true,(62853/200000)⟩,
   ⟨areaIndex (3,4,9),true,(281887/1000000)⟩, ⟨areaIndex (2,5,8),true,(15783/40000)⟩, ⟨areaIndex (2,4,5),true,(3879/10000)⟩,
   ⟨areaIndex (2,3,7),true,(15799/50000)⟩, ⟨areaIndex (2,3,4),true,(2539/8000)⟩, ⟨areaIndex (0,8,9),false,(514913/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(18743/50000)⟩, ⟨areaIndex (0,7,9),true,(2033/15625)⟩, ⟨areaIndex (5,7,8),true,(29989/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 8] ⟨areaIndex (0,1,9),true,(186179/1000000)⟩, .regular ⟨.polynomial 33,[35],⟨areaIndex (1,2,5),true,(8961/20000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (2,4,5),false,(5461/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[158, 22, 191, 47, 27, 181, 136],⟨areaIndex (3,5,7),true,(129447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[158, 6, 14, 17, 158],⟨areaIndex (0,3,7),false,(8569/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[159, 7, 15, 18, 159],⟨areaIndex (0,7,9),false,(28243/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[160, 8, 16, 19, 195, 175, 7],⟨areaIndex (4,5,7),true,(156909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[109, 18, 19, 29, 192, 35, 177],⟨areaIndex (2,7,9),true,(50971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[115, 141, 12, 184, 36, 153],⟨areaIndex (5,8,9),false,(123879/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[50, 174, 28, 185, 14, 178, 2],⟨areaIndex (4,5,8),true,(10073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[7, 3, 30, 184, 180, 171, 10],⟨areaIndex (7,8,9),true,(15803/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[156, 171, 13, 7, 205, 36, 29],⟨areaIndex (0,2,7),true,(46549/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(46549/250000)⟩, ⟨areaIndex (7,8,9),true,(15803/125000)⟩, ⟨areaIndex (4,5,8),true,(10073/62500)⟩,
   ⟨areaIndex (5,8,9),false,(123879/250000)⟩, ⟨areaIndex (2,7,9),true,(50971/500000)⟩, ⟨areaIndex (4,5,7),true,(156909/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(28243/100000)⟩, ⟨areaIndex (0,3,7),false,(8569/25000)⟩, ⟨areaIndex (3,5,7),true,(129447/500000)⟩,
   ⟨areaIndex (2,4,5),false,(5461/8000)⟩, ⟨areaIndex (1,2,5),true,(8961/20000)⟩, ⟨areaIndex (0,1,9),true,(186179/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[157, 172, 14, 8, 46, 10, 197],⟨areaIndex (1,2,7),true,(135261/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[158, 173, 15, 9, 120, 188],⟨areaIndex (2,3,7),false,(121401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[159, 174, 16, 10, 192, 42],⟨areaIndex (2,5,7),true,(72641/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[160, 175, 17, 11, 160],⟨areaIndex (3,7,9),false,(462647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[161, 16, 42, 149, 50, 14, 201],⟨areaIndex (1,2,8),true,(8821/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[1, 6, 43, 182, 30, 207],⟨areaIndex (0,3,8),true,(5593/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[9, 7, 178, 29, 187, 186, 21],⟨areaIndex (3,4,7),true,(69363/500000)⟩⟩, .regular ⟨.polynomial 0,[184, 30],⟨areaIndex (3,5,9),true,(359903/500000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 202, 196],⟨areaIndex (1,2,3),true,(29267/62500)⟩⟩, .regular ⟨.polynomial 37,[8, 202, 195],⟨areaIndex (1,2,4),true,(228261/500000)⟩⟩,
   .regular ⟨.polynomial 39,[187, 48, 11],⟨areaIndex (3,7,9),true,(315311/1000000)⟩⟩, .regular ⟨.polynomial 40,[34, 183, 12],⟨areaIndex (5,8,9),true,(16969/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16969/50000)⟩, ⟨areaIndex (3,7,9),true,(315311/1000000)⟩, ⟨areaIndex (1,2,4),true,(228261/500000)⟩,
   ⟨areaIndex (1,2,3),true,(29267/62500)⟩, ⟨areaIndex (3,5,9),true,(359903/500000)⟩, ⟨areaIndex (3,4,7),true,(69363/500000)⟩,
   ⟨areaIndex (0,3,8),true,(5593/31250)⟩, ⟨areaIndex (1,2,8),true,(8821/31250)⟩, ⟨areaIndex (3,7,9),false,(462647/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(72641/500000)⟩, ⟨areaIndex (2,3,7),false,(121401/250000)⟩, ⟨areaIndex (1,2,7),true,(135261/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[22, 199, 209, 202, 176],⟨areaIndex (2,5,9),true,(169103/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 195, 210, 41, 167],⟨areaIndex (2,4,9),true,(53813/500000)⟩⟩,
   .regular ⟨.polynomial 42,[202, 6, 201, 159, 133],⟨areaIndex (3,8,9),true,(96171/1000000)⟩⟩, .regular ⟨.polynomial 43,[223, 205, 51, 25, 177],⟨areaIndex (0,2,5),true,(134411/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 197, 217, 206, 25],⟨areaIndex (0,3,5),true,(129191/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 9, 0, 4, 136],⟨areaIndex (0,5,9),true,(32689/250000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 26, 214, 15, 137],⟨areaIndex (1,5,7),true,(129127/500000)⟩⟩, .regular ⟨.polynomial 46,[29, 11, 215, 6, 138],⟨areaIndex (1,5,9),true,(126829/250000)⟩⟩,
   .regular ⟨.polynomial 13,[210, 192, 7, 28, 177],⟨areaIndex (2,5,7),true,(14667/100000)⟩⟩, .regular ⟨.polynomial 58,[21, 198, 221, 39, 28],⟨areaIndex (2,7,8),true,(136253/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[33, 209, 224, 219, 183],⟨areaIndex (0,2,9),true,(116283/1000000)⟩⟩, .regular ⟨.polynomial 18,[196, 213, 205, 204, 9, 168, 180],⟨areaIndex (2,4,8),true,(132361/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(132361/1000000)⟩, ⟨areaIndex (0,2,9),true,(116283/1000000)⟩, ⟨areaIndex (2,7,8),true,(136253/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(14667/100000)⟩, ⟨areaIndex (1,5,9),true,(126829/250000)⟩, ⟨areaIndex (1,5,7),true,(129127/500000)⟩,
   ⟨areaIndex (0,5,9),true,(32689/250000)⟩, ⟨areaIndex (0,3,5),true,(129191/1000000)⟩, ⟨areaIndex (0,2,5),true,(134411/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96171/1000000)⟩, ⟨areaIndex (2,4,9),true,(53813/500000)⟩, ⟨areaIndex (2,5,9),true,(169103/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[16, 210, 11, 17, 211, 29, 143],⟨areaIndex (4,7,9),true,(115759/1000000)⟩⟩, .regular ⟨.polynomial 20,[49, 7, 225, 5, 46, 197, 28],⟨areaIndex (0,1,7),true,(19283/100000)⟩⟩,
   .regular ⟨.polynomial 22,[203, 8, 226, 18, 20, 198, 29],⟨areaIndex (0,3,7),true,(96613/500000)⟩⟩, .regular ⟨.polynomial 50,[222, 15, 204, 7, 221, 199, 184],⟨areaIndex (1,7,8),true,(107289/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 29, 20, 228, 10, 205, 194],⟨areaIndex (5,7,8),true,(121243/1000000)⟩⟩, .regular ⟨.polynomial 52,[235, 201, 12, 33, 13, 18, 148],⟨areaIndex (0,7,9),true,(132407/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 202, 226, 34, 40, 19, 149],⟨areaIndex (1,7,9),true,(295249/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 231, 3],⟨areaIndex (0,1,8),true,(393119/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 38, 1],⟨areaIndex (0,1,9),true,(205649/1000000)⟩⟩, .regular ⟨.polynomial 64,[33, 6, 51],⟨areaIndex (0,2,3),true,(347701/500000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 200, 19],⟨areaIndex (0,8,9),false,(51199/100000)⟩⟩, .regular ⟨.polynomial 65,[228, 4, 10],⟨areaIndex (1,4,9),true,(63001/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(63001/125000)⟩, ⟨areaIndex (0,8,9),false,(51199/100000)⟩, ⟨areaIndex (0,2,3),true,(347701/500000)⟩,
   ⟨areaIndex (0,1,9),true,(205649/1000000)⟩, ⟨areaIndex (0,1,8),true,(393119/1000000)⟩, ⟨areaIndex (1,7,9),true,(295249/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(132407/1000000)⟩, ⟨areaIndex (5,7,8),true,(121243/1000000)⟩, ⟨areaIndex (1,7,8),true,(107289/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(96613/500000)⟩, ⟨areaIndex (0,1,7),true,(19283/100000)⟩, ⟨areaIndex (4,7,9),true,(115759/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[224, 12, 216],⟨areaIndex (2,3,4),true,(318361/1000000)⟩⟩, .regular ⟨.polynomial 60,[225, 15, 214],⟨areaIndex (2,3,7),true,(322253/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[224, 17, 43],⟨areaIndex (2,4,5),true,(396579/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 17, 10],⟨areaIndex (2,5,8),true,(202083/500000)⟩⟩,
   .regular ⟨.polynomial 54,[220, 25, 213],⟨areaIndex (3,4,9),true,(282171/1000000)⟩⟩, .regular ⟨.polynomial 55,[218, 26, 42],⟨areaIndex (3,7,9),true,(63119/200000)⟩⟩,
   .regular ⟨.polynomial 30,[47, 17, 214],⟨areaIndex (4,5,9),true,(91417/250000)⟩⟩, .regular ⟨.polynomial 31,[14, 215, 44],⟨areaIndex (5,8,9),true,(340667/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[35],⟨areaIndex (1,2,5),true,(29267/62500)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (2,4,5),false,(681639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[213, 24, 246, 46, 29, 236, 191],⟨areaIndex (3,5,7),true,(26053/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[213, 5, 17, 20, 213],⟨areaIndex (0,3,7),false,(67827/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(67827/200000)⟩, ⟨areaIndex (3,5,7),true,(26053/100000)⟩, ⟨areaIndex (2,4,5),false,(681639/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(29267/62500)⟩, ⟨areaIndex (5,8,9),true,(340667/1000000)⟩, ⟨areaIndex (4,5,9),true,(91417/250000)⟩,
   ⟨areaIndex (3,7,9),true,(63119/200000)⟩, ⟨areaIndex (3,4,9),true,(282171/1000000)⟩, ⟨areaIndex (2,5,8),true,(202083/500000)⟩,
   ⟨areaIndex (2,4,5),true,(396579/1000000)⟩, ⟨areaIndex (2,3,7),true,(322253/1000000)⟩, ⟨areaIndex (2,3,4),true,(318361/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[214, 6, 18, 21, 214],⟨areaIndex (0,7,9),false,(69579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[14, 50, 19, 249, 250, 51, 6],⟨areaIndex (4,5,7),true,(160157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[164, 21, 22, 31, 247, 37, 232],⟨areaIndex (2,7,9),true,(25713/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[170, 196, 11, 239, 38, 208],⟨areaIndex (5,8,9),false,(247233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[50, 229, 30, 240, 13, 233, 2],⟨areaIndex (4,5,8),true,(164001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[7, 3, 32, 239, 235, 226, 9],⟨areaIndex (7,8,9),true,(12679/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[211, 226, 12, 7, 20, 38, 31],⟨areaIndex (0,2,7),true,(189427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[212, 227, 13, 8, 174, 242],⟨areaIndex (2,3,7),false,(96719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[213, 228, 14, 9, 246, 43],⟨areaIndex (2,5,7),true,(14701/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[214, 229, 15, 10, 214],⟨areaIndex (3,7,9),false,(461011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[215, 14, 43, 203, 49, 13, 255],⟨areaIndex (1,2,8),true,(147129/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[1, 5, 44, 236, 32, 261],⟨areaIndex (0,3,8),true,(180309/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(180309/1000000)⟩, ⟨areaIndex (1,2,8),true,(147129/500000)⟩, ⟨areaIndex (3,7,9),false,(461011/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(14701/100000)⟩, ⟨areaIndex (2,3,7),false,(96719/200000)⟩, ⟨areaIndex (0,2,7),true,(189427/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(12679/100000)⟩, ⟨areaIndex (4,5,8),true,(164001/1000000)⟩, ⟨areaIndex (5,8,9),false,(247233/500000)⟩,
   ⟨areaIndex (2,7,9),true,(25713/250000)⟩, ⟨areaIndex (4,5,7),true,(160157/1000000)⟩, ⟨areaIndex (0,7,9),false,(69579/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[8, 6, 232, 31, 241, 240, 19],⟨areaIndex (3,4,7),true,(17423/125000)⟩⟩, .regular ⟨.polynomial 0,[238, 32],⟨areaIndex (3,5,9),true,(721093/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 35, 24],⟨areaIndex (0,2,3),true,(352453/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 257, 251],⟨areaIndex (1,2,3),true,(240129/500000)⟩⟩,
   .regular ⟨.polynomial 39,[241, 49, 10],⟨areaIndex (3,7,9),true,(315961/1000000)⟩⟩, .regular ⟨.polynomial 40,[36, 237, 11],⟨areaIndex (5,8,9),true,(341033/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 253, 263, 256, 230],⟨areaIndex (2,5,9),true,(171813/1000000)⟩⟩, .regular ⟨.polynomial 42,[255, 5, 254, 212, 186],⟨areaIndex (3,8,9),true,(96303/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[276, 258, 51, 23, 230],⟨areaIndex (0,2,5),true,(137537/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 250, 270, 259, 23],⟨areaIndex (0,3,5),true,(25961/200000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 8, 0, 3, 189],⟨areaIndex (0,5,9),true,(26787/200000)⟩⟩, .regular ⟨.polynomial 57,[26, 24, 267, 14, 190],⟨areaIndex (1,5,7),true,(133211/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(133211/500000)⟩, ⟨areaIndex (0,5,9),true,(26787/200000)⟩, ⟨areaIndex (0,3,5),true,(25961/200000)⟩,
   ⟨areaIndex (0,2,5),true,(137537/1000000)⟩, ⟨areaIndex (3,8,9),true,(96303/1000000)⟩, ⟨areaIndex (2,5,9),true,(171813/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(341033/1000000)⟩, ⟨areaIndex (3,7,9),true,(315961/1000000)⟩, ⟨areaIndex (1,2,3),true,(240129/500000)⟩,
   ⟨areaIndex (0,2,3),true,(352453/500000)⟩, ⟨areaIndex (3,5,9),true,(721093/1000000)⟩, ⟨areaIndex (3,4,7),true,(17423/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[27, 10, 268, 5, 191],⟨areaIndex (1,5,9),true,(26323/50000)⟩⟩, .regular ⟨.polynomial 13,[263, 245, 6, 26, 230],⟨areaIndex (2,5,7),true,(36969/250000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 251, 274, 36, 26],⟨areaIndex (2,7,8),true,(35079/250000)⟩⟩, .regular ⟨.polynomial 47,[42, 262, 277, 272, 236],⟨areaIndex (0,2,9),true,(23771/200000)⟩⟩,
   .regular ⟨.polynomial 67,[273, 249, 40, 258, 189],⟨areaIndex (2,4,9),true,(55211/500000)⟩⟩, .regular ⟨.polynomial 18,[250, 267, 259, 258, 0, 222, 234],⟨areaIndex (2,4,8),true,(13311/100000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 264, 11, 17, 265, 28, 197],⟨areaIndex (4,7,9),true,(116763/1000000)⟩⟩, .regular ⟨.polynomial 20,[51, 8, 279, 6, 47, 251, 27],⟨areaIndex (0,1,7),true,(202017/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[257, 9, 280, 18, 20, 252, 28],⟨areaIndex (0,3,7),true,(194727/1000000)⟩⟩, .regular ⟨.polynomial 50,[276, 15, 258, 8, 275, 253, 238],⟨areaIndex (1,7,8),true,(3427/31250)⟩⟩,
   .regular ⟨.polynomial 51,[12, 28, 20, 282, 11, 259, 248],⟨areaIndex (5,7,8),true,(121929/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 255, 13, 32, 14, 18, 202],⟨areaIndex (0,7,9),true,(134909/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(134909/1000000)⟩, ⟨areaIndex (5,7,8),true,(121929/1000000)⟩, ⟨areaIndex (1,7,8),true,(3427/31250)⟩,
   ⟨areaIndex (0,3,7),true,(194727/1000000)⟩, ⟨areaIndex (0,1,7),true,(202017/1000000)⟩, ⟨areaIndex (4,7,9),true,(116763/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(13311/100000)⟩, ⟨areaIndex (2,4,9),true,(55211/500000)⟩, ⟨areaIndex (0,2,9),true,(23771/200000)⟩,
   ⟨areaIndex (2,7,8),true,(35079/250000)⟩, ⟨areaIndex (2,5,7),true,(36969/250000)⟩, ⟨areaIndex (1,5,9),true,(26323/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 62,[20, 256, 280, 33, 39, 19, 203],⟨areaIndex (1,7,9),true,(15233/50000)⟩⟩, .regular ⟨.polynomial 25,[5, 285, 3],⟨areaIndex (0,1,8),true,(404681/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 37, 1],⟨areaIndex (0,1,9),true,(228361/1000000)⟩⟩, .regular ⟨.polynomial 64,[32, 6, 49],⟨areaIndex (0,2,3),true,(706407/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 254, 4],⟨areaIndex (3,7,9),false,(457501/1000000)⟩⟩, .regular ⟨.polynomial 53,[29, 255, 21],⟨areaIndex (0,8,9),false,(20421/40000)⟩⟩,
   .regular ⟨.polynomial 65,[283, 5, 11],⟨areaIndex (1,4,9),true,(514423/1000000)⟩⟩, .regular ⟨.polynomial 28,[279, 13, 271],⟨areaIndex (2,3,4),true,(31911/100000)⟩⟩,
   .regular ⟨.polynomial 60,[280, 17, 269],⟨areaIndex (2,3,7),true,(81579/250000)⟩⟩, .regular ⟨.polynomial 61,[279, 19, 43],⟨areaIndex (2,4,5),true,(401033/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 19, 11],⟨areaIndex (2,5,8),true,(410121/1000000)⟩⟩, .regular ⟨.polynomial 54,[275, 27, 268],⟨areaIndex (3,4,9),true,(282303/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(282303/1000000)⟩, ⟨areaIndex (2,5,8),true,(410121/1000000)⟩, ⟨areaIndex (2,4,5),true,(401033/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(81579/250000)⟩, ⟨areaIndex (2,3,4),true,(31911/100000)⟩, ⟨areaIndex (1,4,9),true,(514423/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(20421/40000)⟩, ⟨areaIndex (3,7,9),false,(457501/1000000)⟩, ⟨areaIndex (0,2,3),true,(706407/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(228361/1000000)⟩, ⟨areaIndex (0,1,8),true,(404681/1000000)⟩, ⟨areaIndex (1,7,9),true,(15233/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 55,[273, 28, 42],⟨areaIndex (3,7,9),true,(316093/1000000)⟩⟩, .regular ⟨.polynomial 30,[47, 18, 269],⟨areaIndex (4,5,9),true,(1156/3125)⟩⟩,
   .regular ⟨.polynomial 31,[15, 270, 44],⟨areaIndex (5,8,9),true,(341719/1000000)⟩⟩, .regular ⟨.polynomial 33,[35],⟨areaIndex (1,2,5),true,(240129/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (2,4,5),false,(68089/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[268, 26, 301, 46, 31, 291, 246],⟨areaIndex (3,5,7),true,(26133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[268, 5, 18, 21, 268],⟨areaIndex (0,3,7),false,(67227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[269, 6, 19, 22, 269],⟨areaIndex (0,7,9),false,(276317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[14, 50, 20, 304, 305, 51, 6],⟨areaIndex (4,5,7),true,(162207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[219, 22, 23, 33, 302, 38, 287],⟨areaIndex (2,7,9),true,(25857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[225, 251, 11, 294, 39, 263],⟨areaIndex (5,8,9),false,(246907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[51, 284, 32, 295, 13, 288, 2],⟨areaIndex (4,5,8),true,(82773/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(82773/500000)⟩, ⟨areaIndex (5,8,9),false,(246907/500000)⟩, ⟨areaIndex (2,7,9),true,(25857/250000)⟩,
   ⟨areaIndex (4,5,7),true,(162207/1000000)⟩, ⟨areaIndex (0,7,9),false,(276317/1000000)⟩, ⟨areaIndex (0,3,7),false,(67227/200000)⟩,
   ⟨areaIndex (3,5,7),true,(26133/100000)⟩, ⟨areaIndex (2,4,5),false,(68089/100000)⟩, ⟨areaIndex (1,2,5),true,(240129/500000)⟩,
   ⟨areaIndex (5,8,9),true,(341719/1000000)⟩, ⟨areaIndex (4,5,9),true,(1156/3125)⟩, ⟨areaIndex (3,7,9),true,(316093/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[7, 3, 34, 294, 290, 281, 9],⟨areaIndex (7,8,9),true,(126971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[266, 281, 12, 7, 21, 40, 33],⟨areaIndex (0,2,7),true,(48297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[267, 282, 13, 8, 229, 297],⟨areaIndex (2,3,7),false,(482613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[268, 283, 14, 9, 301, 44],⟨areaIndex (2,5,7),true,(29609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[269, 13, 44, 257, 48, 12, 309],⟨areaIndex (1,2,8),true,(301249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[24, 4, 45, 290, 32, 315],⟨areaIndex (0,3,8),true,(11379/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[7, 5, 286, 31, 295, 294, 18],⟨areaIndex (3,4,7),true,(139741/1000000)⟩⟩, .regular ⟨.polynomial 0,[292, 32],⟨areaIndex (3,5,9),true,(721779/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[6, 35, 23],⟨areaIndex (0,2,3),true,(714231/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 311, 305],⟨areaIndex (1,2,3),true,(487249/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[295, 50, 9],⟨areaIndex (3,7,9),true,(158137/500000)⟩⟩, .regular ⟨.polynomial 40,[36, 291, 10],⟨areaIndex (5,8,9),true,(3419/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(3419/10000)⟩, ⟨areaIndex (3,7,9),true,(158137/500000)⟩, ⟨areaIndex (1,2,3),true,(487249/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(714231/1000000)⟩, ⟨areaIndex (3,5,9),true,(721779/1000000)⟩, ⟨areaIndex (3,4,7),true,(139741/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(11379/62500)⟩, ⟨areaIndex (1,2,8),true,(301249/1000000)⟩, ⟨areaIndex (2,5,7),true,(29609/200000)⟩,
   ⟨areaIndex (2,3,7),false,(482613/1000000)⟩, ⟨areaIndex (0,2,7),true,(48297/250000)⟩, ⟨areaIndex (7,8,9),true,(126971/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 7,[20, 307, 317, 310, 284],⟨areaIndex (2,5,9),true,(173419/1000000)⟩⟩, .regular ⟨.polynomial 42,[309, 5, 308, 266, 240],⟨areaIndex (3,8,9),true,(96373/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[330, 312, 52, 22, 284],⟨areaIndex (0,2,5),true,(139399/1000000)⟩⟩, .regular ⟨.polynomial 11,[331, 7, 53, 50, 285],⟨areaIndex (0,5,9),true,(136807/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 305, 325, 314, 23],⟨areaIndex (0,3,5),true,(65101/500000)⟩⟩, .regular ⟨.polynomial 57,[25, 23, 321, 13, 244],⟨areaIndex (1,5,7),true,(271217/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 10, 322, 5, 245],⟨areaIndex (1,5,9),true,(268897/500000)⟩⟩, .regular ⟨.polynomial 13,[317, 299, 6, 25, 284],⟨areaIndex (2,5,7),true,(1857/12500)⟩⟩,
   .regular ⟨.polynomial 58,[18, 305, 328, 35, 25],⟨areaIndex (2,7,8),true,(143733/1000000)⟩⟩, .regular ⟨.polynomial 47,[42, 316, 331, 326, 290],⟨areaIndex (0,2,9),true,(1904/15625)⟩⟩,
   .regular ⟨.polynomial 67,[327, 303, 39, 312, 243],⟨areaIndex (2,4,9),true,(28087/250000)⟩⟩, .regular ⟨.polynomial 18,[304, 321, 313, 312, 0, 276, 288],⟨areaIndex (2,4,8),true,(66813/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(66813/500000)⟩, ⟨areaIndex (2,4,9),true,(28087/250000)⟩, ⟨areaIndex (0,2,9),true,(1904/15625)⟩,
   ⟨areaIndex (2,7,8),true,(143733/1000000)⟩, ⟨areaIndex (2,5,7),true,(1857/12500)⟩, ⟨areaIndex (1,5,9),true,(268897/500000)⟩,
   ⟨areaIndex (1,5,7),true,(271217/1000000)⟩, ⟨areaIndex (0,3,5),true,(65101/500000)⟩, ⟨areaIndex (0,5,9),true,(136807/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(139399/1000000)⟩, ⟨areaIndex (3,8,9),true,(96373/1000000)⟩, ⟨areaIndex (2,5,9),true,(173419/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[16, 318, 11, 17, 319, 27, 251],⟨areaIndex (4,7,9),true,(58679/500000)⟩⟩, .regular ⟨.polynomial 20,[51, 9, 333, 6, 47, 305, 26],⟨areaIndex (0,1,7),true,(207877/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[311, 10, 334, 18, 20, 306, 27],⟨areaIndex (0,3,7),true,(39197/200000)⟩⟩, .regular ⟨.polynomial 50,[330, 15, 312, 8, 329, 307, 292],⟨areaIndex (1,7,8),true,(111057/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 27, 20, 336, 12, 313, 302],⟨areaIndex (5,7,8),true,(30611/250000)⟩⟩, .regular ⟨.polynomial 52,[20, 309, 12, 31, 14, 18, 256],⟨areaIndex (0,7,9),true,(13669/100000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 310, 334, 32, 38, 19, 257],⟨areaIndex (1,7,9),true,(62047/200000)⟩⟩, .regular ⟨.polynomial 25,[5, 339, 3],⟨areaIndex (0,1,8),true,(205967/500000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 36, 1],⟨areaIndex (0,1,9),true,(48359/200000)⟩⟩, .regular ⟨.polynomial 64,[31, 6, 48],⟨areaIndex (0,2,3),true,(715489/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 308, 4],⟨areaIndex (3,7,9),false,(227231/500000)⟩⟩, .regular ⟨.polynomial 53,[29, 309, 21],⟨areaIndex (0,8,9),false,(5087/10000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(5087/10000)⟩, ⟨areaIndex (3,7,9),false,(227231/500000)⟩, ⟨areaIndex (0,2,3),true,(715489/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(48359/200000)⟩, ⟨areaIndex (0,1,8),true,(205967/500000)⟩, ⟨areaIndex (1,7,9),true,(62047/200000)⟩,
   ⟨areaIndex (0,7,9),true,(13669/100000)⟩, ⟨areaIndex (5,7,8),true,(30611/250000)⟩, ⟨areaIndex (1,7,8),true,(111057/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(39197/200000)⟩, ⟨areaIndex (0,1,7),true,(207877/1000000)⟩, ⟨areaIndex (4,7,9),true,(58679/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 65,[337, 5, 11],⟨areaIndex (1,4,9),true,(520593/1000000)⟩⟩, .regular ⟨.polynomial 28,[333, 13, 325],⟨areaIndex (2,3,4),true,(159813/500000)⟩⟩,
   .regular ⟨.polynomial 60,[334, 17, 323],⟨areaIndex (2,3,7),true,(329733/1000000)⟩⟩, .regular ⟨.polynomial 61,[333, 19, 42],⟨areaIndex (2,4,5),true,(403767/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 19, 11],⟨areaIndex (2,5,8),true,(414737/1000000)⟩⟩, .regular ⟨.polynomial 54,[329, 27, 322],⟨areaIndex (3,4,9),true,(282373/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[327, 28, 41],⟨areaIndex (3,7,9),true,(39543/125000)⟩⟩, .regular ⟨.polynomial 30,[46, 18, 323],⟨areaIndex (4,5,9),true,(74513/200000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 324, 43],⟨areaIndex (5,8,9),true,(68483/200000)⟩⟩, .regular ⟨.polynomial 33,[35],⟨areaIndex (1,2,5),true,(487249/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (2,4,5),false,(340187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[322, 26, 355, 45, 30, 345, 300],⟨areaIndex (3,5,7),true,(52417/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(52417/200000)⟩, ⟨areaIndex (2,4,5),false,(340187/500000)⟩, ⟨areaIndex (1,2,5),true,(487249/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(68483/200000)⟩, ⟨areaIndex (4,5,9),true,(74513/200000)⟩, ⟨areaIndex (3,7,9),true,(39543/125000)⟩,
   ⟨areaIndex (3,4,9),true,(282373/1000000)⟩, ⟨areaIndex (2,5,8),true,(414737/1000000)⟩, ⟨areaIndex (2,4,5),true,(403767/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(329733/1000000)⟩, ⟨areaIndex (2,3,4),true,(159813/500000)⟩, ⟨areaIndex (1,4,9),true,(520593/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[322, 5, 18, 21, 322],⟨areaIndex (0,3,7),false,(334103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[323, 6, 19, 22, 323],⟨areaIndex (0,7,9),false,(34351/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[14, 49, 20, 358, 359, 50, 6],⟨areaIndex (4,5,7),true,(163603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[273, 22, 23, 33, 356, 38, 341],⟨areaIndex (2,7,9),true,(3243/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[279, 305, 11, 348, 39, 317],⟨areaIndex (5,8,9),false,(123357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[50, 338, 32, 349, 13, 342, 2],⟨areaIndex (4,5,8),true,(16649/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[7, 3, 34, 348, 344, 335, 9],⟨areaIndex (7,8,9),true,(31773/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[320, 335, 12, 7, 21, 40, 33],⟨areaIndex (0,2,7),true,(196447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[321, 336, 13, 8, 283, 351],⟨areaIndex (2,3,7),false,(240843/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[322, 337, 14, 9, 355, 44],⟨areaIndex (2,5,7),true,(148721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[323, 13, 44, 311, 48, 12, 363],⟨areaIndex (1,2,8),true,(305379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[24, 4, 45, 344, 32, 369],⟨areaIndex (0,3,8),true,(91789/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(91789/500000)⟩, ⟨areaIndex (1,2,8),true,(305379/1000000)⟩, ⟨areaIndex (2,5,7),true,(148721/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(240843/500000)⟩, ⟨areaIndex (0,2,7),true,(196447/1000000)⟩, ⟨areaIndex (7,8,9),true,(31773/250000)⟩,
   ⟨areaIndex (4,5,8),true,(16649/100000)⟩, ⟨areaIndex (5,8,9),false,(123357/250000)⟩, ⟨areaIndex (2,7,9),true,(3243/31250)⟩,
   ⟨areaIndex (4,5,7),true,(163603/1000000)⟩, ⟨areaIndex (0,7,9),false,(34351/125000)⟩, ⟨areaIndex (0,3,7),false,(334103/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[7, 5, 340, 31, 349, 348, 18],⟨areaIndex (3,4,7),true,(17499/125000)⟩⟩, .regular ⟨.polynomial 0,[346, 32],⟨areaIndex (3,5,9),true,(361147/500000)⟩⟩,
   .regular ⟨.polynomial 66,[6, 35, 23],⟨areaIndex (0,2,3),true,(144433/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 365, 359],⟨areaIndex (1,2,3),true,(491379/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[349, 50, 9],⟨areaIndex (3,7,9),true,(63293/200000)⟩⟩, .regular ⟨.polynomial 40,[36, 345, 10],⟨areaIndex (5,8,9),true,(42817/125000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 361, 371, 364, 338],⟨areaIndex (2,5,9),true,(43589/250000)⟩⟩, .regular ⟨.polynomial 42,[363, 5, 362, 320, 294],⟨areaIndex (3,8,9),true,(48213/500000)⟩⟩,
   .regular ⟨.polynomial 43,[384, 366, 51, 22, 338],⟨areaIndex (0,2,5),true,(140511/1000000)⟩⟩, .regular ⟨.polynomial 11,[385, 7, 52, 50, 339],⟨areaIndex (0,5,9),true,(138557/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 359, 379, 368, 23],⟨areaIndex (0,3,5),true,(32613/250000)⟩⟩, .regular ⟨.polynomial 57,[25, 23, 375, 13, 298],⟨areaIndex (1,5,7),true,(274243/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(274243/1000000)⟩, ⟨areaIndex (0,3,5),true,(32613/250000)⟩, ⟨areaIndex (0,5,9),true,(138557/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(140511/1000000)⟩, ⟨areaIndex (3,8,9),true,(48213/500000)⟩, ⟨areaIndex (2,5,9),true,(43589/250000)⟩,
   ⟨areaIndex (5,8,9),true,(42817/125000)⟩, ⟨areaIndex (3,7,9),true,(63293/200000)⟩, ⟨areaIndex (1,2,3),true,(491379/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(144433/200000)⟩, ⟨areaIndex (3,5,9),true,(361147/500000)⟩, ⟨areaIndex (3,4,7),true,(17499/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[26, 10, 376, 5, 299],⟨areaIndex (1,5,9),true,(21779/40000)⟩⟩, .regular ⟨.polynomial 13,[371, 353, 6, 25, 338],⟨areaIndex (2,5,7),true,(149023/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 359, 382, 35, 25],⟨areaIndex (2,7,8),true,(73233/500000)⟩⟩, .regular ⟨.polynomial 47,[42, 370, 385, 380, 344],⟨areaIndex (0,2,9),true,(123631/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[381, 357, 39, 366, 297],⟨areaIndex (2,4,9),true,(113489/1000000)⟩⟩, .regular ⟨.polynomial 18,[358, 375, 367, 366, 0, 330, 342],⟨areaIndex (2,4,8),true,(133931/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 372, 11, 17, 373, 27, 305],⟨areaIndex (4,7,9),true,(117747/1000000)⟩⟩, .regular ⟨.polynomial 20,[51, 9, 387, 6, 47, 359, 26],⟨areaIndex (0,1,7),true,(105723/500000)⟩⟩,
   .regular ⟨.polynomial 22,[365, 10, 388, 18, 20, 360, 27],⟨areaIndex (0,3,7),true,(196851/1000000)⟩⟩, .regular ⟨.polynomial 50,[384, 15, 366, 8, 383, 361, 346],⟨areaIndex (1,7,8),true,(27973/250000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 27, 20, 390, 12, 367, 356],⟨areaIndex (5,7,8),true,(30693/250000)⟩⟩, .regular ⟨.polynomial 52,[20, 363, 12, 31, 14, 18, 310],⟨areaIndex (0,7,9),true,(137999/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(137999/1000000)⟩, ⟨areaIndex (5,7,8),true,(30693/250000)⟩, ⟨areaIndex (1,7,8),true,(27973/250000)⟩,
   ⟨areaIndex (0,3,7),true,(196851/1000000)⟩, ⟨areaIndex (0,1,7),true,(105723/500000)⟩, ⟨areaIndex (4,7,9),true,(117747/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(133931/1000000)⟩, ⟨areaIndex (2,4,9),true,(113489/1000000)⟩, ⟨areaIndex (0,2,9),true,(123631/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(73233/500000)⟩, ⟨areaIndex (2,5,7),true,(149023/1000000)⟩, ⟨areaIndex (1,5,9),true,(21779/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 62,[20, 364, 388, 32, 38, 19, 311],⟨areaIndex (1,7,9),true,(313511/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 35, 0],⟨areaIndex (0,1,9),true,(250149/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[30, 5, 47],⟨areaIndex (0,2,3),true,(723031/1000000)⟩⟩, .regular ⟨.polynomial 68,[6, 361, 3],⟨areaIndex (3,7,9),false,(452287/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 362, 20],⟨areaIndex (0,8,9),false,(507133/1000000)⟩⟩, .regular ⟨.polynomial 65,[390, 4, 10],⟨areaIndex (1,4,9),true,(262129/500000)⟩⟩,
   .regular ⟨.polynomial 28,[386, 12, 378],⟨areaIndex (2,3,4),true,(319931/1000000)⟩⟩, .regular ⟨.polynomial 60,[387, 16, 376],⟨areaIndex (2,3,7),true,(166233/500000)⟩⟩,
   .regular ⟨.polynomial 61,[386, 18, 41],⟨areaIndex (2,4,5),true,(202813/500000)⟩⟩, .regular ⟨.polynomial 29,[19, 18, 10],⟨areaIndex (2,5,8),true,(418261/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[382, 26, 375],⟨areaIndex (3,4,9),true,(141213/500000)⟩⟩, .regular ⟨.polynomial 55,[380, 27, 40],⟨areaIndex (3,7,9),true,(158259/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(158259/500000)⟩, ⟨areaIndex (3,4,9),true,(141213/500000)⟩, ⟨areaIndex (2,5,8),true,(418261/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(202813/500000)⟩, ⟨areaIndex (2,3,7),true,(166233/500000)⟩, ⟨areaIndex (2,3,4),true,(319931/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(262129/500000)⟩, ⟨areaIndex (0,8,9),false,(507133/1000000)⟩, ⟨areaIndex (3,7,9),false,(452287/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(723031/1000000)⟩, ⟨areaIndex (0,1,9),true,(250149/1000000)⟩, ⟨areaIndex (1,7,9),true,(313511/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[45, 17, 376],⟨areaIndex (4,5,9),true,(7487/20000)⟩⟩, .regular ⟨.polynomial 31,[14, 377, 42],⟨areaIndex (5,8,9),true,(21429/62500)⟩⟩,
   .regular ⟨.polynomial 33,[34],⟨areaIndex (1,2,5),true,(491379/1000000)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (2,4,5),false,(680069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[374, 4, 16, 19, 374],⟨areaIndex (0,3,7),false,(16631/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[12, 46, 17, 409, 30, 354, 39],⟨areaIndex (3,5,7),true,(262843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[13, 47, 18, 410, 411, 48, 5],⟨areaIndex (4,5,7),true,(10287/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[325, 20, 21, 31, 408, 36, 393],⟨areaIndex (2,7,9),true,(103983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[331, 357, 10, 400, 37, 369],⟨areaIndex (5,8,9),false,(246601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[48, 390, 30, 401, 12, 394, 2],⟨areaIndex (4,5,8),true,(167181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 3, 32, 400, 396, 387, 8],⟨areaIndex (7,8,9),true,(127169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[372, 387, 11, 5, 20, 38, 31],⟨areaIndex (0,2,7),true,(99313/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(99313/500000)⟩, ⟨areaIndex (7,8,9),true,(127169/1000000)⟩, ⟨areaIndex (4,5,8),true,(167181/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(246601/500000)⟩, ⟨areaIndex (2,7,9),true,(103983/1000000)⟩, ⟨areaIndex (4,5,7),true,(10287/62500)⟩,
   ⟨areaIndex (3,5,7),true,(262843/1000000)⟩, ⟨areaIndex (0,3,7),false,(16631/50000)⟩, ⟨areaIndex (2,4,5),false,(680069/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(491379/1000000)⟩, ⟨areaIndex (5,8,9),true,(21429/62500)⟩, ⟨areaIndex (4,5,9),true,(7487/20000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[373, 388, 12, 6, 406, 41],⟨areaIndex (2,5,7),true,(29837/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[374, 11, 41, 362, 45, 10, 414],⟨areaIndex (1,2,8),true,(307849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[22, 3, 42, 395, 29, 420],⟨areaIndex (0,3,8),true,(184669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[6, 4, 391, 28, 400, 399, 16],⟨areaIndex (3,4,7),true,(140153/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[397, 29],⟨areaIndex (3,5,9),true,(361311/500000)⟩⟩, .regular ⟨.polynomial 66,[5, 32, 21],⟨areaIndex (0,2,3),true,(727943/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 416, 410],⟨areaIndex (1,2,3),true,(493849/1000000)⟩⟩, .regular ⟨.polynomial 39,[400, 47, 8],⟨areaIndex (3,7,9),true,(63319/200000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 396, 9],⟨areaIndex (5,8,9),true,(342941/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 412, 422, 415, 389],⟨areaIndex (2,5,9),true,(174909/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[414, 5, 413, 371, 345],⟨areaIndex (3,8,9),true,(4823/50000)⟩⟩, .regular ⟨.polynomial 43,[435, 417, 48, 20, 389],⟨areaIndex (0,2,5),true,(70589/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(70589/500000)⟩, ⟨areaIndex (3,8,9),true,(4823/50000)⟩, ⟨areaIndex (2,5,9),true,(174909/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(342941/1000000)⟩, ⟨areaIndex (3,7,9),true,(63319/200000)⟩, ⟨areaIndex (1,2,3),true,(493849/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(727943/1000000)⟩, ⟨areaIndex (3,5,9),true,(361311/500000)⟩, ⟨areaIndex (3,4,7),true,(140153/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(184669/1000000)⟩, ⟨areaIndex (1,2,8),true,(307849/1000000)⟩, ⟨areaIndex (2,5,7),true,(29837/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 11,[436, 7, 49, 47, 390],⟨areaIndex (0,5,9),true,(139603/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 410, 430, 419, 21],⟨areaIndex (0,3,5),true,(65301/500000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 20, 426, 13, 349],⟨areaIndex (1,5,7),true,(34533/125000)⟩⟩, .regular ⟨.polynomial 46,[24, 10, 427, 5, 350],⟨areaIndex (1,5,9),true,(548437/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[422, 404, 6, 22, 389],⟨areaIndex (2,5,7),true,(149363/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 410, 433, 33, 24],⟨areaIndex (2,7,8),true,(37123/250000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 421, 436, 431, 395],⟨areaIndex (0,2,9),true,(62367/500000)⟩⟩, .regular ⟨.polynomial 67,[432, 408, 37, 417, 348],⟨areaIndex (2,4,9),true,(114167/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[409, 426, 418, 417, 0, 381, 393],⟨areaIndex (2,4,8),true,(134113/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 423, 11, 17, 424, 26, 356],⟨areaIndex (4,7,9),true,(58999/500000)⟩⟩,
   .regular ⟨.polynomial 22,[415, 9, 438, 17, 19, 410, 25],⟨areaIndex (0,3,7),true,(98703/500000)⟩⟩, .regular ⟨.polynomial 50,[434, 14, 416, 7, 433, 411, 396],⟨areaIndex (1,7,8),true,(112391/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(112391/1000000)⟩, ⟨areaIndex (0,3,7),true,(98703/500000)⟩, ⟨areaIndex (4,7,9),true,(58999/500000)⟩,
   ⟨areaIndex (2,4,8),true,(134113/1000000)⟩, ⟨areaIndex (2,4,9),true,(114167/1000000)⟩, ⟨areaIndex (0,2,9),true,(62367/500000)⟩,
   ⟨areaIndex (2,7,8),true,(37123/250000)⟩, ⟨areaIndex (2,5,7),true,(149363/1000000)⟩, ⟨areaIndex (1,5,9),true,(548437/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(34533/125000)⟩, ⟨areaIndex (0,3,5),true,(65301/500000)⟩, ⟨areaIndex (0,5,9),true,(139603/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 51,[10, 25, 19, 440, 11, 417, 406],⟨areaIndex (5,7,8),true,(122971/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 413, 11, 29, 13, 17, 360],⟨areaIndex (0,7,9),true,(34723/250000)⟩⟩,
   .regular ⟨.polynomial 64,[26, 3, 42],⟨areaIndex (0,2,3),true,(364249/500000)⟩⟩, .regular ⟨.polynomial 68,[4, 409, 1],⟨areaIndex (3,7,9),false,(450839/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 410, 17],⟨areaIndex (0,8,9),false,(63251/125000)⟩⟩, .regular ⟨.polynomial 26,[445, 3, 30],⟨areaIndex (0,8,9),true,(359061/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[434, 9, 426],⟨areaIndex (2,3,4),true,(320113/1000000)⟩⟩, .regular ⟨.polynomial 60,[435, 13, 424],⟨areaIndex (2,3,7),true,(83623/250000)⟩⟩,
   .regular ⟨.polynomial 55,[425, 21, 33],⟨areaIndex (3,7,9),true,(316629/1000000)⟩⟩, .regular ⟨.polynomial 30,[38, 11, 421],⟨areaIndex (4,5,9),true,(37559/100000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 422, 35],⟨areaIndex (5,8,9),true,(17157/50000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (1,2,5),true,(493849/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(493849/1000000)⟩, ⟨areaIndex (5,8,9),true,(17157/50000)⟩, ⟨areaIndex (4,5,9),true,(37559/100000)⟩,
   ⟨areaIndex (3,7,9),true,(316629/1000000)⟩, ⟨areaIndex (2,3,7),true,(83623/250000)⟩, ⟨areaIndex (2,3,4),true,(320113/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(359061/1000000)⟩, ⟨areaIndex (0,8,9),false,(63251/125000)⟩, ⟨areaIndex (3,7,9),false,(450839/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(364249/500000)⟩, ⟨areaIndex (0,7,9),true,(34723/250000)⟩, ⟨areaIndex (5,7,8),true,(122971/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(679887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[419, 26, 7, 34, 419],⟨areaIndex (0,3,8),false,(10363/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[9, 39, 12, 454, 24, 399, 33],⟨areaIndex (3,5,7),true,(263433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[10, 40, 13, 455, 456, 41, 5],⟨areaIndex (4,5,7),true,(165299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[370, 15, 16, 25, 453, 30, 438],⟨areaIndex (2,7,9),true,(104107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[4, 1, 24, 443, 439, 430, 6],⟨areaIndex (7,8,9),true,(7951/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[415, 430, 9, 3, 15, 30, 23],⟨areaIndex (0,2,7),true,(10003/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 1, 32, 436, 20, 461],⟨areaIndex (0,3,8),true,(46349/250000)⟩⟩,
   .regular ⟨.polynomial 0,[437, 19],⟨areaIndex (3,5,9),true,(722821/1000000)⟩⟩, .regular ⟨.polynomial 66,[2, 22, 13],⟨areaIndex (0,2,3),true,(365979/500000)⟩⟩,
   .regular ⟨.polynomial 69,[462, 20, 4],⟨areaIndex (0,8,9),true,(89777/250000)⟩⟩, .regular ⟨.polynomial 39,[440, 36, 5],⟨areaIndex (3,7,9),true,(79169/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(79169/250000)⟩, ⟨areaIndex (0,8,9),true,(89777/250000)⟩, ⟨areaIndex (0,2,3),true,(365979/500000)⟩,
   ⟨areaIndex (3,5,9),true,(722821/1000000)⟩, ⟨areaIndex (0,3,8),true,(46349/250000)⟩, ⟨areaIndex (0,2,7),true,(10003/50000)⟩,
   ⟨areaIndex (7,8,9),true,(7951/62500)⟩, ⟨areaIndex (2,7,9),true,(104107/1000000)⟩, ⟨areaIndex (4,5,7),true,(165299/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(263433/1000000)⟩, ⟨areaIndex (0,3,8),false,(10363/31250)⟩, ⟨areaIndex (2,4,5),false,(679887/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 42,[452, 3, 451, 409, 383],⟨areaIndex (3,8,9),true,(603/6250)⟩⟩, .regular ⟨.polynomial 43,[473, 455, 35, 13, 427],⟨areaIndex (0,2,5),true,(70789/500000)⟩⟩,
   .regular ⟨.polynomial 11,[474, 5, 36, 34, 428],⟨areaIndex (0,5,9),true,(140227/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 448, 468, 457, 14],⟨areaIndex (0,3,5),true,(32673/250000)⟩⟩,
   .regular ⟨.polynomial 70,[468, 3, 5, 445, 14],⟨areaIndex (7,8,9),true,(127767/1000000)⟩⟩, .regular ⟨.polynomial 51,[1, 0, 8, 469, 2, 446, 435],⟨areaIndex (5,7,8),true,(61591/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 442, 2, 13, 4, 6, 389],⟨areaIndex (0,7,9),true,(34871/250000)⟩⟩, .regular ⟨.polynomial 26,[471, 0, 2],⟨areaIndex (0,8,9),true,(360251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[438, 7, 0, 12, 438],⟨areaIndex (0,3,8),false,(165203/500000)⟩⟩, .regular ⟨.polynomial 0,[450, 3],⟨areaIndex (3,5,9),true,(90379/125000)⟩⟩,
   .regular ⟨.polynomial 42,[462, 0, 461, 419, 393],⟨areaIndex (3,8,9),true,(48251/500000)⟩⟩, .regular ⟨.polynomial 70,[475, 0, 3, 452, 2],⟨areaIndex (7,8,9),true,(128563/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(128563/1000000)⟩, ⟨areaIndex (3,8,9),true,(48251/500000)⟩, ⟨areaIndex (3,5,9),true,(90379/125000)⟩,
   ⟨areaIndex (0,3,8),false,(165203/500000)⟩, ⟨areaIndex (0,8,9),true,(360251/1000000)⟩, ⟨areaIndex (0,7,9),true,(34871/250000)⟩,
   ⟨areaIndex (5,7,8),true,(61591/500000)⟩, ⟨areaIndex (7,8,9),true,(127767/1000000)⟩, ⟨areaIndex (0,3,5),true,(32673/250000)⟩,
   ⟨areaIndex (0,5,9),true,(140227/1000000)⟩, ⟨areaIndex (0,2,5),true,(70789/500000)⟩, ⟨areaIndex (3,8,9),true,(603/6250)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(128563/1000000)⟩]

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
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmmmStage0
