module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(684173/1000000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((327059/1000000),(378263/500000)), ((24103/200000),(556079/1000000)), ((9/40),(94299/125000)), ((186657/500000),(35443/40000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(880612158179/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(146049382763/200000000000)⟩, ⟨areaIndex (0,1,3),false,(386921743497/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (880612158179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (146049382763/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (386921743497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 1 2 4 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 1 3 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 8 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 1 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 2 4 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,2,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 7 0 1 2 4

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 35, 21],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 14],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 38, 47, 44, 12],⟨areaIndex (0,2,5),true,(100227/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 31, 48, 36, 14],⟨areaIndex (1,2,5),true,(53183/500000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 22, 45, 25, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 31, 40, 37, 15],⟨areaIndex (2,4,8),true,(24783/200000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 20, 34, 25, 7],⟨areaIndex (1,5,8),true,(2363/12500)⟩⟩, .regular ⟨.polynomial 7,[29, 21, 26, 24, 8],⟨areaIndex (4,5,8),true,(95573/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 55, 27, 54, 2, 53, 8],⟨areaIndex (0,1,8),true,(111451/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 49, 25, 56, 35, 52, 17],⟨areaIndex (1,3,8),true,(51689/500000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 0, 28, 38, 29, 37, 15],⟨areaIndex (5,7,8),true,(16557/125000)⟩⟩, .regular ⟨.polynomial 11,[36, 55, 50, 42, 53, 38, 20],⟨areaIndex (1,4,7),true,(115263/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(115263/1000000)⟩, ⟨areaIndex (5,7,8),true,(16557/125000)⟩, ⟨areaIndex (1,3,8),true,(51689/500000)⟩,
   ⟨areaIndex (0,1,8),true,(111451/1000000)⟩, ⟨areaIndex (4,5,8),true,(95573/1000000)⟩, ⟨areaIndex (1,5,8),true,(2363/12500)⟩,
   ⟨areaIndex (2,4,8),true,(24783/200000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(53183/500000)⟩,
   ⟨areaIndex (0,2,5),true,(100227/1000000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 38, 37, 3, 51, 42, 20],⟨areaIndex (1,3,8),true,(29051/200000)⟩⟩, .regular ⟨.polynomial 13,[41, 31, 27, 44, 0, 33, 11],⟨areaIndex (2,3,7),true,(56443/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 3, 31, 32, 38, 26, 14],⟨areaIndex (3,7,8),true,(20163/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 50, 41],⟨areaIndex (0,1,4),true,(297451/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 43, 2],⟨areaIndex (1,2,3),true,(149443/500000)⟩⟩, .regular ⟨.polynomial 17,[48, 5, 12],⟨areaIndex (1,2,4),true,(156743/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 36, 7],⟨areaIndex (2,5,8),true,(39807/125000)⟩⟩, .regular ⟨.polynomial 19,[33, 4, 8],⟨areaIndex (3,5,7),true,(326271/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 32, 9],⟨areaIndex (4,5,7),true,(321029/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(149443/500000)⟩⟩,
   .regular ⟨.polynomial 22,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[33, 49, 58, 14, 70, 31],⟨areaIndex (0,2,8),false,(645189/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(645189/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(149443/500000)⟩,
   ⟨areaIndex (4,5,7),true,(321029/1000000)⟩, ⟨areaIndex (3,5,7),true,(326271/1000000)⟩, ⟨areaIndex (2,5,8),true,(39807/125000)⟩,
   ⟨areaIndex (1,2,4),true,(156743/500000)⟩, ⟨areaIndex (1,2,3),true,(149443/500000)⟩, ⟨areaIndex (0,1,4),true,(297451/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20163/200000)⟩, ⟨areaIndex (2,3,7),true,(56443/500000)⟩, ⟨areaIndex (1,3,8),true,(29051/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[34, 50, 59, 15, 66, 6],⟨areaIndex (2,4,8),true,(128307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[35, 51, 60, 16, 22, 3, 25],⟨areaIndex (2,5,8),false,(151551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[2, 44, 60, 67, 68, 1],⟨areaIndex (2,4,7),true,(11853/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 45, 61, 68, 66, 52, 43],⟨areaIndex (3,4,7),true,(4939/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[35, 44, 63, 65, 72, 55, 16],⟨areaIndex (1,7,8),true,(96439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[34, 15, 56, 60, 20, 69, 66],⟨areaIndex (0,7,8),true,(60463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[35, 16, 57, 61, 56, 5, 46],⟨areaIndex (4,7,8),true,(97731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[33, 23, 24, 57, 14, 56, 55],⟨areaIndex (2,3,8),true,(99353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[34, 24, 25, 58, 59, 4, 12],⟨areaIndex (3,7,8),true,(124143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 47, 14, 1, 30, 71],⟨areaIndex (0,5,8),true,(27059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[11, 48, 15, 2, 12, 62],⟨areaIndex (1,5,8),true,(3043/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[12, 49, 16, 3, 57, 52],⟨areaIndex (4,5,8),true,(103813/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(103813/1000000)⟩, ⟨areaIndex (1,5,8),true,(3043/12500)⟩, ⟨areaIndex (0,5,8),true,(27059/250000)⟩,
   ⟨areaIndex (3,7,8),true,(124143/1000000)⟩, ⟨areaIndex (2,3,8),true,(99353/500000)⟩, ⟨areaIndex (4,7,8),true,(97731/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(60463/500000)⟩, ⟨areaIndex (1,7,8),true,(96439/1000000)⟩, ⟨areaIndex (3,4,7),true,(4939/40000)⟩,
   ⟨areaIndex (2,4,7),true,(11853/100000)⟩, ⟨areaIndex (2,5,8),false,(151551/250000)⟩, ⟨areaIndex (2,4,8),true,(128307/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[36, 15, 56, 9, 83, 20, 81],⟨areaIndex (0,1,7),true,(14321/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[37, 16, 57, 10, 37],⟨areaIndex (4,5,7),false,(670047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[38, 2, 19, 13, 85, 22, 83],⟨areaIndex (0,1,8),true,(83427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 28, 57, 59, 63, 7],⟨areaIndex (2,3,7),true,(136953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 29, 9, 4, 65, 64, 0],⟨areaIndex (2,3,8),true,(41049/200000)⟩⟩, .regular ⟨.polynomial 23,[59, 8],⟨areaIndex (2,3,5),true,(723993/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[60, 11],⟨areaIndex (2,4,5),true,(697581/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 78, 69],⟨areaIndex (0,1,4),true,(176427/500000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 14, 62],⟨areaIndex (0,2,8),true,(153463/500000)⟩⟩, .regular ⟨.polynomial 27,[82, 11, 59],⟨areaIndex (0,3,5),true,(73559/250000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 17, 64],⟨areaIndex (1,2,8),true,(282439/1000000)⟩⟩, .regular ⟨.polynomial 29,[24, 7, 67],⟨areaIndex (3,5,7),false,(677047/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(677047/1000000)⟩, ⟨areaIndex (1,2,8),true,(282439/1000000)⟩, ⟨areaIndex (0,3,5),true,(73559/250000)⟩,
   ⟨areaIndex (0,2,8),true,(153463/500000)⟩, ⟨areaIndex (0,1,4),true,(176427/500000)⟩, ⟨areaIndex (2,4,5),true,(697581/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723993/1000000)⟩, ⟨areaIndex (2,3,8),true,(41049/200000)⟩, ⟨areaIndex (2,3,7),true,(136953/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(83427/500000)⟩, ⟨areaIndex (4,5,7),false,(670047/1000000)⟩, ⟨areaIndex (0,1,7),true,(14321/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[62, 15, 37],⟨areaIndex (3,5,7),true,(349599/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 67, 8, 69, 23],⟨areaIndex (2,3,7),true,(142557/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 68, 25, 70, 24],⟨areaIndex (2,4,7),true,(63351/500000)⟩⟩, .regular ⟨.polynomial 33,[96, 9, 5, 29, 54],⟨areaIndex (0,2,5),true,(31363/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 66, 6, 33, 29],⟨areaIndex (0,5,8),true,(29847/250000)⟩⟩, .regular ⟨.polynomial 35,[31, 4, 81, 73, 30],⟨areaIndex (1,5,7),true,(177347/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 68, 35, 71, 31],⟨areaIndex (4,5,8),true,(5209/50000)⟩⟩, .regular ⟨.polynomial 10,[75, 42, 73, 83, 36, 82, 60],⟨areaIndex (5,7,8),true,(28671/200000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 37, 82, 4, 91, 34, 56],⟨areaIndex (0,1,8),true,(10971/62500)⟩⟩, .regular ⟨.polynomial 37,[86, 77, 29, 35, 84, 14, 34],⟨areaIndex (1,4,7),true,(128927/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[87, 39, 74, 36, 84, 16, 58],⟨areaIndex (1,3,8),true,(166781/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 73, 28, 17, 77, 76, 11],⟨areaIndex (2,4,8),true,(67343/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(67343/500000)⟩, ⟨areaIndex (1,3,8),true,(166781/1000000)⟩, ⟨areaIndex (1,4,7),true,(128927/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(10971/62500)⟩, ⟨areaIndex (5,7,8),true,(28671/200000)⟩, ⟨areaIndex (4,5,8),true,(5209/50000)⟩,
   ⟨areaIndex (1,5,7),true,(177347/1000000)⟩, ⟨areaIndex (0,5,8),true,(29847/250000)⟩, ⟨areaIndex (0,2,5),true,(31363/200000)⟩,
   ⟨areaIndex (2,4,7),true,(63351/500000)⟩, ⟨areaIndex (2,3,7),true,(142557/1000000)⟩, ⟨areaIndex (3,5,7),true,(349599/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[3, 95, 86],⟨areaIndex (0,1,4),true,(5649/15625)⟩⟩, .regular ⟨.polynomial 40,[98, 8, 75],⟨areaIndex (0,3,5),true,(76347/250000)⟩⟩,
   .regular ⟨.polynomial 16,[93, 89, 12],⟨areaIndex (1,2,3),true,(328557/1000000)⟩⟩, .regular ⟨.polynomial 41,[63, 12, 83],⟨areaIndex (4,5,7),false,(1059/1600)⟩⟩,
   .regular ⟨.polynomial 18,[84, 82, 8],⟨areaIndex (2,5,8),true,(65871/200000)⟩⟩, .regular ⟨.polynomial 19,[79, 32, 9],⟨areaIndex (3,5,7),true,(180249/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 35, 10],⟨areaIndex (4,5,7),true,(172633/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(328557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[78, 94, 103, 11, 16, 0, 68],⟨areaIndex (2,5,8),false,(297609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[45, 87, 39, 110, 108, 94, 85],⟨areaIndex (3,4,7),true,(4983/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[76, 84, 17, 107, 33, 97, 16],⟨areaIndex (1,7,8),true,(104191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[76, 21, 98, 102, 14, 26, 108],⟨areaIndex (0,7,8),true,(138621/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(138621/1000000)⟩, ⟨areaIndex (1,7,8),true,(104191/1000000)⟩, ⟨areaIndex (3,4,7),true,(4983/40000)⟩,
   ⟨areaIndex (2,5,8),false,(297609/500000)⟩, ⟨areaIndex (1,2,5),true,(328557/1000000)⟩, ⟨areaIndex (4,5,7),true,(172633/500000)⟩,
   ⟨areaIndex (3,5,7),true,(180249/500000)⟩, ⟨areaIndex (2,5,8),true,(65871/200000)⟩, ⟨areaIndex (4,5,7),false,(1059/1600)⟩,
   ⟨areaIndex (1,2,3),true,(328557/1000000)⟩, ⟨areaIndex (0,3,5),true,(76347/250000)⟩, ⟨areaIndex (0,1,4),true,(5649/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[77, 22, 99, 103, 98, 12, 88],⟨areaIndex (4,7,8),true,(49293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[75, 18, 38, 99, 10, 98, 31],⟨areaIndex (2,3,8),true,(103569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[76, 19, 39, 100, 101, 4, 8],⟨areaIndex (3,7,8),true,(64969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[52, 89, 10, 1, 23, 13],⟨areaIndex (0,5,8),true,(126973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[53, 90, 11, 2, 8, 104],⟨areaIndex (1,5,8),true,(50753/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[54, 91, 12, 3, 34, 94],⟨areaIndex (4,5,8),true,(105297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[78, 11, 98, 27, 125, 17, 123],⟨areaIndex (0,1,7),true,(7583/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[79, 1, 14, 19, 126, 18, 124],⟨areaIndex (0,1,8),true,(48331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 24, 98, 100, 12, 33],⟨areaIndex (1,2,7),true,(19093/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 25, 99, 101, 39, 7],⟨areaIndex (2,3,7),true,(36371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[13, 26, 100, 102, 39, 22],⟨areaIndex (2,4,7),true,(130037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[19, 27, 10, 5, 108, 41, 1],⟨areaIndex (2,3,8),true,(212927/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(212927/1000000)⟩, ⟨areaIndex (2,4,7),true,(130037/1000000)⟩, ⟨areaIndex (2,3,7),true,(36371/250000)⟩,
   ⟨areaIndex (1,2,7),true,(19093/200000)⟩, ⟨areaIndex (0,1,8),true,(48331/250000)⟩, ⟨areaIndex (0,1,7),true,(7583/62500)⟩,
   ⟨areaIndex (4,5,8),true,(105297/1000000)⟩, ⟨areaIndex (1,5,8),true,(50753/200000)⟩, ⟨areaIndex (0,5,8),true,(126973/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(64969/500000)⟩, ⟨areaIndex (2,3,8),true,(103569/500000)⟩, ⟨areaIndex (4,7,8),true,(49293/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 42,[102, 11],⟨areaIndex (0,2,4),true,(174609/250000)⟩⟩, .regular ⟨.polynomial 23,[103, 10],⟨areaIndex (2,3,5),true,(182447/250000)⟩⟩,
   .regular ⟨.polynomial 24,[104, 13],⟨areaIndex (2,4,5),true,(174609/250000)⟩⟩, .regular ⟨.polynomial 25,[7, 122, 113],⟨areaIndex (0,1,4),true,(94831/250000)⟩⟩,
   .regular ⟨.polynomial 27,[125, 12, 102],⟨areaIndex (0,3,5),true,(312973/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 31, 6],⟨areaIndex (1,2,4),true,(354429/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 19, 108],⟨areaIndex (1,2,8),true,(18291/62500)⟩⟩, .regular ⟨.polynomial 29,[68, 9, 111],⟨areaIndex (3,5,7),false,(167129/250000)⟩⟩,
   .regular ⟨.polynomial 30,[106, 17, 36],⟨areaIndex (3,5,7),true,(366293/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 113, 41, 10, 93],⟨areaIndex (0,2,7),true,(9681/100000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 112, 3, 114, 25],⟨areaIndex (1,2,7),true,(97061/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 113, 11, 115, 26],⟨areaIndex (2,3,7),true,(73647/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(73647/500000)⟩, ⟨areaIndex (1,2,7),true,(97061/1000000)⟩, ⟨areaIndex (0,2,7),true,(9681/100000)⟩,
   ⟨areaIndex (3,5,7),true,(366293/1000000)⟩, ⟨areaIndex (3,5,7),false,(167129/250000)⟩, ⟨areaIndex (1,2,8),true,(18291/62500)⟩,
   ⟨areaIndex (1,2,4),true,(354429/1000000)⟩, ⟨areaIndex (0,3,5),true,(312973/1000000)⟩, ⟨areaIndex (0,1,4),true,(94831/250000)⟩,
   ⟨areaIndex (2,4,5),true,(174609/250000)⟩, ⟨areaIndex (2,3,5),true,(182447/250000)⟩, ⟨areaIndex (0,2,4),true,(174609/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[9, 114, 36, 116, 27],⟨areaIndex (2,4,7),true,(130171/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 122, 136, 7, 105],⟨areaIndex (1,3,4),true,(40781/250000)⟩⟩,
   .regular ⟨.polynomial 33,[143, 12, 9, 30, 101],⟨areaIndex (0,2,5),true,(86197/500000)⟩⟩, .regular ⟨.polynomial 34,[0, 113, 10, 34, 76],⟨areaIndex (0,5,8),true,(5253/40000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 7, 128, 120, 77],⟨areaIndex (1,5,7),true,(194831/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 115, 36, 118, 78],⟨areaIndex (4,5,8),true,(21077/200000)⟩⟩,
   .regular ⟨.polynomial 10,[122, 43, 120, 130, 37, 129, 107],⟨areaIndex (5,7,8),true,(1477/10000)⟩⟩, .regular ⟨.polynomial 36,[15, 38, 129, 4, 138, 35, 103],⟨areaIndex (0,1,8),true,(194561/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 124, 34, 36, 131, 17, 81],⟨areaIndex (1,4,7),true,(133467/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 40, 121, 37, 131, 19, 105],⟨areaIndex (1,3,8),true,(17259/100000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 120, 33, 20, 124, 123, 14],⟨areaIndex (2,4,8),true,(34667/250000)⟩⟩, .regular ⟨.polynomial 15,[3, 142, 133],⟨areaIndex (0,1,4),true,(380561/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(380561/1000000)⟩, ⟨areaIndex (2,4,8),true,(34667/250000)⟩, ⟨areaIndex (1,3,8),true,(17259/100000)⟩,
   ⟨areaIndex (1,4,7),true,(133467/1000000)⟩, ⟨areaIndex (0,1,8),true,(194561/1000000)⟩, ⟨areaIndex (5,7,8),true,(1477/10000)⟩,
   ⟨areaIndex (4,5,8),true,(21077/200000)⟩, ⟨areaIndex (1,5,7),true,(194831/1000000)⟩, ⟨areaIndex (0,5,8),true,(5253/40000)⟩,
   ⟨areaIndex (0,2,5),true,(86197/500000)⟩, ⟨areaIndex (1,3,4),true,(40781/250000)⟩, ⟨areaIndex (2,4,7),true,(130171/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 47,[14, 36, 126],⟨areaIndex (0,2,8),true,(328431/1000000)⟩⟩, .regular ⟨.polynomial 40,[146, 9, 123],⟨areaIndex (0,3,5),true,(12693/40000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 137, 14],⟨areaIndex (1,2,3),true,(67471/200000)⟩⟩, .regular ⟨.polynomial 48,[16, 40, 129],⟨areaIndex (1,2,8),true,(73563/250000)⟩⟩,
   .regular ⟨.polynomial 41,[112, 15, 132],⟨areaIndex (4,5,7),false,(329203/500000)⟩⟩, .regular ⟨.polynomial 18,[133, 131, 10],⟨areaIndex (2,5,8),true,(3337/10000)⟩⟩,
   .regular ⟨.polynomial 19,[128, 39, 11],⟨areaIndex (3,5,7),true,(185319/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 42, 12],⟨areaIndex (4,5,7),true,(351671/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(67471/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[127, 143, 152, 13, 18, 0, 117],⟨areaIndex (2,5,8),false,(296057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[94, 136, 46, 24, 157, 143, 134],⟨areaIndex (3,4,7),true,(15659/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[125, 133, 19, 156, 40, 146, 18],⟨areaIndex (1,7,8),true,(106753/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106753/1000000)⟩, ⟨areaIndex (3,4,7),true,(15659/125000)⟩, ⟨areaIndex (2,5,8),false,(296057/500000)⟩,
   ⟨areaIndex (1,2,5),true,(67471/200000)⟩, ⟨areaIndex (4,5,7),true,(351671/1000000)⟩, ⟨areaIndex (3,5,7),true,(185319/500000)⟩,
   ⟨areaIndex (2,5,8),true,(3337/10000)⟩, ⟨areaIndex (4,5,7),false,(329203/500000)⟩, ⟨areaIndex (1,2,8),true,(73563/250000)⟩,
   ⟨areaIndex (1,2,3),true,(67471/200000)⟩, ⟨areaIndex (0,3,5),true,(12693/40000)⟩, ⟨areaIndex (0,2,8),true,(328431/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[125, 24, 147, 25, 16, 11, 157],⟨areaIndex (0,7,8),true,(18263/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[126, 25, 148, 26, 147, 14, 137],⟨areaIndex (4,7,8),true,(99119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[124, 20, 45, 148, 149, 3, 7],⟨areaIndex (3,7,8),true,(65789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[100, 137, 9, 39, 24, 13],⟨areaIndex (0,5,8),true,(5377/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[101, 138, 10, 40, 7, 152],⟨areaIndex (1,5,8),true,(25757/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[102, 139, 11, 41, 38, 142],⟨areaIndex (4,5,8),true,(10583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[126, 10, 146, 29, 173, 18, 171],⟨areaIndex (0,1,7),true,(24667/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[127, 1, 13, 20, 174, 19, 172],⟨areaIndex (0,1,8),true,(201849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 25, 146, 148, 11, 16],⟨areaIndex (1,2,7),true,(49601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 26, 147, 149, 43, 45],⟨areaIndex (2,3,7),true,(74033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 27, 148, 150, 43, 23],⟨areaIndex (2,4,7),true,(131479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[18, 28, 9, 5, 156, 45, 1],⟨areaIndex (2,3,8),true,(26903/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(26903/125000)⟩, ⟨areaIndex (2,4,7),true,(131479/1000000)⟩, ⟨areaIndex (2,3,7),true,(74033/500000)⟩,
   ⟨areaIndex (1,2,7),true,(49601/500000)⟩, ⟨areaIndex (0,1,8),true,(201849/1000000)⟩, ⟨areaIndex (0,1,7),true,(24667/200000)⟩,
   ⟨areaIndex (4,5,8),true,(10583/100000)⟩, ⟨areaIndex (1,5,8),true,(25757/100000)⟩, ⟨areaIndex (0,5,8),true,(5377/40000)⟩,
   ⟨areaIndex (3,7,8),true,(65789/500000)⟩, ⟨areaIndex (4,7,8),true,(99119/1000000)⟩, ⟨areaIndex (0,7,8),true,(18263/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[150, 10],⟨areaIndex (0,2,4),true,(698969/1000000)⟩⟩, .regular ⟨.polynomial 23,[151, 10],⟨areaIndex (2,3,5),true,(182857/250000)⟩⟩,
   .regular ⟨.polynomial 24,[152, 12],⟨areaIndex (2,4,5),true,(698969/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 170, 161],⟨areaIndex (0,1,4),true,(387849/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[173, 12, 150],⟨areaIndex (0,3,5),true,(12817/40000)⟩⟩, .regular ⟨.polynomial 43,[8, 32, 6],⟨areaIndex (1,2,4),true,(91037/250000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 18, 156],⟨areaIndex (1,2,8),true,(59791/200000)⟩⟩, .regular ⟨.polynomial 29,[116, 9, 159],⟨areaIndex (3,5,7),false,(332967/500000)⟩⟩,
   .regular ⟨.polynomial 30,[154, 17, 37],⟨areaIndex (3,5,7),true,(186139/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 161, 42, 10, 141],⟨areaIndex (0,2,7),true,(99447/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 160, 3, 162, 24],⟨areaIndex (1,2,7),true,(99941/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 161, 11, 163, 25],⟨areaIndex (2,3,7),true,(29737/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29737/200000)⟩, ⟨areaIndex (1,2,7),true,(99941/1000000)⟩, ⟨areaIndex (0,2,7),true,(99447/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(186139/500000)⟩, ⟨areaIndex (3,5,7),false,(332967/500000)⟩, ⟨areaIndex (1,2,8),true,(59791/200000)⟩,
   ⟨areaIndex (1,2,4),true,(91037/250000)⟩, ⟨areaIndex (0,3,5),true,(12817/40000)⟩, ⟨areaIndex (0,1,4),true,(387849/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(698969/1000000)⟩, ⟨areaIndex (2,3,5),true,(182857/250000)⟩, ⟨areaIndex (0,2,4),true,(698969/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[9, 162, 37, 164, 26],⟨areaIndex (2,4,7),true,(65781/500000)⟩⟩, .regular ⟨.polynomial 46,[9, 170, 184, 7, 153],⟨areaIndex (1,3,4),true,(33469/200000)⟩⟩,
   .regular ⟨.polynomial 33,[191, 12, 9, 29, 149],⟨areaIndex (0,2,5),true,(44467/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 161, 10, 33, 124],⟨areaIndex (0,5,8),true,(136127/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 7, 176, 168, 125],⟨areaIndex (1,5,7),true,(20061/100000)⟩⟩, .regular ⟨.polynomial 7,[14, 163, 35, 166, 126],⟨areaIndex (4,5,8),true,(21177/200000)⟩⟩,
   .regular ⟨.polynomial 10,[170, 44, 168, 178, 36, 177, 155],⟨areaIndex (5,7,8),true,(149061/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 171, 32, 34, 178, 16, 128],⟨areaIndex (1,4,7),true,(67711/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 38, 168, 35, 178, 18, 152],⟨areaIndex (1,3,8),true,(176093/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 167, 31, 19, 171, 170, 13],⟨areaIndex (2,4,8),true,(35057/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 33, 172],⟨areaIndex (0,2,8),true,(338551/1000000)⟩⟩, .regular ⟨.polynomial 40,[192, 7, 169],⟨areaIndex (0,3,5),true,(322127/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(322127/1000000)⟩, ⟨areaIndex (0,2,8),true,(338551/1000000)⟩, ⟨areaIndex (2,4,8),true,(35057/250000)⟩,
   ⟨areaIndex (1,3,8),true,(176093/1000000)⟩, ⟨areaIndex (1,4,7),true,(67711/500000)⟩, ⟨areaIndex (5,7,8),true,(149061/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21177/200000)⟩, ⟨areaIndex (1,5,7),true,(20061/100000)⟩, ⟨areaIndex (0,5,8),true,(136127/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(44467/250000)⟩, ⟨areaIndex (1,3,4),true,(33469/200000)⟩, ⟨areaIndex (2,4,7),true,(65781/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[13, 183, 12],⟨areaIndex (1,2,3),true,(170813/500000)⟩⟩, .regular ⟨.polynomial 48,[14, 37, 175],⟨areaIndex (1,2,8),true,(149847/500000)⟩⟩,
   .regular ⟨.polynomial 41,[158, 13, 178],⟨areaIndex (4,5,7),false,(131403/200000)⟩⟩, .regular ⟨.polynomial 18,[179, 177, 8],⟨areaIndex (2,5,8),true,(335061/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[174, 37, 9],⟨areaIndex (3,5,7),true,(373639/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 39, 10],⟨areaIndex (4,5,7),true,(70813/200000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(170813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[173, 189, 198, 35, 16, 0, 163],⟨areaIndex (2,5,8),false,(590873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[140, 182, 43, 22, 203, 189, 180],⟨areaIndex (3,4,7),true,(125567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[171, 179, 17, 202, 38, 192, 16],⟨areaIndex (1,7,8),true,(13447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[171, 22, 193, 23, 38, 11, 203],⟨areaIndex (0,7,8),true,(5969/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[172, 23, 194, 24, 193, 13, 183],⟨areaIndex (4,7,8),true,(1552/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1552/15625)⟩, ⟨areaIndex (0,7,8),true,(5969/40000)⟩, ⟨areaIndex (1,7,8),true,(13447/125000)⟩,
   ⟨areaIndex (3,4,7),true,(125567/1000000)⟩, ⟨areaIndex (2,5,8),false,(590873/1000000)⟩, ⟨areaIndex (1,2,5),true,(170813/500000)⟩,
   ⟨areaIndex (4,5,7),true,(70813/200000)⟩, ⟨areaIndex (3,5,7),true,(373639/1000000)⟩, ⟨areaIndex (2,5,8),true,(335061/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(131403/200000)⟩, ⟨areaIndex (1,2,8),true,(149847/500000)⟩, ⟨areaIndex (1,2,3),true,(170813/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[170, 18, 43, 194, 195, 3, 7],⟨areaIndex (3,7,8),true,(3303/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[146, 183, 9, 37, 22, 13],⟨areaIndex (0,5,8),true,(34309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[147, 184, 10, 38, 7, 198],⟨areaIndex (1,5,8),true,(258917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[148, 185, 11, 39, 36, 188],⟨areaIndex (4,5,8),true,(4241/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[172, 10, 192, 27, 219, 36, 217],⟨areaIndex (0,1,7),true,(15513/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[173, 1, 13, 19, 220, 37, 218],⟨areaIndex (0,1,8),true,(205063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 23, 192, 194, 11, 16],⟨areaIndex (1,2,7),true,(5047/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 24, 193, 195, 41, 43],⟨areaIndex (2,3,7),true,(148997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 25, 194, 196, 41, 22],⟨areaIndex (2,4,7),true,(33021/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[18, 26, 9, 5, 202, 43, 1],⟨areaIndex (2,3,8),true,(216031/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[196, 10],⟨areaIndex (0,2,4),true,(349589/500000)⟩⟩, .regular ⟨.polynomial 23,[197, 10],⟨areaIndex (2,3,5),true,(73197/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(73197/100000)⟩, ⟨areaIndex (0,2,4),true,(349589/500000)⟩, ⟨areaIndex (2,3,8),true,(216031/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(33021/250000)⟩, ⟨areaIndex (2,3,7),true,(148997/1000000)⟩, ⟨areaIndex (1,2,7),true,(5047/50000)⟩,
   ⟨areaIndex (0,1,8),true,(205063/1000000)⟩, ⟨areaIndex (0,1,7),true,(15513/125000)⟩, ⟨areaIndex (4,5,8),true,(4241/40000)⟩,
   ⟨areaIndex (1,5,8),true,(258917/1000000)⟩, ⟨areaIndex (0,5,8),true,(34309/250000)⟩, ⟨areaIndex (3,7,8),true,(3303/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[198, 12],⟨areaIndex (2,4,5),true,(349589/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 216, 207],⟨areaIndex (0,1,4),true,(391063/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[219, 12, 196],⟨areaIndex (0,3,5),true,(80809/250000)⟩⟩, .regular ⟨.polynomial 43,[8, 31, 6],⟨areaIndex (1,2,4),true,(184223/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 18, 202],⟨areaIndex (1,2,8),true,(75379/250000)⟩⟩, .regular ⟨.polynomial 29,[162, 9, 205],⟨areaIndex (3,5,7),false,(665003/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[200, 17, 35],⟨areaIndex (3,5,7),true,(374181/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 207, 40, 10, 187],⟨areaIndex (0,2,7),true,(100407/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 206, 3, 208, 24],⟨areaIndex (1,2,7),true,(50613/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 207, 11, 209, 25],⟨areaIndex (2,3,7),true,(149209/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 208, 36, 210, 26],⟨areaIndex (2,4,7),true,(132117/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 216, 230, 7, 199],⟨areaIndex (1,3,4),true,(10571/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(10571/62500)⟩, ⟨areaIndex (2,4,7),true,(132117/1000000)⟩, ⟨areaIndex (2,3,7),true,(149209/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50613/500000)⟩, ⟨areaIndex (0,2,7),true,(100407/1000000)⟩, ⟨areaIndex (3,5,7),true,(374181/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(665003/1000000)⟩, ⟨areaIndex (1,2,8),true,(75379/250000)⟩, ⟨areaIndex (1,2,4),true,(184223/500000)⟩,
   ⟨areaIndex (0,3,5),true,(80809/250000)⟩, ⟨areaIndex (0,1,4),true,(391063/1000000)⟩, ⟨areaIndex (2,4,5),true,(349589/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[237, 12, 9, 29, 195],⟨areaIndex (0,2,5),true,(180271/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 207, 10, 33, 170],⟨areaIndex (0,5,8),true,(137893/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 7, 222, 214, 171],⟨areaIndex (1,5,7),true,(5077/25000)⟩⟩, .regular ⟨.polynomial 7,[14, 209, 35, 212, 172],⟨areaIndex (4,5,8),true,(53023/500000)⟩⟩,
   .regular ⟨.polynomial 10,[216, 43, 214, 224, 36, 223, 201],⟨areaIndex (5,7,8),true,(149713/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 217, 32, 34, 224, 16, 174],⟨areaIndex (1,4,7),true,(17041/125000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 38, 214, 35, 224, 18, 198],⟨areaIndex (1,3,8),true,(8877/50000)⟩⟩, .regular ⟨.polynomial 39,[8, 213, 31, 19, 217, 216, 13],⟨areaIndex (2,4,8),true,(35203/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 33, 218],⟨areaIndex (0,2,8),true,(42829/125000)⟩⟩, .regular ⟨.polynomial 40,[238, 7, 215],⟨areaIndex (0,3,5),true,(323893/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 229, 12],⟨areaIndex (1,2,3),true,(68687/200000)⟩⟩, .regular ⟨.polynomial 48,[14, 37, 221],⟨areaIndex (1,2,8),true,(150901/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(150901/500000)⟩, ⟨areaIndex (1,2,3),true,(68687/200000)⟩, ⟨areaIndex (0,3,5),true,(323893/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(42829/125000)⟩, ⟨areaIndex (2,4,8),true,(35203/250000)⟩, ⟨areaIndex (1,3,8),true,(8877/50000)⟩,
   ⟨areaIndex (1,4,7),true,(17041/125000)⟩, ⟨areaIndex (5,7,8),true,(149713/1000000)⟩, ⟨areaIndex (4,5,8),true,(53023/500000)⟩,
   ⟨areaIndex (1,5,7),true,(5077/25000)⟩, ⟨areaIndex (0,5,8),true,(137893/1000000)⟩, ⟨areaIndex (0,2,5),true,(180271/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[204, 13, 224],⟨areaIndex (4,5,7),false,(32823/50000)⟩⟩, .regular ⟨.polynomial 18,[225, 223, 8],⟨areaIndex (2,5,8),true,(335713/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[220, 37, 9],⟨areaIndex (3,5,7),true,(374833/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 39, 10],⟨areaIndex (4,5,7),true,(355087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(68687/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[219, 235, 244, 35, 16, 0, 209],⟨areaIndex (2,5,8),false,(9224/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[186, 228, 43, 22, 249, 235, 226],⟨areaIndex (3,4,7),true,(12569/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[217, 225, 17, 248, 38, 238, 16],⟨areaIndex (1,7,8),true,(53959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[217, 22, 239, 23, 38, 11, 249],⟨areaIndex (0,7,8),true,(30109/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[218, 23, 240, 24, 239, 13, 229],⟨areaIndex (4,7,8),true,(99407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[216, 18, 43, 240, 241, 3, 7],⟨areaIndex (3,7,8),true,(33083/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[192, 229, 9, 37, 22, 13],⟨areaIndex (0,5,8),true,(2162/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2162/15625)⟩, ⟨areaIndex (3,7,8),true,(33083/250000)⟩, ⟨areaIndex (4,7,8),true,(99407/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(30109/200000)⟩, ⟨areaIndex (1,7,8),true,(53959/500000)⟩, ⟨areaIndex (3,4,7),true,(12569/100000)⟩,
   ⟨areaIndex (2,5,8),false,(9224/15625)⟩, ⟨areaIndex (1,2,5),true,(68687/200000)⟩, ⟨areaIndex (4,5,7),true,(355087/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(374833/1000000)⟩, ⟨areaIndex (2,5,8),true,(335713/1000000)⟩, ⟨areaIndex (4,5,7),false,(32823/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[193, 230, 10, 38, 7, 244],⟨areaIndex (1,5,8),true,(259539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[194, 231, 11, 39, 36, 234],⟨areaIndex (4,5,8),true,(106113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[218, 10, 238, 27, 265, 36, 263],⟨areaIndex (0,1,7),true,(124443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[219, 1, 13, 19, 266, 37, 264],⟨areaIndex (0,1,8),true,(41301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 23, 238, 240, 11, 16],⟨areaIndex (1,2,7),true,(6353/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 24, 239, 241, 41, 43],⟨areaIndex (2,3,7),true,(29869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 25, 240, 242, 41, 22],⟨areaIndex (2,4,7),true,(132329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[18, 26, 9, 5, 248, 43, 1],⟨areaIndex (2,3,8),true,(21633/100000)⟩⟩,
   .regular ⟨.polynomial 42,[242, 10],⟨areaIndex (0,2,4),true,(699257/1000000)⟩⟩, .regular ⟨.polynomial 23,[243, 10],⟨areaIndex (2,3,5),true,(366091/500000)⟩⟩,
   .regular ⟨.polynomial 24,[244, 12],⟨areaIndex (2,4,5),true,(699257/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 262, 253],⟨areaIndex (0,1,4),true,(78501/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(78501/200000)⟩, ⟨areaIndex (2,4,5),true,(699257/1000000)⟩, ⟨areaIndex (2,3,5),true,(366091/500000)⟩,
   ⟨areaIndex (0,2,4),true,(699257/1000000)⟩, ⟨areaIndex (2,3,8),true,(21633/100000)⟩, ⟨areaIndex (2,4,7),true,(132329/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29869/200000)⟩, ⟨areaIndex (1,2,7),true,(6353/62500)⟩, ⟨areaIndex (0,1,8),true,(41301/200000)⟩,
   ⟨areaIndex (0,1,7),true,(124443/1000000)⟩, ⟨areaIndex (4,5,8),true,(106113/1000000)⟩, ⟨areaIndex (1,5,8),true,(259539/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[265, 12, 242],⟨areaIndex (0,3,5),true,(20273/62500)⟩⟩, .regular ⟨.polynomial 43,[8, 31, 6],⟨areaIndex (1,2,4),true,(74061/200000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 18, 248],⟨areaIndex (1,2,8),true,(151283/500000)⟩⟩, .regular ⟨.polynomial 29,[208, 9, 251],⟨areaIndex (3,5,7),false,(132931/200000)⟩⟩,
   .regular ⟨.polynomial 30,[246, 17, 35],⟨areaIndex (3,5,7),true,(75009/200000)⟩⟩, .regular ⟨.polynomial 44,[8, 253, 40, 10, 233],⟨areaIndex (0,2,7),true,(50413/500000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 252, 3, 254, 24],⟨areaIndex (1,2,7),true,(101769/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 253, 11, 255, 25],⟨areaIndex (2,3,7),true,(74713/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 254, 36, 256, 26],⟨areaIndex (2,4,7),true,(66171/500000)⟩⟩, .regular ⟨.polynomial 46,[9, 262, 276, 7, 245],⟨areaIndex (1,3,4),true,(169919/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[283, 12, 9, 29, 241],⟨areaIndex (0,2,5),true,(90637/500000)⟩⟩, .regular ⟨.polynomial 34,[0, 253, 10, 33, 216],⟨areaIndex (0,5,8),true,(138647/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(138647/1000000)⟩, ⟨areaIndex (0,2,5),true,(90637/500000)⟩, ⟨areaIndex (1,3,4),true,(169919/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(66171/500000)⟩, ⟨areaIndex (2,3,7),true,(74713/500000)⟩, ⟨areaIndex (1,2,7),true,(101769/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(50413/500000)⟩, ⟨areaIndex (3,5,7),true,(75009/200000)⟩, ⟨areaIndex (3,5,7),false,(132931/200000)⟩,
   ⟨areaIndex (1,2,8),true,(151283/500000)⟩, ⟨areaIndex (1,2,4),true,(74061/200000)⟩, ⟨areaIndex (0,3,5),true,(20273/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[31, 7, 268, 260, 217],⟨areaIndex (1,5,7),true,(204153/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 255, 35, 258, 218],⟨areaIndex (4,5,8),true,(106121/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[262, 43, 260, 270, 36, 269, 247],⟨areaIndex (5,7,8),true,(74997/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 263, 32, 34, 270, 16, 220],⟨areaIndex (1,4,7),true,(68357/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 38, 260, 35, 270, 18, 244],⟨areaIndex (1,3,8),true,(2784/15625)⟩⟩, .regular ⟨.polynomial 39,[8, 259, 31, 19, 263, 262, 13],⟨areaIndex (2,4,8),true,(35259/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 33, 264],⟨areaIndex (0,2,8),true,(344371/1000000)⟩⟩, .regular ⟨.polynomial 40,[284, 7, 261],⟨areaIndex (0,3,5),true,(324647/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 275, 12],⟨areaIndex (1,2,3),true,(68839/200000)⟩⟩, .regular ⟨.polynomial 48,[14, 37, 267],⟨areaIndex (1,2,8),true,(302687/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[250, 13, 270],⟨areaIndex (4,5,7),false,(131247/200000)⟩⟩, .regular ⟨.polynomial 18,[271, 269, 8],⟨areaIndex (2,5,8),true,(167997/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(167997/500000)⟩, ⟨areaIndex (4,5,7),false,(131247/200000)⟩, ⟨areaIndex (1,2,8),true,(302687/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(68839/200000)⟩, ⟨areaIndex (0,3,5),true,(324647/1000000)⟩, ⟨areaIndex (0,2,8),true,(344371/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35259/250000)⟩, ⟨areaIndex (1,3,8),true,(2784/15625)⟩, ⟨areaIndex (1,4,7),true,(68357/500000)⟩,
   ⟨areaIndex (5,7,8),true,(74997/500000)⟩, ⟨areaIndex (4,5,8),true,(106121/1000000)⟩, ⟨areaIndex (1,5,7),true,(204153/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[266, 37, 9],⟨areaIndex (3,5,7),true,(187663/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 39, 10],⟨areaIndex (4,5,7),true,(177761/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(68839/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[265, 281, 290, 35, 16, 0, 255],⟨areaIndex (2,5,8),false,(18441/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[232, 274, 43, 22, 295, 281, 272],⟨areaIndex (3,4,7),true,(62871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[263, 271, 17, 294, 38, 284, 16],⟨areaIndex (1,7,8),true,(108067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[263, 22, 285, 23, 38, 11, 295],⟨areaIndex (0,7,8),true,(37781/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[264, 23, 286, 24, 285, 13, 275],⟨areaIndex (4,7,8),true,(99437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[262, 18, 43, 286, 287, 3, 7],⟨areaIndex (3,7,8),true,(66211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[238, 275, 9, 37, 22, 13],⟨areaIndex (0,5,8),true,(138851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[239, 276, 10, 38, 7, 290],⟨areaIndex (1,5,8),true,(64951/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[240, 277, 11, 39, 36, 280],⟨areaIndex (4,5,8),true,(2123/20000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(2123/20000)⟩, ⟨areaIndex (1,5,8),true,(64951/250000)⟩, ⟨areaIndex (0,5,8),true,(138851/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(66211/500000)⟩, ⟨areaIndex (4,7,8),true,(99437/1000000)⟩, ⟨areaIndex (0,7,8),true,(37781/250000)⟩,
   ⟨areaIndex (1,7,8),true,(108067/1000000)⟩, ⟨areaIndex (3,4,7),true,(62871/500000)⟩, ⟨areaIndex (2,5,8),false,(18441/31250)⟩,
   ⟨areaIndex (1,2,5),true,(68839/200000)⟩, ⟨areaIndex (4,5,7),true,(177761/500000)⟩, ⟨areaIndex (3,5,7),true,(187663/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[264, 10, 284, 27, 311, 36, 309],⟨areaIndex (0,1,7),true,(24919/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[265, 1, 13, 19, 312, 37, 310],⟨areaIndex (0,1,8),true,(207149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 23, 284, 286, 11, 16],⟨areaIndex (1,2,7),true,(50973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 24, 285, 287, 41, 43],⟨areaIndex (2,3,7),true,(74741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 25, 286, 288, 41, 22],⟨areaIndex (2,4,7),true,(132427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[18, 26, 9, 5, 294, 43, 1],⟨areaIndex (2,3,8),true,(216447/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[288, 10],⟨areaIndex (0,2,4),true,(699287/1000000)⟩⟩, .regular ⟨.polynomial 23,[289, 10],⟨areaIndex (2,3,5),true,(45767/62500)⟩⟩,
   .regular ⟨.polynomial 24,[290, 12],⟨areaIndex (2,4,5),true,(699287/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 308, 299],⟨areaIndex (0,1,4),true,(393149/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[311, 12, 288],⟨areaIndex (0,3,5),true,(324851/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 31, 6],⟨areaIndex (1,2,4),true,(371087/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(371087/1000000)⟩, ⟨areaIndex (0,3,5),true,(324851/1000000)⟩, ⟨areaIndex (0,1,4),true,(393149/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(699287/1000000)⟩, ⟨areaIndex (2,3,5),true,(45767/62500)⟩, ⟨areaIndex (0,2,4),true,(699287/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(216447/1000000)⟩, ⟨areaIndex (2,4,7),true,(132427/1000000)⟩, ⟨areaIndex (2,3,7),true,(74741/500000)⟩,
   ⟨areaIndex (1,2,7),true,(50973/500000)⟩, ⟨areaIndex (0,1,8),true,(207149/1000000)⟩, ⟨areaIndex (0,1,7),true,(24919/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[9, 18, 294],⟨areaIndex (1,2,8),true,(303013/1000000)⟩⟩, .regular ⟨.polynomial 29,[254, 9, 297],⟨areaIndex (3,5,7),false,(332259/500000)⟩⟩,
   .regular ⟨.polynomial 30,[292, 17, 35],⟨areaIndex (3,5,7),true,(46927/125000)⟩⟩, .regular ⟨.polynomial 44,[8, 299, 40, 10, 279],⟨areaIndex (0,2,7),true,(100999/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 298, 3, 300, 24],⟨areaIndex (1,2,7),true,(50999/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 299, 11, 301, 25],⟨areaIndex (2,3,7),true,(29903/200000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 300, 36, 302, 26],⟨areaIndex (2,4,7),true,(8277/62500)⟩⟩, .regular ⟨.polynomial 46,[9, 308, 322, 7, 291],⟨areaIndex (1,3,4),true,(170253/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[329, 12, 9, 29, 287],⟨areaIndex (0,2,5),true,(181699/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 299, 10, 33, 262],⟨areaIndex (0,5,8),true,(13897/100000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 7, 314, 306, 263],⟨areaIndex (1,5,7),true,(3197/15625)⟩⟩, .regular ⟨.polynomial 7,[14, 301, 35, 304, 264],⟨areaIndex (4,5,8),true,(106153/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(106153/1000000)⟩, ⟨areaIndex (1,5,7),true,(3197/15625)⟩, ⟨areaIndex (0,5,8),true,(13897/100000)⟩,
   ⟨areaIndex (0,2,5),true,(181699/1000000)⟩, ⟨areaIndex (1,3,4),true,(170253/1000000)⟩, ⟨areaIndex (2,4,7),true,(8277/62500)⟩,
   ⟨areaIndex (2,3,7),true,(29903/200000)⟩, ⟨areaIndex (1,2,7),true,(50999/500000)⟩, ⟨areaIndex (0,2,7),true,(100999/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(46927/125000)⟩, ⟨areaIndex (3,5,7),false,(332259/500000)⟩, ⟨areaIndex (1,2,8),true,(303013/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[308, 43, 306, 316, 36, 315, 293],⟨areaIndex (5,7,8),true,(150117/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 309, 32, 34, 316, 16, 266],⟨areaIndex (1,4,7),true,(34219/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 38, 306, 35, 316, 18, 290],⟨areaIndex (1,3,8),true,(178447/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 305, 31, 19, 309, 308, 13],⟨areaIndex (2,4,8),true,(1129/8000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 33, 310],⟨areaIndex (0,2,8),true,(345123/1000000)⟩⟩, .regular ⟨.polynomial 40,[330, 7, 307],⟨areaIndex (0,3,5),true,(32497/100000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 321, 12],⟨areaIndex (1,2,3),true,(344513/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 37, 313],⟨areaIndex (1,2,8),true,(60613/200000)⟩⟩,
   .regular ⟨.polynomial 41,[296, 13, 316],⟨areaIndex (4,5,7),false,(131229/200000)⟩⟩, .regular ⟨.polynomial 18,[317, 315, 8],⟨areaIndex (2,5,8),true,(336117/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[312, 37, 9],⟨areaIndex (3,5,7),true,(375539/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 39, 10],⟨areaIndex (4,5,7),true,(355707/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(355707/1000000)⟩, ⟨areaIndex (3,5,7),true,(375539/1000000)⟩, ⟨areaIndex (2,5,8),true,(336117/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(131229/200000)⟩, ⟨areaIndex (1,2,8),true,(60613/200000)⟩, ⟨areaIndex (1,2,3),true,(344513/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(32497/100000)⟩, ⟨areaIndex (0,2,8),true,(345123/1000000)⟩, ⟨areaIndex (2,4,8),true,(1129/8000)⟩,
   ⟨areaIndex (1,3,8),true,(178447/1000000)⟩, ⟨areaIndex (1,4,7),true,(34219/250000)⟩, ⟨areaIndex (5,7,8),true,(150117/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(344513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[311, 327, 336, 35, 16, 0, 301],⟨areaIndex (2,5,8),false,(590017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[278, 320, 43, 22, 341, 327, 318],⟨areaIndex (3,4,7),true,(25153/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[309, 317, 17, 340, 38, 330, 16],⟨areaIndex (1,7,8),true,(108131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[309, 22, 331, 23, 38, 11, 341],⟨areaIndex (0,7,8),true,(75689/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[310, 23, 332, 24, 331, 13, 321],⟨areaIndex (4,7,8),true,(99449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[308, 18, 43, 332, 333, 3, 7],⟨areaIndex (3,7,8),true,(132461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[284, 321, 9, 37, 22, 13],⟨areaIndex (0,5,8),true,(69529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[285, 322, 10, 38, 7, 336],⟨areaIndex (1,5,8),true,(259919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[286, 323, 11, 39, 36, 326],⟨areaIndex (4,5,8),true,(53083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[310, 10, 330, 27, 357, 36, 355],⟨areaIndex (0,1,7),true,(124663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[311, 1, 13, 19, 358, 37, 356],⟨areaIndex (0,1,8),true,(207437/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(207437/1000000)⟩, ⟨areaIndex (0,1,7),true,(124663/1000000)⟩, ⟨areaIndex (4,5,8),true,(53083/500000)⟩,
   ⟨areaIndex (1,5,8),true,(259919/1000000)⟩, ⟨areaIndex (0,5,8),true,(69529/500000)⟩, ⟨areaIndex (3,7,8),true,(132461/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99449/1000000)⟩, ⟨areaIndex (0,7,8),true,(75689/500000)⟩, ⟨areaIndex (1,7,8),true,(108131/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25153/200000)⟩, ⟨areaIndex (2,5,8),false,(590017/1000000)⟩, ⟨areaIndex (1,2,5),true,(344513/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 23, 330, 332, 11, 16],⟨areaIndex (1,2,7),true,(12759/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 24, 331, 333, 41, 43],⟨areaIndex (2,3,7),true,(149539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 25, 332, 334, 41, 22],⟨areaIndex (2,4,7),true,(132467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[18, 26, 9, 5, 340, 43, 1],⟨areaIndex (2,3,8),true,(13531/62500)⟩⟩,
   .regular ⟨.polynomial 42,[334, 10],⟨areaIndex (0,2,4),true,(699299/1000000)⟩⟩, .regular ⟨.polynomial 23,[335, 10],⟨areaIndex (2,3,5),true,(732311/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[336, 12],⟨areaIndex (2,4,5),true,(699299/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 354, 345],⟨areaIndex (0,1,4),true,(393437/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[357, 12, 334],⟨areaIndex (0,3,5),true,(162529/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 31, 6],⟨areaIndex (1,2,4),true,(74283/200000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 18, 340],⟨areaIndex (1,2,8),true,(303203/1000000)⟩⟩, .regular ⟨.polynomial 29,[300, 9, 343],⟨areaIndex (3,5,7),false,(664461/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(664461/1000000)⟩, ⟨areaIndex (1,2,8),true,(303203/1000000)⟩, ⟨areaIndex (1,2,4),true,(74283/200000)⟩,
   ⟨areaIndex (0,3,5),true,(162529/500000)⟩, ⟨areaIndex (0,1,4),true,(393437/1000000)⟩, ⟨areaIndex (2,4,5),true,(699299/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(732311/1000000)⟩, ⟨areaIndex (0,2,4),true,(699299/1000000)⟩, ⟨areaIndex (2,3,8),true,(13531/62500)⟩,
   ⟨areaIndex (2,4,7),true,(132467/1000000)⟩, ⟨areaIndex (2,3,7),true,(149539/1000000)⟩, ⟨areaIndex (1,2,7),true,(12759/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[338, 17, 35],⟨areaIndex (3,5,7),true,(187789/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 345, 40, 10, 325],⟨areaIndex (0,2,7),true,(101073/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 344, 3, 346, 24],⟨areaIndex (1,2,7),true,(51047/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 345, 11, 347, 25],⟨areaIndex (2,3,7),true,(149553/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 346, 36, 348, 26],⟨areaIndex (2,4,7),true,(132469/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 354, 368, 7, 337],⟨areaIndex (1,3,4),true,(34079/200000)⟩⟩,
   .regular ⟨.polynomial 33,[375, 12, 9, 29, 333],⟨areaIndex (0,2,5),true,(181879/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 345, 10, 33, 308],⟨areaIndex (0,5,8),true,(139109/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 7, 360, 352, 309],⟨areaIndex (1,5,7),true,(204801/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 347, 35, 350, 310],⟨areaIndex (4,5,8),true,(106167/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[354, 43, 352, 362, 36, 361, 339],⟨areaIndex (5,7,8),true,(15017/100000)⟩⟩, .regular ⟨.polynomial 37,[5, 355, 32, 34, 362, 16, 312],⟨areaIndex (1,4,7),true,(27389/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(27389/200000)⟩, ⟨areaIndex (5,7,8),true,(15017/100000)⟩, ⟨areaIndex (4,5,8),true,(106167/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(204801/1000000)⟩, ⟨areaIndex (0,5,8),true,(139109/1000000)⟩, ⟨areaIndex (0,2,5),true,(181879/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(34079/200000)⟩, ⟨areaIndex (2,4,7),true,(132469/1000000)⟩, ⟨areaIndex (2,3,7),true,(149553/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(51047/500000)⟩, ⟨areaIndex (0,2,7),true,(101073/1000000)⟩, ⟨areaIndex (3,5,7),true,(187789/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[6, 38, 352, 35, 362, 18, 336],⟨areaIndex (1,3,8),true,(178563/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 351, 31, 19, 355, 354, 13],⟨areaIndex (2,4,8),true,(141161/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 33, 356],⟨areaIndex (0,2,8),true,(345451/1000000)⟩⟩, .regular ⟨.polynomial 40,[376, 7, 353],⟨areaIndex (0,3,5),true,(325109/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 367, 12],⟨areaIndex (1,2,3),true,(344647/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 37, 359],⟨areaIndex (1,2,8),true,(12129/40000)⟩⟩,
   .regular ⟨.polynomial 41,[342, 13, 362],⟨areaIndex (4,5,7),false,(164027/250000)⟩⟩, .regular ⟨.polynomial 18,[363, 361, 8],⟨areaIndex (2,5,8),true,(33617/100000)⟩⟩,
   .regular ⟨.polynomial 19,[358, 37, 9],⟨areaIndex (3,5,7),true,(375631/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 39, 10],⟨areaIndex (4,5,7),true,(177893/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(344647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[357, 373, 382, 35, 16, 0, 347],⟨areaIndex (2,5,8),false,(589977/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(589977/1000000)⟩, ⟨areaIndex (1,2,5),true,(344647/1000000)⟩, ⟨areaIndex (4,5,7),true,(177893/500000)⟩,
   ⟨areaIndex (3,5,7),true,(375631/1000000)⟩, ⟨areaIndex (2,5,8),true,(33617/100000)⟩, ⟨areaIndex (4,5,7),false,(164027/250000)⟩,
   ⟨areaIndex (1,2,8),true,(12129/40000)⟩, ⟨areaIndex (1,2,3),true,(344647/1000000)⟩, ⟨areaIndex (0,3,5),true,(325109/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(345451/1000000)⟩, ⟨areaIndex (2,4,8),true,(141161/1000000)⟩, ⟨areaIndex (1,3,8),true,(178563/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[324, 366, 43, 22, 387, 373, 364],⟨areaIndex (3,4,7),true,(5031/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[355, 363, 17, 386, 38, 376, 16],⟨areaIndex (1,7,8),true,(108159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[355, 22, 377, 23, 38, 11, 387],⟨areaIndex (0,7,8),true,(15149/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[356, 23, 378, 24, 377, 13, 367],⟨areaIndex (4,7,8),true,(99453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[354, 18, 43, 378, 379, 3, 7],⟨areaIndex (3,7,8),true,(66239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[330, 367, 9, 37, 22, 13],⟨areaIndex (0,5,8),true,(139147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[331, 368, 10, 38, 7, 382],⟨areaIndex (1,5,8),true,(4062/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[332, 369, 11, 39, 36, 372],⟨areaIndex (4,5,8),true,(26543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[356, 10, 376, 27, 403, 36, 401],⟨areaIndex (0,1,7),true,(124693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[357, 1, 13, 19, 404, 37, 402],⟨areaIndex (0,1,8),true,(41513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 23, 376, 378, 11, 16],⟨areaIndex (1,2,7),true,(51063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 24, 377, 379, 41, 43],⟨areaIndex (2,3,7),true,(149563/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(149563/1000000)⟩, ⟨areaIndex (1,2,7),true,(51063/500000)⟩, ⟨areaIndex (0,1,8),true,(41513/200000)⟩,
   ⟨areaIndex (0,1,7),true,(124693/1000000)⟩, ⟨areaIndex (4,5,8),true,(26543/250000)⟩, ⟨areaIndex (1,5,8),true,(4062/15625)⟩,
   ⟨areaIndex (0,5,8),true,(139147/1000000)⟩, ⟨areaIndex (3,7,8),true,(66239/500000)⟩, ⟨areaIndex (4,7,8),true,(99453/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(15149/100000)⟩, ⟨areaIndex (1,7,8),true,(108159/1000000)⟩, ⟨areaIndex (3,4,7),true,(5031/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 25, 378, 380, 41, 22],⟨areaIndex (2,4,7),true,(33121/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[18, 26, 9, 5, 386, 43, 1],⟨areaIndex (2,3,8),true,(43303/200000)⟩⟩,
   .regular ⟨.polynomial 42,[380, 10],⟨areaIndex (0,2,4),true,(699303/1000000)⟩⟩, .regular ⟨.polynomial 23,[381, 10],⟨areaIndex (2,3,5),true,(91541/125000)⟩⟩,
   .regular ⟨.polynomial 24,[382, 12],⟨areaIndex (2,4,5),true,(699303/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 400, 391],⟨areaIndex (0,1,4),true,(78713/200000)⟩⟩,
   .regular ⟨.polynomial 27,[403, 12, 380],⟨areaIndex (0,3,5),true,(325147/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 31, 6],⟨areaIndex (1,2,4),true,(74311/200000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 18, 386],⟨areaIndex (1,2,8),true,(60657/200000)⟩⟩, .regular ⟨.polynomial 29,[346, 9, 389],⟨areaIndex (3,5,7),false,(664437/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[384, 17, 35],⟨areaIndex (3,5,7),true,(11739/31250)⟩⟩, .regular ⟨.polynomial 44,[8, 391, 40, 10, 371],⟨areaIndex (0,2,7),true,(6319/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6319/62500)⟩, ⟨areaIndex (3,5,7),true,(11739/31250)⟩, ⟨areaIndex (3,5,7),false,(664437/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(60657/200000)⟩, ⟨areaIndex (1,2,4),true,(74311/200000)⟩, ⟨areaIndex (0,3,5),true,(325147/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(78713/200000)⟩, ⟨areaIndex (2,4,5),true,(699303/1000000)⟩, ⟨areaIndex (2,3,5),true,(91541/125000)⟩,
   ⟨areaIndex (0,2,4),true,(699303/1000000)⟩, ⟨areaIndex (2,3,8),true,(43303/200000)⟩, ⟨areaIndex (2,4,7),true,(33121/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 45,[25, 390, 3, 392, 24],⟨areaIndex (1,2,7),true,(20427/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 391, 11, 393, 25],⟨areaIndex (2,3,7),true,(149569/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 392, 36, 394, 26],⟨areaIndex (2,4,7),true,(26497/200000)⟩⟩, .regular ⟨.polynomial 46,[9, 400, 414, 7, 383],⟨areaIndex (1,3,4),true,(170457/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[421, 12, 9, 29, 379],⟨areaIndex (0,2,5),true,(45489/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 391, 10, 33, 354],⟨areaIndex (0,5,8),true,(139169/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 7, 406, 398, 355],⟨areaIndex (1,5,7),true,(204883/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 393, 35, 396, 356],⟨areaIndex (4,5,8),true,(106173/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[400, 43, 398, 408, 36, 407, 385],⟨areaIndex (5,7,8),true,(9387/62500)⟩⟩, .regular ⟨.polynomial 38,[5, 37, 397, 34, 407, 17, 381],⟨areaIndex (1,3,8),true,(178613/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 396, 30, 18, 400, 399, 12],⟨areaIndex (2,4,8),true,(5647/40000)⟩⟩, .regular ⟨.polynomial 49,[430, 34, 20, 410, 17, 9, 387],⟨areaIndex (0,3,7),true,(34953/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(34953/200000)⟩, ⟨areaIndex (2,4,8),true,(5647/40000)⟩, ⟨areaIndex (1,3,8),true,(178613/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(9387/62500)⟩, ⟨areaIndex (4,5,8),true,(106173/1000000)⟩, ⟨areaIndex (1,5,7),true,(204883/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(139169/1000000)⟩, ⟨areaIndex (0,2,5),true,(45489/250000)⟩, ⟨areaIndex (1,3,4),true,(170457/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(26497/200000)⟩, ⟨areaIndex (2,3,7),true,(149569/1000000)⟩, ⟨areaIndex (1,2,7),true,(20427/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 47,[12, 33, 402],⟨areaIndex (0,2,8),true,(172797/500000)⟩⟩, .regular ⟨.polynomial 40,[422, 7, 399],⟨areaIndex (0,3,5),true,(325169/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 413, 12],⟨areaIndex (1,2,3),true,(5386/15625)⟩⟩, .regular ⟨.polynomial 48,[14, 37, 405],⟨areaIndex (1,2,8),true,(151647/500000)⟩⟩,
   .regular ⟨.polynomial 41,[388, 13, 408],⟨areaIndex (4,5,7),false,(164023/250000)⟩⟩, .regular ⟨.polynomial 18,[409, 407, 8],⟨areaIndex (2,5,8),true,(5253/15625)⟩⟩,
   .regular ⟨.polynomial 19,[404, 37, 9],⟨areaIndex (3,5,7),true,(37567/100000)⟩⟩, .regular ⟨.polynomial 20,[11, 39, 10],⟨areaIndex (4,5,7),true,(177909/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(5386/15625)⟩⟩, .regular ⟨.polynomial 50,[28],⟨areaIndex (2,3,4),false,(300697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[404, 420, 429, 36, 17, 1, 394],⟨areaIndex (2,5,8),false,(14749/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[371, 413, 44, 23, 434, 420, 411],⟨areaIndex (3,4,7),true,(6289/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6289/50000)⟩, ⟨areaIndex (2,5,8),false,(14749/25000)⟩, ⟨areaIndex (2,3,4),false,(300697/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5386/15625)⟩, ⟨areaIndex (4,5,7),true,(177909/500000)⟩, ⟨areaIndex (3,5,7),true,(37567/100000)⟩,
   ⟨areaIndex (2,5,8),true,(5253/15625)⟩, ⟨areaIndex (4,5,7),false,(164023/250000)⟩, ⟨areaIndex (1,2,8),true,(151647/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5386/15625)⟩, ⟨areaIndex (0,3,5),true,(325169/1000000)⟩, ⟨areaIndex (0,2,8),true,(172797/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[402, 410, 18, 433, 39, 423, 17],⟨areaIndex (1,7,8),true,(108171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[402, 23, 424, 24, 39, 12, 434],⟨areaIndex (0,7,8),true,(151539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[403, 24, 425, 25, 424, 15, 414],⟨areaIndex (4,7,8),true,(19891/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[401, 19, 44, 425, 426, 3, 8],⟨areaIndex (3,7,8),true,(66243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[377, 414, 10, 38, 23, 14],⟨areaIndex (0,5,8),true,(27837/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[378, 415, 11, 39, 36, 418],⟨areaIndex (4,5,8),true,(4247/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[402, 10, 422, 27, 39, 25],⟨areaIndex (0,2,7),true,(25279/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[403, 1, 13, 20, 450, 37, 448],⟨areaIndex (0,1,8),true,(207621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 23, 422, 424, 11, 16],⟨areaIndex (1,2,7),true,(25537/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 24, 423, 425, 41, 43],⟨areaIndex (2,3,7),true,(149573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 25, 424, 426, 41, 23],⟨areaIndex (2,4,7),true,(132491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[18, 26, 8, 5, 432, 43, 1],⟨areaIndex (2,3,8),true,(216523/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(216523/1000000)⟩, ⟨areaIndex (2,4,7),true,(132491/1000000)⟩, ⟨areaIndex (2,3,7),true,(149573/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25537/250000)⟩, ⟨areaIndex (0,1,8),true,(207621/1000000)⟩, ⟨areaIndex (0,2,7),true,(25279/250000)⟩,
   ⟨areaIndex (4,5,8),true,(4247/40000)⟩, ⟨areaIndex (0,5,8),true,(27837/200000)⟩, ⟨areaIndex (3,7,8),true,(66243/500000)⟩,
   ⟨areaIndex (4,7,8),true,(19891/200000)⟩, ⟨areaIndex (0,7,8),true,(151539/1000000)⟩, ⟨areaIndex (1,7,8),true,(108171/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 42,[426, 9],⟨areaIndex (0,2,4),true,(139861/200000)⟩⟩, .regular ⟨.polynomial 23,[427, 9],⟨areaIndex (2,3,5),true,(45771/62500)⟩⟩,
   .regular ⟨.polynomial 24,[428, 11],⟨areaIndex (2,4,5),true,(139861/200000)⟩⟩, .regular ⟨.polynomial 51,[8, 27, 5],⟨areaIndex (0,2,3),true,(212727/500000)⟩⟩,
   .regular ⟨.polynomial 27,[449, 11, 426],⟨areaIndex (0,3,5),true,(65037/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 16, 431],⟨areaIndex (1,2,8),true,(303319/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[391, 8, 434],⟨areaIndex (3,5,7),false,(664427/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 435, 38, 8, 415],⟨areaIndex (0,2,7),true,(101117/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 434, 2, 436, 21],⟨areaIndex (1,2,7),true,(12769/125000)⟩⟩, .regular ⟨.polynomial 31,[7, 435, 9, 437, 22],⟨areaIndex (2,3,7),true,(18697/125000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 433, 457, 441, 24],⟨areaIndex (0,3,9),true,(108937/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 434, 442, 436, 25],⟨areaIndex (3,5,9),true,(255261/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(255261/1000000)⟩, ⟨areaIndex (0,3,9),true,(108937/500000)⟩, ⟨areaIndex (2,3,7),true,(18697/125000)⟩,
   ⟨areaIndex (1,2,7),true,(12769/125000)⟩, ⟨areaIndex (0,2,7),true,(101117/1000000)⟩, ⟨areaIndex (3,5,7),false,(664427/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(303319/1000000)⟩, ⟨areaIndex (0,3,5),true,(65037/200000)⟩, ⟨areaIndex (0,2,3),true,(212727/500000)⟩,
   ⟨areaIndex (2,4,5),true,(139861/200000)⟩, ⟨areaIndex (2,3,5),true,(45771/62500)⟩, ⟨areaIndex (0,2,4),true,(139861/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[465, 10, 7, 27, 423],⟨areaIndex (0,2,5),true,(45497/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 435, 8, 31, 398],⟨areaIndex (0,5,8),true,(69597/500000)⟩⟩,
   .regular ⟨.polynomial 10,[442, 40, 440, 450, 32, 449, 427],⟨areaIndex (5,7,8),true,(75101/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 437, 24, 13, 441, 440, 8],⟨areaIndex (2,4,8),true,(70591/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 26, 442],⟨areaIndex (0,2,8),true,(43207/125000)⟩⟩, .regular ⟨.polynomial 40,[462, 3, 439],⟨areaIndex (0,3,5),true,(162597/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 453, 8],⟨areaIndex (1,2,3),true,(43091/125000)⟩⟩, .regular ⟨.polynomial 48,[10, 30, 445],⟨areaIndex (1,2,8),true,(303323/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[448, 446, 5],⟨areaIndex (2,5,8),true,(168101/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (1,2,5),true,(43091/125000)⟩⟩,
   .regular ⟨.polynomial 50,[19],⟨areaIndex (2,3,4),false,(60139/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[441, 457, 466, 27, 10, 1, 431],⟨areaIndex (2,5,8),false,(589953/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(589953/1000000)⟩, ⟨areaIndex (2,3,4),false,(60139/200000)⟩, ⟨areaIndex (1,2,5),true,(43091/125000)⟩,
   ⟨areaIndex (2,5,8),true,(168101/500000)⟩, ⟨areaIndex (1,2,8),true,(303323/1000000)⟩, ⟨areaIndex (1,2,3),true,(43091/125000)⟩,
   ⟨areaIndex (0,3,5),true,(162597/500000)⟩, ⟨areaIndex (0,2,8),true,(43207/125000)⟩, ⟨areaIndex (2,4,8),true,(70591/500000)⟩,
   ⟨areaIndex (5,7,8),true,(75101/500000)⟩, ⟨areaIndex (0,5,8),true,(69597/500000)⟩, ⟨areaIndex (0,2,5),true,(45497/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[437, 14, 459, 15, 458, 8, 448],⟨areaIndex (4,7,8),true,(1554/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[410, 447, 4, 25, 3, 461],⟨areaIndex (1,5,8),true,(129999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 11, 452, 454, 4, 6],⟨areaIndex (1,2,7),true,(51079/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 12, 453, 455, 24, 11],⟨areaIndex (2,4,7),true,(66247/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(66247/500000)⟩, ⟨areaIndex (1,2,7),true,(51079/500000)⟩, ⟨areaIndex (1,5,8),true,(129999/500000)⟩,
   ⟨areaIndex (4,7,8),true,(1554/15625)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(43207/125000)⟩, ⟨areaIndex (0,3,5),true,(162597/500000)⟩, ⟨areaIndex (0,3,9),true,(108937/500000)⟩,
   ⟨areaIndex (1,2,7),true,(51079/500000)⟩, ⟨areaIndex (1,2,8),true,(303323/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(129999/500000)⟩, ⟨areaIndex (2,3,4),false,(60139/200000)⟩,
   ⟨areaIndex (2,4,7),true,(66247/500000)⟩, ⟨areaIndex (2,4,8),true,(70591/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(255261/1000000)⟩, ⟨areaIndex (4,7,8),true,(1554/15625)⟩]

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
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppStage0
