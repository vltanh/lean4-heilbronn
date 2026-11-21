module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(41920164703/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(19417486459/50000000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (41920164703/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (19417486459/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 2 0 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 0 2 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 9 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 1 3 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 1 2 3 4

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 36, 8],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 35, 20],⟨areaIndex (1,4,7),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 29, 20],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 30, 10],⟨areaIndex (1,8,9),false,(163101/250000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 28, 37, 32, 5],⟨areaIndex (1,2,7),true,(10793/100000)⟩⟩, .regular ⟨.polynomial 5,[52, 22, 46, 38, 7],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 27, 39, 29, 9],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 21, 2, 25, 4],⟨areaIndex (2,4,7),true,(126431/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 24, 30, 0, 8],⟨areaIndex (2,3,7),true,(56011/500000)⟩⟩, .regular ⟨.polynomial 9,[54, 27, 50, 36, 11],⟨areaIndex (0,4,8),true,(51277/500000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 19, 0, 2, 9],⟨areaIndex (2,4,8),true,(5583/50000)⟩⟩, .regular ⟨.polynomial 11,[40, 0, 38, 31, 13],⟨areaIndex (4,5,8),true,(69537/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(69537/500000)⟩, ⟨areaIndex (2,4,8),true,(5583/50000)⟩, ⟨areaIndex (0,4,8),true,(51277/500000)⟩,
   ⟨areaIndex (2,3,7),true,(56011/500000)⟩, ⟨areaIndex (2,4,7),true,(126431/1000000)⟩, ⟨areaIndex (2,4,9),true,(108869/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,7),true,(10793/100000)⟩, ⟨areaIndex (1,8,9),false,(163101/250000)⟩,
   ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (1,4,7),false,(294941/500000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 21, 39, 4, 10],⟨areaIndex (2,4,8),true,(32337/250000)⟩⟩, .regular ⟨.polynomial 13,[41, 6, 39, 5, 15],⟨areaIndex (4,7,9),true,(38059/250000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 0, 40, 23, 12],⟨areaIndex (4,8,9),true,(16677/125000)⟩⟩, .regular ⟨.polynomial 15,[54, 48, 1, 62, 51, 50, 19],⟨areaIndex (1,2,7),true,(59449/500000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 46, 30, 48, 31, 47, 19],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 17,[30, 62, 53, 52, 11, 45, 18],⟨areaIndex (0,2,7),true,(63149/500000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 51, 32, 44, 5, 42, 14],⟨areaIndex (2,4,7),true,(209/1600)⟩⟩, .regular ⟨.polynomial 19,[65, 6, 59, 54, 61, 42, 25],⟨areaIndex (1,3,8),true,(110831/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 3, 32, 34, 42, 29, 20],⟨areaIndex (3,7,8),true,(25157/250000)⟩⟩, .regular ⟨.polynomial 21,[27, 11, 8],⟨areaIndex (0,2,8),false,(25987/40000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 59, 31],⟨areaIndex (0,4,7),true,(144277/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 54, 14],⟨areaIndex (1,2,3),true,(4049/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(4049/12500)⟩, ⟨areaIndex (0,4,7),true,(144277/500000)⟩, ⟨areaIndex (0,2,8),false,(25987/40000)⟩,
   ⟨areaIndex (3,7,8),true,(25157/250000)⟩, ⟨areaIndex (1,3,8),true,(110831/1000000)⟩, ⟨areaIndex (2,4,7),true,(209/1600)⟩,
   ⟨areaIndex (0,2,7),true,(63149/500000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (1,2,7),true,(59449/500000)⟩,
   ⟨areaIndex (4,8,9),true,(16677/125000)⟩, ⟨areaIndex (4,7,9),true,(38059/250000)⟩, ⟨areaIndex (2,4,8),true,(32337/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[26, 51, 11],⟨areaIndex (1,2,8),false,(276767/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 50, 39],⟨areaIndex (1,2,8),true,(152449/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 53, 37],⟨areaIndex (1,3,4),true,(296831/1000000)⟩⟩, .regular ⟨.polynomial 27,[43, 41, 10],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 7, 11],⟨areaIndex (3,5,7),true,(324693/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 38, 12],⟨areaIndex (4,5,7),true,(363139/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(4049/12500)⟩⟩, .regular ⟨.polynomial 31,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[10, 46, 69, 14, 70, 25, 17],⟨areaIndex (4,7,9),true,(197401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[38, 44, 23, 73, 76, 64, 61],⟨areaIndex (1,7,8),true,(60867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[38, 1, 70, 11, 81, 69, 67],⟨areaIndex (1,2,7),true,(19563/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,4, false⟩,[37, 16, 63, 0, 37],⟨areaIndex (1,4,7),false,(488753/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(488753/1000000)⟩, ⟨areaIndex (1,2,7),true,(19563/125000)⟩, ⟨areaIndex (1,7,8),true,(60867/500000)⟩,
   ⟨areaIndex (4,7,9),true,(197401/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(4049/12500)⟩,
   ⟨areaIndex (4,5,7),true,(363139/1000000)⟩, ⟨areaIndex (3,5,7),true,(324693/1000000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (1,3,4),true,(296831/1000000)⟩, ⟨areaIndex (1,2,8),true,(152449/500000)⟩, ⟨areaIndex (1,2,8),false,(276767/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,2,4, true⟩,[38, 17, 64, 1, 38],⟨areaIndex (2,4,7),false,(170189/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[39, 24, 64, 11, 6, 37],⟨areaIndex (2,5,8),false,(574939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[40, 25, 65, 12, 67, 58],⟨areaIndex (4,5,8),true,(147927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[14, 53, 5, 4, 74, 26],⟨areaIndex (2,4,7),true,(153171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[15, 54, 6, 5, 9, 2],⟨areaIndex (2,5,7),false,(7437/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[5, 50, 7, 68, 76, 1],⟨areaIndex (2,4,8),true,(161199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[6, 51, 8, 69, 11, 42, 1],⟨areaIndex (2,5,8),false,(541053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 59, 34, 90, 89, 87],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[44, 14, 60, 4, 44],⟨areaIndex (4,5,7),false,(317703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[45, 6, 17, 3, 68, 67],⟨areaIndex (2,3,8),true,(169491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 29, 60, 62, 68, 0],⟨areaIndex (2,3,7),true,(74211/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 30, 56, 8, 70, 69, 0],⟨areaIndex (2,3,8),true,(4193/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(4193/20000)⟩, ⟨areaIndex (2,3,7),true,(74211/500000)⟩, ⟨areaIndex (2,3,8),true,(169491/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(317703/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (2,5,8),false,(541053/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(161199/1000000)⟩, ⟨areaIndex (2,5,7),false,(7437/25000)⟩, ⟨areaIndex (2,4,7),true,(153171/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(147927/1000000)⟩, ⟨areaIndex (2,5,8),false,(574939/1000000)⟩, ⟨areaIndex (2,4,7),false,(170189/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[62, 27],⟨areaIndex (2,3,5),true,(350239/500000)⟩⟩, .regular ⟨.polynomial 33,[14, 80, 2],⟨areaIndex (1,2,3),true,(198963/500000)⟩⟩,
   .regular ⟨.polynomial 1,[52, 15, 10],⟨areaIndex (1,4,7),false,(466207/1000000)⟩⟩, .regular ⟨.polynomial 2,[53, 78, 9],⟨areaIndex (1,2,8),false,(521683/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[79, 18, 61],⟨areaIndex (1,4,7),true,(153867/500000)⟩⟩, .regular ⟨.polynomial 7,[88, 67, 18, 11, 1],⟨areaIndex (2,4,7),true,(86039/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 68, 6, 70, 11],⟨areaIndex (2,3,7),true,(156439/1000000)⟩⟩, .regular ⟨.polynomial 9,[100, 13, 96, 82, 57],⟨areaIndex (0,4,8),true,(116759/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[91, 65, 83, 2, 5],⟨areaIndex (2,4,8),true,(172767/1000000)⟩⟩, .regular ⟨.polynomial 36,[22, 66, 4, 71, 20],⟨areaIndex (1,7,8),true,(126841/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 38, 72, 90, 30, 89, 61],⟨areaIndex (5,7,8),true,(34639/250000)⟩⟩, .regular ⟨.polynomial 37,[9, 68, 82, 1, 32, 73, 61],⟨areaIndex (3,7,8),true,(20527/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20527/200000)⟩, ⟨areaIndex (5,7,8),true,(34639/250000)⟩, ⟨areaIndex (1,7,8),true,(126841/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(172767/1000000)⟩, ⟨areaIndex (0,4,8),true,(116759/1000000)⟩, ⟨areaIndex (2,3,7),true,(156439/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(86039/500000)⟩, ⟨areaIndex (1,4,7),true,(153867/500000)⟩, ⟨areaIndex (1,2,8),false,(521683/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(466207/1000000)⟩, ⟨areaIndex (1,2,3),true,(198963/500000)⟩, ⟨areaIndex (2,3,5),true,(350239/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[25, 91, 5],⟨areaIndex (1,2,3),true,(405943/1000000)⟩⟩, .regular ⟨.polynomial 38,[63, 26, 7],⟨areaIndex (1,4,7),false,(4473/10000)⟩⟩,
   .regular ⟨.polynomial 24,[64, 89, 5],⟨areaIndex (1,2,8),false,(102023/200000)⟩⟩, .regular ⟨.polynomial 25,[28, 5, 77],⟨areaIndex (1,2,8),true,(75269/200000)⟩⟩,
   .regular ⟨.polynomial 39,[91, 6, 73],⟨areaIndex (1,4,7),true,(312841/1000000)⟩⟩, .regular ⟨.polynomial 27,[81, 79, 6],⟨areaIndex (2,5,8),true,(81139/250000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (1,2,5),true,(405943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[72, 78, 11, 107, 23, 98, 2],⟨areaIndex (1,7,8),true,(128201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,4, true⟩,[70, 14, 3, 33, 70],⟨areaIndex (2,4,7),false,(306537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,4, true⟩,[71, 12, 96, 5, 71],⟨areaIndex (2,4,8),false,(306537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[72, 13, 97, 6, 3, 70],⟨areaIndex (2,5,8),false,(244607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[73, 14, 98, 7, 100, 91],⟨areaIndex (4,5,8),true,(169659/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(169659/1000000)⟩, ⟨areaIndex (2,5,8),false,(244607/500000)⟩, ⟨areaIndex (2,4,8),false,(306537/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(306537/1000000)⟩, ⟨areaIndex (1,7,8),true,(128201/1000000)⟩, ⟨areaIndex (1,2,5),true,(405943/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(81139/250000)⟩, ⟨areaIndex (1,4,7),true,(312841/1000000)⟩, ⟨areaIndex (1,2,8),true,(75269/200000)⟩,
   ⟨areaIndex (1,2,8),false,(102023/200000)⟩, ⟨areaIndex (1,4,7),false,(4473/10000)⟩, ⟨areaIndex (1,2,3),true,(405943/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[9, 86, 4, 37, 107, 15],⟨areaIndex (2,4,7),true,(179529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[10, 87, 5, 38, 6, 2],⟨areaIndex (2,5,7),false,(203069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,4, false⟩,[12, 83, 6, 101, 12],⟨areaIndex (1,4,8),false,(226099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[13, 84, 7, 102, 110, 2],⟨areaIndex (2,4,8),true,(181619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[14, 85, 8, 103, 9, 76, 2],⟨areaIndex (2,5,8),false,(118203/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[77, 5, 11, 1, 77],⟨areaIndex (4,5,8),false,(187701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[1, 19, 92, 94, 80, 107, 3],⟨areaIndex (1,4,7),false,(438743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 20, 93, 95, 30, 31],⟨areaIndex (2,3,7),true,(89509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[3, 21, 94, 96, 80, 2],⟨areaIndex (4,5,7),false,(608613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 22, 90, 9, 104, 32, 1],⟨areaIndex (2,3,8),true,(3504/15625)⟩⟩,
   .regular ⟨.polynomial 32,[96, 22],⟨areaIndex (2,3,5),true,(140497/200000)⟩⟩, .regular ⟨.polynomial 2,[85, 110, 7],⟨areaIndex (1,2,8),false,(501263/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(501263/1000000)⟩, ⟨areaIndex (2,3,5),true,(140497/200000)⟩, ⟨areaIndex (2,3,8),true,(3504/15625)⟩,
   ⟨areaIndex (4,5,7),false,(608613/1000000)⟩, ⟨areaIndex (2,3,7),true,(89509/500000)⟩, ⟨areaIndex (1,4,7),false,(438743/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(187701/500000)⟩, ⟨areaIndex (2,5,8),false,(118203/250000)⟩, ⟨areaIndex (2,4,8),true,(181619/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(226099/1000000)⟩, ⟨areaIndex (2,5,7),false,(203069/1000000)⟩, ⟨areaIndex (2,4,7),true,(179529/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[111, 16, 93],⟨areaIndex (1,4,7),true,(314201/1000000)⟩⟩, .regular ⟨.polynomial 7,[120, 99, 50, 9, 1],⟨areaIndex (2,4,7),true,(185463/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 100, 4, 102, 9],⟨areaIndex (2,3,7),true,(36457/200000)⟩⟩, .regular ⟨.polynomial 11,[116, 11, 114, 107, 89],⟨areaIndex (4,5,8),true,(17409/100000)⟩⟩,
   .regular ⟨.polynomial 12,[123, 97, 115, 2, 9],⟨areaIndex (2,4,8),true,(186419/1000000)⟩⟩, .regular ⟨.polynomial 36,[54, 98, 4, 103, 20],⟨areaIndex (1,7,8),true,(71403/500000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 99, 104, 2, 20],⟨areaIndex (5,7,8),true,(151283/1000000)⟩⟩, .regular ⟨.polynomial 23,[56, 122, 4],⟨areaIndex (1,2,3),true,(431789/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[94, 57, 6],⟨areaIndex (1,4,7),false,(86783/200000)⟩⟩, .regular ⟨.polynomial 24,[95, 120, 4],⟨areaIndex (1,2,8),false,(496463/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 4, 108],⟨areaIndex (1,2,8),true,(39231/100000)⟩⟩, .regular ⟨.polynomial 39,[122, 5, 104],⟨areaIndex (1,4,7),true,(164403/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(164403/500000)⟩, ⟨areaIndex (1,2,8),true,(39231/100000)⟩, ⟨areaIndex (1,2,8),false,(496463/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(86783/200000)⟩, ⟨areaIndex (1,2,3),true,(431789/1000000)⟩, ⟨areaIndex (5,7,8),true,(151283/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(71403/500000)⟩, ⟨areaIndex (2,4,8),true,(186419/1000000)⟩, ⟨areaIndex (4,5,8),true,(17409/100000)⟩,
   ⟨areaIndex (2,3,7),true,(36457/200000)⟩, ⟨areaIndex (2,4,7),true,(185463/1000000)⟩, ⟨areaIndex (1,4,7),true,(314201/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[4],⟨areaIndex (1,2,5),true,(431789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,4, false⟩,[99, 8, 124, 2, 99],⟨areaIndex (1,4,8),false,(197153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[100, 9, 125, 3, 1, 98],⟨areaIndex (2,5,8),false,(9207/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[5, 113, 9, 64, 2, 0],⟨areaIndex (2,5,7),false,(40203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[7, 109, 10, 127, 3, 100, 0],⟨areaIndex (2,5,8),false,(445607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[0, 10, 115, 117, 4, 6],⟨areaIndex (1,2,7),true,(21499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[1, 11, 116, 118, 104, 131, 4],⟨areaIndex (1,4,7),false,(412119/1000000)⟩⟩, .regular ⟨.polynomial 1,[105, 1, 7],⟨areaIndex (2,4,7),false,(68771/250000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 14, 118],⟨areaIndex (1,2,8),true,(203899/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 132, 114],⟨areaIndex (1,7,8),false,(226119/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 120, 1, 122, 5],⟨areaIndex (1,2,7),true,(7009/40000)⟩⟩, .regular ⟨.polynomial 36,[0, 116, 11, 121, 3],⟨areaIndex (1,7,8),true,(85201/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(85201/500000)⟩, ⟨areaIndex (1,2,7),true,(7009/40000)⟩, ⟨areaIndex (1,7,8),false,(226119/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(203899/500000)⟩, ⟨areaIndex (2,4,7),false,(68771/250000)⟩, ⟨areaIndex (1,4,7),false,(412119/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(21499/125000)⟩, ⟨areaIndex (2,5,8),false,(445607/1000000)⟩, ⟨areaIndex (2,5,7),false,(40203/250000)⟩,
   ⟨areaIndex (2,5,8),false,(9207/20000)⟩, ⟨areaIndex (1,4,8),false,(197153/1000000)⟩, ⟨areaIndex (1,2,5),true,(431789/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[3, 117, 135, 122, 2],⟨areaIndex (2,4,8),true,(51493/250000)⟩⟩, .regular ⟨.polynomial 24,[111, 136, 0],⟨areaIndex (1,2,8),false,(47691/100000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 2, 124],⟨areaIndex (1,2,8),true,(438627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,4, true⟩,[113, 2, 138, 0, 113],⟨areaIndex (2,4,8),false,(48851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[2, 126, 4, 5, 139, 0],⟨areaIndex (4,7,8),false,(17749/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(17749/200000)⟩, ⟨areaIndex (2,4,8),false,(48851/200000)⟩, ⟨areaIndex (1,2,8),true,(438627/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(47691/100000)⟩, ⟨areaIndex (2,4,8),true,(51493/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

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
  exact false_of_endpoints (l := 122) (u := 0)
    (index := areaIndex (4,7,8)) (low := (93/1000))
    (high := (17749/200000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmmStage0
