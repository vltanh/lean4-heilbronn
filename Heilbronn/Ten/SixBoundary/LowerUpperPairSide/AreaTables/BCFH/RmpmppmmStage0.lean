module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(716239/1000000)), ((21139/200000),(570427/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((141819/1000000),(371153/500000)), ((119863/1000000),(41059/62500)), ((55537/500000),(149869/200000)), ((35959/100000),(896671/1000000)), ((71/100),(1)), ((119863/1000000),(8679/12500))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119993903/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 2 4 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 1 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 8 0 4 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (4,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 40, 20],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 38, 11],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 42, 11],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 31, 15],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 27, 22],⟨areaIndex (3,5,7),false,(12093/15625)⟩⟩, .regular ⟨.polynomial 5,[53, 42, 51, 46, 9],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 27, 53, 40, 12],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 26, 55, 38, 10],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 24, 2, 28, 7],⟨areaIndex (2,4,7),true,(21307/200000)⟩⟩, .regular ⟨.polynomial 9,[57, 20, 49, 0, 7],⟨areaIndex (2,4,8),true,(21451/200000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 29, 49, 1, 16],⟨areaIndex (4,7,9),true,(113299/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 0, 50, 22, 9],⟨areaIndex (4,8,9),true,(108161/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(108161/1000000)⟩, ⟨areaIndex (4,7,9),true,(113299/1000000)⟩, ⟨areaIndex (2,4,8),true,(21451/200000)⟩,
   ⟨areaIndex (2,4,7),true,(21307/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (3,5,7),false,(12093/15625)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 36, 57, 5, 14],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩, .regular ⟨.polynomial 13,[6, 25, 43, 30, 14],⟨areaIndex (1,5,8),true,(3307/15625)⟩⟩,
   .regular ⟨.polynomial 14,[6, 27, 53, 36, 19],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 15,[26, 7, 31, 54, 5, 52, 12],⟨areaIndex (2,4,7),true,(11999/100000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 32, 28, 49, 44, 34, 12],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 17,[58, 32, 54, 7, 56, 33, 16],⟨areaIndex (4,7,9),true,(9027/62500)⟩⟩,
   .regular ⟨.polynomial 18,[2, 30, 29, 42, 34, 32, 13],⟨areaIndex (2,4,8),true,(54493/500000)⟩⟩, .regular ⟨.polynomial 19,[44, 27, 33, 35, 43, 30, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 20,[26, 60, 1],⟨areaIndex (0,2,8),false,(679591/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 59, 37],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 59, 4],⟨areaIndex (0,4,7),false,(128541/200000)⟩⟩, .regular ⟨.polynomial 23,[52, 49, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (0,4,7),false,(128541/200000)⟩, ⟨areaIndex (0,2,8),true,(72203/250000)⟩,
   ⟨areaIndex (0,2,8),false,(679591/1000000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,4,8),true,(54493/500000)⟩,
   ⟨areaIndex (4,7,9),true,(9027/62500)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (2,4,7),true,(11999/100000)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (1,5,8),true,(3307/15625)⟩, ⟨areaIndex (0,2,5),true,(11763/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[36, 4, 32],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[47],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[33, 8, 67, 5, 69, 49, 40],⟨areaIndex (3,8,9),true,(57997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 44, 66, 22, 70, 50, 0],⟨areaIndex (3,7,9),true,(30483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 45, 67, 23, 68, 14, 17],⟨areaIndex (4,7,9),true,(177639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[7, 41, 68, 70, 78, 14],⟨areaIndex (2,4,8),true,(23557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[8, 42, 69, 71, 70, 1],⟨areaIndex (4,8,9),true,(63063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[36, 2, 69, 73, 80, 24],⟨areaIndex (0,2,7),true,(51617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[37, 3, 70, 74, 37],⟨areaIndex (0,4,7),false,(304749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[38, 2, 70, 74, 38],⟨areaIndex (0,8,9),false,(661011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 42, 72, 73, 85, 67, 66],⟨areaIndex (1,2,7),true,(119169/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(119169/1000000)⟩, ⟨areaIndex (0,8,9),false,(661011/1000000)⟩, ⟨areaIndex (0,4,7),false,(304749/500000)⟩,
   ⟨areaIndex (0,2,7),true,(51617/500000)⟩, ⟨areaIndex (4,8,9),true,(63063/500000)⟩, ⟨areaIndex (2,4,8),true,(23557/200000)⟩,
   ⟨areaIndex (4,7,9),true,(177639/1000000)⟩, ⟨areaIndex (3,7,9),true,(30483/250000)⟩, ⟨areaIndex (3,8,9),true,(57997/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[38, 48, 22, 12, 38],⟨areaIndex (1,5,8),false,(76957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[39, 49, 23, 13, 72, 61],⟨areaIndex (2,3,8),true,(41209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[40, 50, 24, 14, 31, 12],⟨areaIndex (2,5,8),false,(554303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 14, 57, 22, 13],⟨areaIndex (3,5,7),false,(653627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[14, 52, 57, 2, 75, 42],⟨areaIndex (1,3,8),false,(574523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 53, 58, 3, 15],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 54, 59, 4, 63, 56],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 51, 59, 61, 64, 12],⟨areaIndex (2,4,7),true,(136199/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[60, 24],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩, .regular ⟨.polynomial 28,[12, 83, 61],⟨areaIndex (0,2,8),true,(144617/500000)⟩⟩,
   .regular ⟨.polynomial 29,[90, 83, 17],⟨areaIndex (0,3,9),true,(76983/250000)⟩⟩, .regular ⟨.polynomial 30,[11, 74, 3],⟨areaIndex (1,2,4),true,(21773/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(21773/62500)⟩, ⟨areaIndex (0,3,9),true,(76983/250000)⟩, ⟨areaIndex (0,2,8),true,(144617/500000)⟩,
   ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (2,4,7),true,(136199/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(574523/1000000)⟩, ⟨areaIndex (3,5,7),false,(653627/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(554303/1000000)⟩, ⟨areaIndex (2,3,8),true,(41209/200000)⟩, ⟨areaIndex (1,5,8),false,(76957/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[12, 74, 64],⟨areaIndex (1,2,8),true,(305169/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 60, 57],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[100, 71, 37, 2, 56],⟨areaIndex (1,2,5),true,(55199/500000)⟩⟩, .regular ⟨.polynomial 7,[101, 36, 99, 82, 54],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[92, 22, 91, 63, 18],⟨areaIndex (4,8,9),true,(66499/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 65, 83, 70, 27],⟨areaIndex (1,5,8),true,(224799/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 67, 93, 76, 59],⟨areaIndex (2,4,9),true,(93143/1000000)⟩⟩, .regular ⟨.polynomial 16,[85, 71, 67, 19, 31, 73, 18],⟨areaIndex (2,3,7),true,(165361/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 68, 67, 11, 72, 70, 16],⟨areaIndex (2,4,8),true,(131549/1000000)⟩⟩, .regular ⟨.polynomial 19,[82, 65, 71, 73, 12, 68, 57],⟨areaIndex (3,7,8),true,(95659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 98, 1],⟨areaIndex (0,2,8),false,(164257/250000)⟩⟩, .regular ⟨.polynomial 23,[88, 85, 1],⟨areaIndex (1,3,8),true,(281659/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(281659/1000000)⟩, ⟨areaIndex (0,2,8),false,(164257/250000)⟩, ⟨areaIndex (3,7,8),true,(95659/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(131549/1000000)⟩, ⟨areaIndex (2,3,7),true,(165361/1000000)⟩, ⟨areaIndex (2,4,9),true,(93143/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(224799/1000000)⟩, ⟨areaIndex (4,8,9),true,(66499/500000)⟩, ⟨areaIndex (0,2,9),true,(94349/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(55199/500000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩, ⟨areaIndex (1,2,8),true,(305169/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[34, 4, 78],⟨areaIndex (3,5,7),false,(648639/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [12, 22] ⟨areaIndex (1,2,5),true,(17477/125000)⟩,
   .support 35 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 21] ⟨areaIndex (1,2,3),true,(16723/125000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[69, 6, 103, 17, 11, 67],⟨areaIndex (0,8,9),false,(323001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[70, 7, 104, 18, 17, 86, 77],⟨areaIndex (3,8,9),true,(7817/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 81, 103, 32, 18, 87, 0],⟨areaIndex (3,7,9),true,(64231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 82, 104, 33, 105, 11, 13],⟨areaIndex (4,7,9),true,(92227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[33, 78, 105, 107, 20, 80, 1],⟨areaIndex (3,8,9),true,(65603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[72, 1, 105, 109, 116, 16],⟨areaIndex (0,2,7),true,(2581/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[73, 2, 106, 110, 73],⟨areaIndex (0,4,7),false,(602683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 77, 107, 108, 120, 21, 101],⟨areaIndex (1,2,7),true,(15443/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[73, 83, 17, 11, 73],⟨areaIndex (1,5,8),false,(76939/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(76939/125000)⟩, ⟨areaIndex (1,2,7),true,(15443/125000)⟩, ⟨areaIndex (0,4,7),false,(602683/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2581/25000)⟩, ⟨areaIndex (3,8,9),true,(65603/500000)⟩, ⟨areaIndex (4,7,9),true,(92227/500000)⟩,
   ⟨areaIndex (3,7,9),true,(64231/500000)⟩, ⟨areaIndex (3,8,9),true,(7817/62500)⟩, ⟨areaIndex (0,8,9),false,(323001/500000)⟩,
   ⟨areaIndex (1,2,3),true,(16723/125000)⟩, ⟨areaIndex (1,2,5),true,(17477/125000)⟩, ⟨areaIndex (3,5,7),false,(648639/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[74, 84, 18, 12, 9, 27],⟨areaIndex (2,3,8),true,(42073/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[75, 85, 19, 13, 11, 47],⟨areaIndex (2,5,8),false,(550679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[48, 86, 91, 1, 11, 76],⟨areaIndex (1,3,8),false,(570341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[49, 87, 92, 2, 13, 105],⟨areaIndex (1,5,8),true,(45563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 84, 92, 94, 97, 19],⟨areaIndex (2,4,7),true,(6971/50000)⟩⟩, .regular ⟨.polynomial 27,[93, 19],⟨areaIndex (2,3,5),true,(695509/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 116, 94],⟨areaIndex (0,2,8),true,(7231/25000)⟩⟩, .regular ⟨.polynomial 29,[123, 116, 13],⟨areaIndex (0,3,9),true,(157231/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 106, 96],⟨areaIndex (1,2,8),true,(38693/125000)⟩⟩, .regular ⟨.polynomial 11,[121, 14, 120, 92, 11],⟨areaIndex (4,8,9),true,(67777/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 94, 125, 99, 40],⟨areaIndex (0,5,8),true,(49389/500000)⟩⟩, .regular ⟨.polynomial 16,[113, 99, 95, 12, 23, 101, 11],⟨areaIndex (2,3,7),true,(83041/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(83041/500000)⟩, ⟨areaIndex (0,5,8),true,(49389/500000)⟩, ⟨areaIndex (4,8,9),true,(67777/500000)⟩,
   ⟨areaIndex (1,2,8),true,(38693/125000)⟩, ⟨areaIndex (0,3,9),true,(157231/500000)⟩, ⟨areaIndex (0,2,8),true,(7231/25000)⟩,
   ⟨areaIndex (2,3,5),true,(695509/1000000)⟩, ⟨areaIndex (2,4,7),true,(6971/50000)⟩, ⟨areaIndex (1,5,8),true,(45563/200000)⟩,
   ⟨areaIndex (1,3,8),false,(570341/1000000)⟩, ⟨areaIndex (2,5,8),false,(550679/1000000)⟩, ⟨areaIndex (2,3,8),true,(42073/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[7, 96, 95, 6, 100, 98, 23],⟨areaIndex (2,4,8),true,(133043/1000000)⟩⟩, .regular ⟨.polynomial 19,[110, 93, 99, 101, 7, 96, 85],⟨areaIndex (3,7,8),true,(47837/500000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 126, 1],⟨areaIndex (0,2,8),false,(327767/500000)⟩⟩, .regular ⟨.polynomial 37,[130, 4, 99],⟨areaIndex (0,3,5),true,(142389/500000)⟩⟩,
   .regular ⟨.polynomial 23,[117, 114, 2],⟨areaIndex (1,3,8),true,(140837/500000)⟩⟩, .regular ⟨.polynomial 33,[63, 5, 107],⟨areaIndex (3,5,7),false,(323959/500000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [9, 16] ⟨areaIndex (1,2,5),true,(142917/1000000)⟩, .support 35 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 16] ⟨areaIndex (1,2,3),true,(136967/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[98, 7, 132, 13, 40, 96],⟨areaIndex (0,8,9),false,(644511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 109, 131, 24, 13, 115, 25],⟨areaIndex (3,7,9),true,(26087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 110, 132, 25, 133, 39, 12],⟨areaIndex (4,7,9),true,(37013/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[25, 106, 133, 135, 15, 108, 1],⟨areaIndex (3,8,9),true,(2659/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(2659/20000)⟩, ⟨areaIndex (4,7,9),true,(37013/200000)⟩, ⟨areaIndex (3,7,9),true,(26087/200000)⟩,
   ⟨areaIndex (0,8,9),false,(644511/1000000)⟩, ⟨areaIndex (1,2,3),true,(136967/1000000)⟩, ⟨areaIndex (1,2,5),true,(142917/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(323959/500000)⟩, ⟨areaIndex (1,3,8),true,(140837/500000)⟩, ⟨areaIndex (0,3,5),true,(142389/500000)⟩,
   ⟨areaIndex (0,2,8),false,(327767/500000)⟩, ⟨areaIndex (3,7,8),true,(47837/500000)⟩, ⟨areaIndex (2,4,8),true,(133043/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[100, 1, 133, 137, 100],⟨areaIndex (0,4,7),false,(75259/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[4, 104, 134, 135, 147, 16, 128],⟨areaIndex (1,2,7),true,(62123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[100, 110, 22, 9, 100],⟨areaIndex (1,5,8),false,(615497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[101, 111, 23, 10, 7, 21],⟨areaIndex (2,3,8),true,(42143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[102, 112, 24, 11, 9, 74],⟨areaIndex (2,5,8),false,(275187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[75, 113, 118, 1, 9, 103],⟨areaIndex (1,3,8),false,(114003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[76, 114, 119, 2, 11, 132],⟨areaIndex (1,5,8),true,(228133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 111, 119, 121, 124, 18],⟨areaIndex (2,4,7),true,(559/4000)⟩⟩,
   .regular ⟨.polynomial 27,[120, 18],⟨areaIndex (2,3,5),true,(173881/250000)⟩⟩, .regular ⟨.polynomial 29,[149, 142, 11],⟨areaIndex (0,3,9),true,(63287/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 132, 122],⟨areaIndex (1,2,8),true,(155123/500000)⟩⟩, .regular ⟨.polynomial 11,[147, 12, 146, 118, 10],⟨areaIndex (4,8,9),true,(67893/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(67893/500000)⟩, ⟨areaIndex (1,2,8),true,(155123/500000)⟩, ⟨areaIndex (0,3,9),true,(63287/200000)⟩,
   ⟨areaIndex (2,3,5),true,(173881/250000)⟩, ⟨areaIndex (2,4,7),true,(559/4000)⟩, ⟨areaIndex (1,5,8),true,(228133/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(114003/200000)⟩, ⟨areaIndex (2,5,8),false,(275187/500000)⟩, ⟨areaIndex (2,3,8),true,(42143/200000)⟩,
   ⟨areaIndex (1,5,8),false,(615497/1000000)⟩, ⟨areaIndex (1,2,7),true,(62123/500000)⟩, ⟨areaIndex (0,4,7),false,(75259/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[138, 124, 120, 10, 19, 126, 9],⟨areaIndex (2,3,7),true,(33239/200000)⟩⟩, .regular ⟨.polynomial 18,[5, 121, 120, 4, 125, 123, 19],⟨areaIndex (2,4,8),true,(133241/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[135, 118, 124, 126, 5, 121, 110],⟨areaIndex (3,7,8),true,(23919/250000)⟩⟩, .regular ⟨.polynomial 20,[117, 151, 1],⟨areaIndex (0,2,8),false,(81917/125000)⟩⟩,
   .regular ⟨.polynomial 23,[141, 138, 1],⟨areaIndex (1,3,8),true,(70419/250000)⟩⟩, .regular ⟨.polynomial 33,[87, 4, 131],⟨areaIndex (3,5,7),false,(129561/200000)⟩⟩,
   .regular ⟨.polynomial 24,[126, 3, 122],⟨areaIndex (3,5,7),true,(70419/250000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 14] ⟨areaIndex (1,2,5),true,(143333/1000000)⟩,
   .support 35 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 14] ⟨areaIndex (1,2,3),true,(137377/1000000)⟩, .regular ⟨.polynomial 25,[12],⟨areaIndex (3,4,5),false,(76119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[124, 8, 158, 39, 66, 122],⟨areaIndex (0,8,9),false,(644313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 135, 157, 50, 13, 141, 23],⟨areaIndex (3,7,9),true,(131001/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(131001/1000000)⟩, ⟨areaIndex (0,8,9),false,(644313/1000000)⟩, ⟨areaIndex (3,4,5),false,(76119/250000)⟩,
   ⟨areaIndex (1,2,3),true,(137377/1000000)⟩, ⟨areaIndex (1,2,5),true,(143333/1000000)⟩, ⟨areaIndex (3,5,7),true,(70419/250000)⟩,
   ⟨areaIndex (3,5,7),false,(129561/200000)⟩, ⟨areaIndex (1,3,8),true,(70419/250000)⟩, ⟨areaIndex (0,2,8),false,(81917/125000)⟩,
   ⟨areaIndex (3,7,8),true,(23919/250000)⟩, ⟨areaIndex (2,4,8),true,(133241/1000000)⟩, ⟨areaIndex (2,3,7),true,(33239/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 136, 158, 51, 159, 65, 12],⟨areaIndex (4,7,9),true,(185129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[24, 132, 159, 161, 15, 134, 1],⟨areaIndex (3,8,9),true,(133383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[126, 1, 159, 163, 126],⟨areaIndex (0,4,7),false,(75251/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[4, 130, 160, 161, 173, 16, 154],⟨areaIndex (1,2,7),true,(124357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[126, 136, 21, 11, 126],⟨areaIndex (1,5,8),false,(123099/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[127, 137, 22, 12, 8, 20],⟨areaIndex (2,3,8),true,(5269/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[128, 138, 23, 13, 10, 100],⟨areaIndex (2,5,8),false,(550333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[101, 139, 144, 1, 10, 129],⟨areaIndex (1,3,8),false,(569973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[102, 140, 145, 2, 12, 158],⟨areaIndex (1,5,8),true,(14261/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[129, 79, 147, 25, 102, 11],⟨areaIndex (3,4,7),false,(136739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 138, 146, 148, 151, 20],⟨areaIndex (2,4,7),true,(69897/500000)⟩⟩, .regular ⟨.polynomial 27,[147, 20],⟨areaIndex (2,3,5),true,(347763/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(347763/500000)⟩, ⟨areaIndex (2,4,7),true,(69897/500000)⟩, ⟨areaIndex (3,4,7),false,(136739/500000)⟩,
   ⟨areaIndex (1,5,8),true,(14261/62500)⟩, ⟨areaIndex (1,3,8),false,(569973/1000000)⟩, ⟨areaIndex (2,5,8),false,(550333/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5269/25000)⟩, ⟨areaIndex (1,5,8),false,(123099/200000)⟩, ⟨areaIndex (1,2,7),true,(124357/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(75251/125000)⟩, ⟨areaIndex (3,8,9),true,(133383/1000000)⟩, ⟨areaIndex (4,7,9),true,(185129/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[176, 169, 12],⟨areaIndex (0,3,9),true,(317001/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 159, 149],⟨areaIndex (1,2,8),true,(310357/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[174, 13, 173, 145, 11],⟨areaIndex (4,8,9),true,(13581/100000)⟩⟩, .regular ⟨.polynomial 38,[164, 85, 162, 20, 5],⟨areaIndex (1,5,7),true,(96483/500000)⟩⟩,
   .regular ⟨.polynomial 16,[166, 152, 148, 12, 23, 154, 11],⟨areaIndex (2,3,7),true,(41553/250000)⟩⟩, .regular ⟨.polynomial 18,[6, 149, 148, 5, 153, 151, 23],⟨areaIndex (2,4,8),true,(133271/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[144, 178, 0],⟨areaIndex (0,2,8),false,(327653/500000)⟩⟩, .regular ⟨.polynomial 33,[113, 2, 157],⟨areaIndex (3,5,7),false,(161947/250000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [6, 13] ⟨areaIndex (1,2,5),true,(143397/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[147, 3, 181, 62, 89, 145],⟨areaIndex (0,8,9),false,(644283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 158, 180, 73, 9, 164, 20],⟨areaIndex (3,7,9),true,(131151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 159, 181, 74, 182, 88, 8],⟨areaIndex (4,7,9),true,(185137/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(185137/1000000)⟩, ⟨areaIndex (3,7,9),true,(131151/1000000)⟩, ⟨areaIndex (0,8,9),false,(644283/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(143397/1000000)⟩, ⟨areaIndex (3,5,7),false,(161947/250000)⟩, ⟨areaIndex (0,2,8),false,(327653/500000)⟩,
   ⟨areaIndex (2,4,8),true,(133271/1000000)⟩, ⟨areaIndex (2,3,7),true,(41553/250000)⟩, ⟨areaIndex (1,5,7),true,(96483/500000)⟩,
   ⟨areaIndex (4,8,9),true,(13581/100000)⟩, ⟨areaIndex (1,2,8),true,(310357/1000000)⟩, ⟨areaIndex (0,3,9),true,(317001/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[21, 155, 182, 184, 11, 157, 1],⟨areaIndex (3,8,9),true,(66749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[149, 1, 182, 186, 149],⟨areaIndex (0,4,7),false,(301/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[4, 153, 183, 184, 196, 12, 177],⟨areaIndex (1,2,7),true,(62187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[149, 159, 18, 34, 6, 121],⟨areaIndex (2,5,8),false,(550327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[20, 37, 174, 177, 197, 60, 65],⟨areaIndex (0,5,7),true,(62617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 157, 165, 167, 170, 11],⟨areaIndex (2,4,7),true,(699/5000)⟩⟩,
   .regular ⟨.polynomial 29,[194, 187, 7],⟨areaIndex (0,3,9),true,(317151/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 177, 167],⟨areaIndex (1,2,8),true,(155187/500000)⟩⟩,
   .regular ⟨.polynomial 11,[192, 8, 191, 163, 6],⟨areaIndex (4,8,9),true,(135813/1000000)⟩⟩, .regular ⟨.polynomial 16,[183, 169, 165, 6, 40, 171, 28],⟨areaIndex (2,3,7),true,(33243/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 166, 165, 22, 170, 168, 14],⟨areaIndex (2,4,8),true,(5331/40000)⟩⟩, .regular ⟨.polynomial 20,[161, 195, 0],⟨areaIndex (0,2,8),false,(327651/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(327651/500000)⟩, ⟨areaIndex (2,4,8),true,(5331/40000)⟩, ⟨areaIndex (2,3,7),true,(33243/200000)⟩,
   ⟨areaIndex (4,8,9),true,(135813/1000000)⟩, ⟨areaIndex (1,2,8),true,(155187/500000)⟩, ⟨areaIndex (0,3,9),true,(317151/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(699/5000)⟩, ⟨areaIndex (0,5,7),true,(62617/500000)⟩, ⟨areaIndex (2,5,8),false,(550327/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62187/500000)⟩, ⟨areaIndex (0,4,7),false,(301/500)⟩, ⟨areaIndex (3,8,9),true,(66749/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[130, 2, 174],⟨areaIndex (3,5,7),false,(129557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[163, 2, 197, 78, 105, 161],⟨areaIndex (0,8,9),false,(644279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 174, 196, 89, 7, 180, 13],⟨areaIndex (3,7,9),true,(131191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[3, 175, 197, 90, 198, 104, 6],⟨areaIndex (4,7,9),true,(92569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[14, 171, 198, 200, 9, 173, 1],⟨areaIndex (3,8,9),true,(133527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[165, 1, 198, 202, 165],⟨areaIndex (0,4,7),false,(601999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[4, 169, 199, 200, 212, 10, 193],⟨areaIndex (1,2,7),true,(124377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 171, 179, 181, 184, 8],⟨areaIndex (2,4,7),true,(139801/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[208, 201, 5],⟨areaIndex (0,3,9),true,(317191/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 192, 1],⟨areaIndex (1,2,4),true,(178589/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 192, 182],⟨areaIndex (1,2,8),true,(310377/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 179, 178, 35, 183, 181, 10],⟨areaIndex (2,4,8),true,(33319/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(33319/250000)⟩, ⟨areaIndex (1,2,8),true,(310377/1000000)⟩, ⟨areaIndex (1,2,4),true,(178589/500000)⟩,
   ⟨areaIndex (0,3,9),true,(317191/1000000)⟩, ⟨areaIndex (2,4,7),true,(139801/1000000)⟩, ⟨areaIndex (1,2,7),true,(124377/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(601999/1000000)⟩, ⟨areaIndex (3,8,9),true,(133527/1000000)⟩, ⟨areaIndex (4,7,9),true,(92569/500000)⟩,
   ⟨areaIndex (3,7,9),true,(131191/1000000)⟩, ⟨areaIndex (0,8,9),false,(644279/1000000)⟩, ⟨areaIndex (3,5,7),false,(129557/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[174, 208, 0],⟨areaIndex (0,2,8),false,(655301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[0, 185, 207, 100, 4, 191, 8],⟨areaIndex (3,7,9),true,(131201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[8, 181, 208, 210, 5, 183, 0],⟨areaIndex (3,8,9),true,(26707/200000)⟩⟩, .regular ⟨.polynomial 29,[215, 208, 1],⟨areaIndex (0,3,9),true,(317201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 188, 210, 103, 0, 194, 1],⟨areaIndex (3,7,9),true,(32801/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[11, 184, 211, 213, 1, 186, 0],⟨areaIndex (3,8,9),true,(133537/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[218, 211, 1],⟨areaIndex (0,3,9),true,(79301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 191, 213, 106, 0, 197, 1],⟨areaIndex (3,7,9),true,(26241/200000)⟩⟩,
   .regular ⟨.polynomial 29,[220, 213, 0],⟨areaIndex (0,3,9),true,(63441/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(63441/200000)⟩, ⟨areaIndex (3,7,9),true,(26241/200000)⟩, ⟨areaIndex (0,3,9),true,(79301/250000)⟩,
   ⟨areaIndex (3,8,9),true,(133537/1000000)⟩, ⟨areaIndex (3,7,9),true,(32801/250000)⟩, ⟨areaIndex (0,3,9),true,(317201/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(26707/200000)⟩, ⟨areaIndex (3,7,9),true,(131201/1000000)⟩, ⟨areaIndex (0,2,8),false,(655301/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(142389/500000)⟩, ⟨areaIndex (0,3,9),true,(63441/200000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,7),true,(62617/500000)⟩, ⟨areaIndex (0,5,8),true,(49389/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(178589/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(124377/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310377/1000000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(96483/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(139801/1000000)⟩, ⟨areaIndex (2,4,8),true,(33319/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmStage0
