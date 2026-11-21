module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmpStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(15865695297/20000000000)⟩,
   ⟨areaIndex (0,1,2),false,(277858473899/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(2947199/20000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (15865695297/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (277858473899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (2947199/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 1 2 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 2 4 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 7 2 4 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 1 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 0 1 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 7 0 1 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 9 0 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,2,4)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 7 1 2 3 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 7 0 2 3 4

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 7 0 3 4 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 7 1 3 5 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 2 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,1,2,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 7 0 1 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,2,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,3,5) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,2,5,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,4,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,2,4,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 8 0 1 2 4

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,2,4,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 24],⟨areaIndex (0,7,8),false,(38687/200000)⟩⟩, .regular ⟨.polynomial 1,[9, 39, 26],⟨areaIndex (0,1,8),false,(84257/200000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 51, 40],⟨areaIndex (1,4,8),false,(121457/200000)⟩⟩, .regular ⟨.polynomial 2,[10, 49, 41],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 11, 56, 42, 55],⟨areaIndex (0,2,8),false,(52269/100000)⟩⟩, .regular ⟨.polynomial 4,[57, 42, 56, 50, 12],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 40, 0, 44, 10],⟨areaIndex (0,1,8),true,(235467/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 11, 1, 45, 58],⟨areaIndex (0,8,9),false,(16083/31250)⟩⟩,
   .regular ⟨.polynomial 6,[56, 43, 53, 47, 12],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[60, 33, 2, 35, 6],⟨areaIndex (0,1,7),true,(142339/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 29, 58, 42, 13],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 8,[63, 30, 59, 43, 17],⟨areaIndex (1,2,4),true,(52731/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(52731/500000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,1,7),true,(142339/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,8,9),false,(16083/31250)⟩, ⟨areaIndex (0,1,8),true,(235467/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(146423/1000000)⟩, ⟨areaIndex (0,2,8),false,(52269/100000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(121457/200000)⟩, ⟨areaIndex (0,1,8),false,(84257/200000)⟩, ⟨areaIndex (0,7,8),false,(38687/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 9,[64, 29, 59, 45, 7],⟨areaIndex (1,2,5),true,(49641/500000)⟩⟩, .regular ⟨.polynomial 10,[61, 38, 51, 1, 21],⟨areaIndex (2,4,8),true,(51289/200000)⟩⟩,
   .regular ⟨.polynomial 11,[54, 39, 52, 41, 22],⟨areaIndex (4,5,8),true,(28517/250000)⟩⟩, .regular ⟨.polynomial 12,[65, 37, 59, 2, 17],⟨areaIndex (0,2,5),true,(93157/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 32, 7, 40, 15],⟨areaIndex (1,2,7),true,(14733/125000)⟩⟩, .regular ⟨.polynomial 14,[59, 42, 55, 46, 15],⟨areaIndex (3,4,8),true,(6159/50000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 32, 55, 39, 23],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 57, 36, 70, 52, 59, 26],⟨areaIndex (1,5,8),true,(259541/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 9, 36, 57, 6, 55, 12],⟨areaIndex (2,4,7),true,(94397/500000)⟩⟩, .regular ⟨.polynomial 18,[41, 45, 6, 4, 38, 47, 17],⟨areaIndex (1,5,7),true,(5099/25000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 22, 47, 6, 60, 9, 73],⟨areaIndex (2,5,8),false,(484397/1000000)⟩⟩, .regular ⟨.polynomial 19,[74, 40, 48, 7, 61, 10, 23],⟨areaIndex (0,1,8),true,(259591/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(259591/1000000)⟩, ⟨areaIndex (2,5,8),false,(484397/1000000)⟩, ⟨areaIndex (1,5,7),true,(5099/25000)⟩,
   ⟨areaIndex (2,4,7),true,(94397/500000)⟩, ⟨areaIndex (1,5,8),true,(259541/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6159/50000)⟩, ⟨areaIndex (1,2,7),true,(14733/125000)⟩, ⟨areaIndex (0,2,5),true,(93157/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(28517/250000)⟩, ⟨areaIndex (2,4,8),true,(51289/200000)⟩, ⟨areaIndex (1,2,5),true,(49641/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[75, 42, 64, 7, 74, 3, 25],⟨areaIndex (0,2,7),true,(52781/500000)⟩⟩, .regular ⟨.polynomial 21,[76, 41, 50, 0, 63, 8, 23],⟨areaIndex (2,4,7),true,(24913/100000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 67, 65, 47, 1, 40, 33],⟨areaIndex (3,7,9),true,(29853/250000)⟩⟩, .regular ⟨.polynomial 23,[50, 38, 42, 43, 49, 39, 27],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 24,[37, 79, 35],⟨areaIndex (1,2,4),false,(371647/500000)⟩⟩, .regular ⟨.polynomial 25,[37, 5, 67],⟨areaIndex (1,4,8),false,(220347/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 66, 46],⟨areaIndex (0,2,8),true,(145781/500000)⟩⟩, .regular ⟨.polynomial 27,[73, 69, 13],⟨areaIndex (0,3,4),true,(15459/50000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 67, 5],⟨areaIndex (0,3,9),true,(76353/250000)⟩⟩, .regular ⟨.polynomial 29,[16, 57, 49],⟨areaIndex (1,2,8),true,(37983/125000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 14, 47],⟨areaIndex (1,3,8),false,(63763/100000)⟩⟩, .regular ⟨.polynomial 31,[20, 47, 46],⟨areaIndex (4,5,7),true,(75017/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(75017/250000)⟩, ⟨areaIndex (1,3,8),false,(63763/100000)⟩, ⟨areaIndex (1,2,8),true,(37983/125000)⟩,
   ⟨areaIndex (0,3,9),true,(76353/250000)⟩, ⟨areaIndex (0,3,4),true,(15459/50000)⟩, ⟨areaIndex (0,2,8),true,(145781/500000)⟩,
   ⟨areaIndex (1,4,8),false,(220347/500000)⟩, ⟨areaIndex (1,2,4),false,(371647/500000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (3,7,9),true,(29853/250000)⟩, ⟨areaIndex (2,4,7),true,(24913/100000)⟩, ⟨areaIndex (0,2,7),true,(52781/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 13] ⟨areaIndex (1,2,5),true,(79991/500000)⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [3, 7] ⟨areaIndex (1,2,4),true,(172963/1000000)⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 3] ⟨areaIndex (1,2,3),true,(114467/1000000)⟩, .regular ⟨.polynomial 35,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 35,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[61],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[50, 67, 80, 18, 94, 49],⟨areaIndex (0,2,8),false,(457271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[51, 68, 81, 19, 37, 47],⟨areaIndex (0,8,9),false,(112561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[52, 69, 82, 20, 53, 15],⟨areaIndex (1,2,8),false,(73773/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[53, 70, 83, 21, 95, 46],⟨areaIndex (1,5,8),false,(217733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[54, 71, 84, 22, 94, 8],⟨areaIndex (2,4,8),true,(132179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[55, 72, 85, 23, 31, 10, 47],⟨areaIndex (2,5,8),false,(83331/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(83331/200000)⟩, ⟨areaIndex (2,4,8),true,(132179/500000)⟩, ⟨areaIndex (1,5,8),false,(217733/500000)⟩,
   ⟨areaIndex (1,2,8),false,(73773/125000)⟩, ⟨areaIndex (0,8,9),false,(112561/250000)⟩, ⟨areaIndex (0,2,8),false,(457271/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),true,(114467/1000000)⟩, ⟨areaIndex (1,2,4),true,(172963/1000000)⟩, ⟨areaIndex (1,2,5),true,(79991/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[56, 73, 86, 24, 16, 79],⟨areaIndex (3,4,8),true,(63007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[57, 74, 87, 25, 16, 77, 63],⟨areaIndex (3,8,9),true,(33541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[7, 66, 86, 25, 7],⟨areaIndex (0,2,7),false,(271271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,9, true⟩,[8, 67, 87, 26, 40, 7],⟨areaIndex (0,7,9),false,(123959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[9, 68, 88, 27, 19, 73, 2],⟨areaIndex (3,7,9),true,(76723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 63, 88, 89, 105, 19, 85],⟨areaIndex (1,2,7),true,(68277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,3, false⟩,[55, 18, 32, 80, 85, 84],⟨areaIndex (1,3,7),true,(13413/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[56, 40, 35, 80, 16, 78, 77],⟨areaIndex (2,3,8),true,(299041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[16, 69, 73, 0, 40, 100],⟨areaIndex (0,5,8),true,(47687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[17, 70, 74, 1, 18, 59],⟨areaIndex (1,3,8),false,(286161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[18, 71, 75, 2, 18],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[59, 44, 76, 12, 111, 110, 109],⟨areaIndex (0,1,8),true,(283203/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(283203/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(286161/500000)⟩,
   ⟨areaIndex (0,5,8),true,(47687/500000)⟩, ⟨areaIndex (2,3,8),true,(299041/1000000)⟩, ⟨areaIndex (1,3,7),true,(13413/125000)⟩,
   ⟨areaIndex (1,2,7),true,(68277/500000)⟩, ⟨areaIndex (3,7,9),true,(76723/500000)⟩, ⟨areaIndex (0,7,9),false,(123959/500000)⟩,
   ⟨areaIndex (0,2,7),false,(271271/1000000)⟩, ⟨areaIndex (3,8,9),true,(33541/200000)⟩, ⟨areaIndex (3,4,8),true,(63007/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[60, 45, 77, 13, 18, 19],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 72, 77, 79, 83, 5],⟨areaIndex (2,3,7),true,(55413/250000)⟩⟩,
   .regular ⟨.polynomial 37,[78, 34],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩, .regular ⟨.polynomial 1,[71, 3, 101],⟨areaIndex (1,4,8),false,(208541/500000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 107, 2],⟨areaIndex (0,2,3),true,(210107/500000)⟩⟩, .regular ⟨.polynomial 39,[107, 103, 16],⟨areaIndex (0,3,4),true,(156007/500000)⟩⟩,
   .regular ⟨.polynomial 40,[108, 9, 79],⟨areaIndex (0,3,5),true,(140687/500000)⟩⟩, .regular ⟨.polynomial 41,[110, 102, 14],⟨areaIndex (0,3,9),true,(169723/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 92, 84],⟨areaIndex (1,2,8),true,(161277/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 93, 41],⟨areaIndex (1,3,8),true,(295819/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 94, 10, 96, 6],⟨areaIndex (0,1,7),true,(108947/500000)⟩⟩, .regular ⟨.polynomial 8,[123, 52, 119, 103, 42],⟨areaIndex (0,2,9),true,(49243/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(49243/500000)⟩, ⟨areaIndex (0,1,7),true,(108947/500000)⟩, ⟨areaIndex (1,3,8),true,(295819/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(161277/500000)⟩, ⟨areaIndex (0,3,9),true,(169723/500000)⟩, ⟨areaIndex (0,3,5),true,(140687/500000)⟩,
   ⟨areaIndex (0,3,4),true,(156007/500000)⟩, ⟨areaIndex (0,2,3),true,(210107/500000)⟩, ⟨areaIndex (1,4,8),false,(208541/500000)⟩,
   ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (2,3,7),true,(55413/250000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[123, 95, 6, 34, 79],⟨areaIndex (1,3,4),true,(154441/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 98, 111, 0, 81],⟨areaIndex (3,4,8),true,(127841/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[124, 11, 7, 37, 76],⟨areaIndex (0,2,5),true,(27693/250000)⟩⟩, .regular ⟨.polynomial 46,[0, 88, 8, 92, 35],⟨areaIndex (0,5,8),true,(9791/100000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 92, 51, 100, 75],⟨areaIndex (1,2,7),true,(155511/1000000)⟩⟩, .regular ⟨.polynomial 47,[115, 57, 1, 102, 75],⟨areaIndex (4,5,8),true,(15267/125000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 91, 120, 95, 19],⟨areaIndex (0,5,8),true,(99181/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 1, 104, 96, 33],⟨areaIndex (2,4,8),true,(13461/50000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 94, 117, 101, 85],⟨areaIndex (2,4,9),true,(93631/1000000)⟩⟩, .regular ⟨.polynomial 16,[44, 119, 98, 132, 12, 121, 88],⟨areaIndex (1,5,8),true,(13527/50000)⟩⟩,
   .regular ⟨.polynomial 50,[43, 117, 103, 11, 114, 125, 31],⟨areaIndex (1,3,9),true,(72913/500000)⟩⟩, .regular ⟨.polynomial 51,[18, 109, 106, 12, 17, 6, 90],⟨areaIndex (1,3,7),true,(64319/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(64319/500000)⟩, ⟨areaIndex (1,3,9),true,(72913/500000)⟩, ⟨areaIndex (1,5,8),true,(13527/50000)⟩,
   ⟨areaIndex (2,4,9),true,(93631/1000000)⟩, ⟨areaIndex (2,4,8),true,(13461/50000)⟩, ⟨areaIndex (0,5,8),true,(99181/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(15267/125000)⟩, ⟨areaIndex (1,2,7),true,(155511/1000000)⟩, ⟨areaIndex (0,5,8),true,(9791/100000)⟩,
   ⟨areaIndex (0,2,5),true,(27693/250000)⟩, ⟨areaIndex (3,4,8),true,(127841/1000000)⟩, ⟨areaIndex (1,3,4),true,(154441/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[18, 108, 122, 0, 126, 110, 23],⟨areaIndex (0,1,7),true,(118641/500000)⟩⟩, .regular ⟨.polynomial 20,[136, 103, 125, 8, 135, 59, 86],⟨areaIndex (0,2,7),true,(57949/500000)⟩⟩,
   .regular ⟨.polynomial 53,[116, 102, 99, 9, 16, 104, 40],⟨areaIndex (2,3,7),true,(244601/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 123, 124, 103, 15, 99, 94],⟨areaIndex (7,8,9),true,(46739/500000)⟩⟩,
   .regular ⟨.polynomial 23,[111, 99, 103, 104, 25, 100, 88],⟨areaIndex (3,7,8),true,(95659/1000000)⟩⟩, .regular ⟨.polynomial 55,[29, 46, 20],⟨areaIndex (0,1,2),true,(74243/500000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 133, 3],⟨areaIndex (0,2,3),true,(453499/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 127, 107],⟨areaIndex (0,2,8),true,(150949/500000)⟩⟩,
   .regular ⟨.polynomial 27,[134, 130, 18],⟨areaIndex (0,3,4),true,(313841/1000000)⟩⟩, .regular ⟨.polynomial 57,[135, 14, 106],⟨areaIndex (0,3,5),true,(285181/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 118, 110],⟨areaIndex (1,2,8),true,(341511/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 119, 6],⟨areaIndex (1,3,8),true,(317297/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(317297/1000000)⟩, ⟨areaIndex (1,2,8),true,(341511/1000000)⟩, ⟨areaIndex (0,3,5),true,(285181/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(313841/1000000)⟩, ⟨areaIndex (0,2,8),true,(150949/500000)⟩, ⟨areaIndex (0,2,3),true,(453499/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(74243/500000)⟩, ⟨areaIndex (3,7,8),true,(95659/1000000)⟩, ⟨areaIndex (7,8,9),true,(46739/500000)⟩,
   ⟨areaIndex (2,3,7),true,(244601/1000000)⟩, ⟨areaIndex (0,2,7),true,(57949/500000)⟩, ⟨areaIndex (0,1,7),true,(118641/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [1, 48] ⟨areaIndex (1,2,5),true,(202417/1000000)⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 45] ⟨areaIndex (0,1,9),true,(89889/500000)⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 40] ⟨areaIndex (1,2,3),true,(150451/1000000)⟩, .regular ⟨.polynomial 35,[36],⟨areaIndex (3,4,5),false,(60927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[108, 125, 138, 40, 10, 107],⟨areaIndex (0,2,8),false,(225383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[109, 126, 139, 41, 3, 105],⟨areaIndex (0,8,9),false,(446333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[110, 127, 140, 42, 27, 5, 102],⟨areaIndex (2,5,8),false,(81097/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[111, 128, 141, 43, 10, 30],⟨areaIndex (3,4,8),true,(32121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[112, 129, 142, 44, 36, 21, 118],⟨areaIndex (3,8,9),true,(46467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[4, 121, 141, 19, 4],⟨areaIndex (0,2,7),false,(132383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 122, 142, 20, 38, 127, 1],⟨areaIndex (3,7,9),true,(167723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 19, 142, 143, 17, 12, 139],⟨areaIndex (1,2,7),true,(156401/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(156401/1000000)⟩, ⟨areaIndex (3,7,9),true,(167723/1000000)⟩, ⟨areaIndex (0,2,7),false,(132383/500000)⟩,
   ⟨areaIndex (3,8,9),true,(46467/250000)⟩, ⟨areaIndex (3,4,8),true,(32121/250000)⟩, ⟨areaIndex (2,5,8),false,(81097/200000)⟩,
   ⟨areaIndex (0,8,9),false,(446333/1000000)⟩, ⟨areaIndex (0,2,8),false,(225383/500000)⟩, ⟨areaIndex (3,4,5),false,(60927/200000)⟩,
   ⟨areaIndex (1,2,3),true,(150451/1000000)⟩, ⟨areaIndex (0,1,9),true,(89889/500000)⟩, ⟨areaIndex (1,2,5),true,(202417/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[63, 124, 132, 0, 12, 52],⟨areaIndex (3,7,8),true,(97121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[110, 31, 27, 134, 10, 132, 46],⟨areaIndex (2,3,8),true,(305449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[110, 32, 127, 30, 20, 161, 160],⟨areaIndex (0,1,8),true,(29089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[111, 33, 128, 31, 69, 11],⟨areaIndex (3,4,8),false,(208741/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[128, 3],⟨areaIndex (2,3,5),true,(696971/1000000)⟩⟩, .regular ⟨.polynomial 39,[155, 151, 9],⟨areaIndex (0,3,4),true,(78621/250000)⟩⟩,
   .regular ⟨.polynomial 41,[157, 149, 7],⟨areaIndex (0,3,9),true,(353723/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 139, 131],⟨areaIndex (1,2,8),true,(342401/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[32, 140, 7],⟨areaIndex (1,3,8),true,(318759/1000000)⟩⟩, .regular ⟨.polynomial 8,[27, 36, 165, 149, 88],⟨areaIndex (0,2,9),true,(1649/15625)⟩⟩,
   .regular ⟨.polynomial 12,[168, 5, 24, 21, 120],⟨areaIndex (0,2,5),true,(1547/12500)⟩⟩, .regular ⟨.polynomial 46,[0, 132, 25, 136, 79],⟨areaIndex (0,5,8),true,(100413/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(100413/1000000)⟩, ⟨areaIndex (0,2,5),true,(1547/12500)⟩, ⟨areaIndex (0,2,9),true,(1649/15625)⟩,
   ⟨areaIndex (1,3,8),true,(318759/1000000)⟩, ⟨areaIndex (1,2,8),true,(342401/1000000)⟩, ⟨areaIndex (0,3,9),true,(353723/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(78621/250000)⟩, ⟨areaIndex (2,3,5),true,(696971/1000000)⟩, ⟨areaIndex (3,4,8),false,(208741/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(29089/100000)⟩, ⟨areaIndex (2,3,8),true,(305449/1000000)⟩, ⟨areaIndex (3,7,8),true,(97121/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[35, 136, 34, 144, 119],⟨areaIndex (1,2,7),true,(84901/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 137, 29, 145, 76],⟨areaIndex (0,7,8),true,(9341/100000)⟩⟩,
   .regular ⟨.polynomial 14,[164, 147, 160, 5, 120],⟨areaIndex (3,4,8),true,(131957/1000000)⟩⟩, .regular ⟨.polynomial 47,[161, 41, 3, 148, 121],⟨areaIndex (4,5,8),true,(63111/500000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 137, 166, 141, 65],⟨areaIndex (0,5,8),true,(50489/500000)⟩⟩, .regular ⟨.polynomial 61,[8, 141, 149, 15, 80],⟨areaIndex (3,7,8),true,(98361/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 2, 151, 143, 80],⟨areaIndex (2,4,8),true,(277999/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 141, 164, 148, 132],⟨areaIndex (2,4,9),true,(1476/15625)⟩⟩,
   .regular ⟨.polynomial 16,[31, 166, 145, 179, 12, 168, 135],⟨areaIndex (1,5,8),true,(27711/100000)⟩⟩, .regular ⟨.polynomial 50,[30, 164, 150, 44, 161, 172, 23],⟨areaIndex (1,3,9),true,(168859/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[39, 156, 153, 45, 16, 9, 137],⟨areaIndex (1,3,7),true,(2192/15625)⟩⟩, .regular ⟨.polynomial 52,[17, 155, 169, 0, 173, 157, 19],⟨areaIndex (0,1,7),true,(244047/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(244047/1000000)⟩, ⟨areaIndex (1,3,7),true,(2192/15625)⟩, ⟨areaIndex (1,3,9),true,(168859/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(27711/100000)⟩, ⟨areaIndex (2,4,9),true,(1476/15625)⟩, ⟨areaIndex (2,4,8),true,(277999/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98361/1000000)⟩, ⟨areaIndex (0,5,8),true,(50489/500000)⟩, ⟨areaIndex (4,5,8),true,(63111/500000)⟩,
   ⟨areaIndex (3,4,8),true,(131957/1000000)⟩, ⟨areaIndex (0,7,8),true,(9341/100000)⟩, ⟨areaIndex (1,2,7),true,(84901/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 62,[182, 148, 7, 11, 21, 150, 86],⟨areaIndex (0,2,7),true,(121359/1000000)⟩⟩, .regular ⟨.polynomial 53,[163, 149, 146, 12, 16, 151, 87],⟨areaIndex (2,3,7),true,(31569/125000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 12, 171, 150, 16, 146, 141],⟨areaIndex (7,8,9),true,(47177/500000)⟩⟩, .regular ⟨.polynomial 55,[24, 34, 19],⟨areaIndex (0,1,2),true,(7301/40000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 179, 2],⟨areaIndex (0,2,3),true,(466911/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 15, 153],⟨areaIndex (0,2,8),true,(307769/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[180, 176, 15],⟨areaIndex (0,3,4),true,(317957/1000000)⟩⟩, .regular ⟨.polynomial 57,[181, 14, 152],⟨areaIndex (0,3,5),true,(143489/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 164, 156],⟨areaIndex (1,2,8),true,(177901/500000)⟩⟩, .regular ⟨.polynomial 58,[10, 165, 15],⟨areaIndex (1,3,8),true,(331649/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [1, 39] ⟨areaIndex (1,2,5),true,(214773/1000000)⟩, .regular ⟨.polynomial 63,[7],⟨areaIndex (1,2,3),true,(7301/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(7301/40000)⟩, ⟨areaIndex (1,2,5),true,(214773/1000000)⟩, ⟨areaIndex (1,3,8),true,(331649/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(177901/500000)⟩, ⟨areaIndex (0,3,5),true,(143489/500000)⟩, ⟨areaIndex (0,3,4),true,(317957/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(307769/1000000)⟩, ⟨areaIndex (0,2,3),true,(466911/1000000)⟩, ⟨areaIndex (0,1,2),true,(7301/40000)⟩,
   ⟨areaIndex (7,8,9),true,(47177/500000)⟩, ⟨areaIndex (2,3,7),true,(31569/125000)⟩, ⟨areaIndex (0,2,7),true,(121359/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[31],⟨areaIndex (3,4,5),false,(303029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[153, 170, 183, 34, 9, 152],⟨areaIndex (0,2,8),false,(55847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[154, 171, 184, 35, 27, 3, 146],⟨areaIndex (2,5,8),false,(399469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[155, 172, 185, 36, 32, 17, 161],⟨areaIndex (3,8,9),true,(19359/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 164, 26, 15, 33, 169, 0],⟨areaIndex (3,7,9),true,(34919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[104, 165, 173, 28, 38, 11],⟨areaIndex (0,7,8),true,(18867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[105, 166, 174, 29, 8, 40],⟨areaIndex (3,7,8),true,(12549/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[152, 27, 22, 176, 7, 174, 38],⟨areaIndex (2,3,8),true,(155349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[152, 28, 169, 25, 16, 203, 202],⟨areaIndex (0,1,8),true,(296021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[153, 29, 170, 26, 111, 8],⟨areaIndex (3,4,8),false,(208221/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 178],⟨areaIndex (0,1,4),true,(138837/200000)⟩⟩, .regular ⟨.polynomial 64,[167, 20],⟨areaIndex (0,4,9),true,(173551/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(173551/250000)⟩, ⟨areaIndex (0,1,4),true,(138837/200000)⟩, ⟨areaIndex (3,4,8),false,(208221/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(296021/1000000)⟩, ⟨areaIndex (2,3,8),true,(155349/500000)⟩, ⟨areaIndex (3,7,8),true,(12549/125000)⟩,
   ⟨areaIndex (0,7,8),true,(18867/200000)⟩, ⟨areaIndex (3,7,9),true,(34919/200000)⟩, ⟨areaIndex (3,8,9),true,(19359/100000)⟩,
   ⟨areaIndex (2,5,8),false,(399469/1000000)⟩, ⟨areaIndex (0,2,8),false,(55847/125000)⟩, ⟨areaIndex (3,4,5),false,(303029/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[172, 5],⟨areaIndex (2,3,5),true,(350121/500000)⟩⟩, .regular ⟨.polynomial 65,[24, 7, 173],⟨areaIndex (0,2,8),true,(154347/500000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 8, 174],⟨areaIndex (0,2,7),false,(259441/1000000)⟩⟩, .regular ⟨.polynomial 41,[202, 194, 10],⟨areaIndex (0,3,9),true,(72119/200000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 31, 173],⟨areaIndex (1,3,5),true,(701759/1000000)⟩⟩, .regular ⟨.polynomial 43,[30, 185, 10],⟨areaIndex (1,3,8),true,(4171/12500)⟩⟩,
   .regular ⟨.polynomial 8,[26, 34, 210, 194, 133],⟨areaIndex (0,2,9),true,(110029/1000000)⟩⟩, .regular ⟨.polynomial 12,[213, 6, 23, 20, 165],⟨areaIndex (0,2,5),true,(25603/200000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 177, 24, 181, 124],⟨areaIndex (0,5,8),true,(50701/500000)⟩⟩, .regular ⟨.polynomial 13,[33, 181, 32, 189, 164],⟨areaIndex (1,2,7),true,(549/3125)⟩⟩,
   .regular ⟨.polynomial 60,[13, 182, 8, 190, 121],⟨areaIndex (0,7,8),true,(95289/1000000)⟩⟩, .regular ⟨.polynomial 14,[209, 192, 205, 5, 165],⟨areaIndex (3,4,8),true,(135251/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(135251/1000000)⟩, ⟨areaIndex (0,7,8),true,(95289/1000000)⟩, ⟨areaIndex (1,2,7),true,(549/3125)⟩,
   ⟨areaIndex (0,5,8),true,(50701/500000)⟩, ⟨areaIndex (0,2,5),true,(25603/200000)⟩, ⟨areaIndex (0,2,9),true,(110029/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(4171/12500)⟩, ⟨areaIndex (1,3,5),true,(701759/1000000)⟩, ⟨areaIndex (0,3,9),true,(72119/200000)⟩,
   ⟨areaIndex (0,2,7),false,(259441/1000000)⟩, ⟨areaIndex (0,2,8),true,(154347/500000)⟩, ⟨areaIndex (2,3,5),true,(350121/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[206, 39, 3, 193, 166],⟨areaIndex (4,5,8),true,(128327/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 182, 211, 186, 110],⟨areaIndex (0,5,8),true,(102159/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 186, 194, 18, 125],⟨areaIndex (3,7,8),true,(101539/1000000)⟩⟩, .regular ⟨.polynomial 49,[30, 2, 196, 188, 125],⟨areaIndex (2,4,8),true,(70901/250000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 186, 16, 193, 177],⟨areaIndex (2,4,9),true,(95019/1000000)⟩⟩, .regular ⟨.polynomial 16,[30, 211, 190, 18, 32, 213, 180],⟨areaIndex (1,5,8),true,(139943/500000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 209, 195, 42, 206, 217, 15],⟨areaIndex (1,3,9),true,(186247/1000000)⟩⟩, .regular ⟨.polynomial 51,[38, 201, 198, 43, 36, 9, 182],⟨areaIndex (1,3,7),true,(145401/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 200, 214, 0, 218, 202, 22],⟨areaIndex (0,1,7),true,(62123/250000)⟩⟩, .regular ⟨.polynomial 62,[227, 193, 7, 11, 24, 195, 131],⟨areaIndex (0,2,7),true,(62147/500000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 194, 191, 12, 16, 196, 132],⟨areaIndex (2,3,7),true,(258651/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 12, 23, 195, 16, 191, 186],⟨areaIndex (7,8,9),true,(95111/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(95111/1000000)⟩, ⟨areaIndex (2,3,7),true,(258651/1000000)⟩, ⟨areaIndex (0,2,7),true,(62147/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62123/250000)⟩, ⟨areaIndex (1,3,7),true,(145401/1000000)⟩, ⟨areaIndex (1,3,9),true,(186247/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(139943/500000)⟩, ⟨areaIndex (2,4,9),true,(95019/1000000)⟩, ⟨areaIndex (2,4,8),true,(70901/250000)⟩,
   ⟨areaIndex (3,7,8),true,(101539/1000000)⟩, ⟨areaIndex (0,5,8),true,(102159/1000000)⟩, ⟨areaIndex (4,5,8),true,(128327/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[189, 25, 187],⟨areaIndex (1,2,4),false,(743109/1000000)⟩⟩, .regular ⟨.polynomial 55,[28, 35, 40],⟨areaIndex (0,1,2),true,(205047/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 225, 3],⟨areaIndex (0,2,3),true,(95189/200000)⟩⟩, .regular ⟨.polynomial 26,[5, 16, 199],⟨areaIndex (0,2,8),true,(312583/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[226, 222, 16],⟨areaIndex (0,3,4),true,(321251/1000000)⟩⟩, .regular ⟨.polynomial 57,[227, 15, 198],⟨areaIndex (0,3,5),true,(288159/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[45, 12, 39],⟨areaIndex (1,2,5),true,(236219/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 211, 203],⟨areaIndex (1,2,8),true,(4521/12500)⟩⟩,
   .regular ⟨.polynomial 58,[12, 212, 17],⟨areaIndex (1,3,8),true,(16997/50000)⟩⟩, .regular ⟨.polynomial 63,[7],⟨areaIndex (1,2,3),true,(205047/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33],⟨areaIndex (3,4,5),false,(149879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[199, 216, 229, 38, 9, 198],⟨areaIndex (0,2,8),false,(55517/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(55517/125000)⟩, ⟨areaIndex (3,4,5),false,(149879/500000)⟩, ⟨areaIndex (1,2,3),true,(205047/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(16997/50000)⟩, ⟨areaIndex (1,2,8),true,(4521/12500)⟩, ⟨areaIndex (1,2,5),true,(236219/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(288159/1000000)⟩, ⟨areaIndex (0,3,4),true,(321251/1000000)⟩, ⟨areaIndex (0,2,8),true,(312583/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(95189/200000)⟩, ⟨areaIndex (0,1,2),true,(205047/1000000)⟩, ⟨areaIndex (1,2,4),false,(743109/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[200, 217, 230, 39, 201, 11],⟨areaIndex (1,2,8),false,(295043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[201, 218, 231, 40, 29, 6, 193],⟨areaIndex (2,5,8),false,(197729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[202, 219, 232, 41, 34, 19, 208],⟨areaIndex (3,8,9),true,(39609/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 211, 28, 17, 35, 216, 0],⟨areaIndex (3,7,9),true,(17843/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[3, 212, 220, 30, 43, 12],⟨areaIndex (0,7,8),true,(47959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[4, 213, 221, 31, 8, 45],⟨areaIndex (3,7,8),true,(102543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[199, 29, 24, 223, 8, 221, 41],⟨areaIndex (2,3,8),true,(63033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[199, 30, 216, 27, 17, 44, 249],⟨areaIndex (0,1,8),true,(74893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[200, 31, 217, 28, 158, 9],⟨areaIndex (3,4,8),false,(4143/20000)⟩⟩, .regular ⟨.polynomial 0,[4, 225],⟨areaIndex (0,1,4),true,(86971/125000)⟩⟩,
   .regular ⟨.polynomial 64,[214, 22],⟨areaIndex (0,4,9),true,(694961/1000000)⟩⟩, .regular ⟨.polynomial 37,[219, 5],⟨areaIndex (2,3,5),true,(702393/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(702393/1000000)⟩, ⟨areaIndex (0,4,9),true,(694961/1000000)⟩, ⟨areaIndex (0,1,4),true,(86971/125000)⟩,
   ⟨areaIndex (3,4,8),false,(4143/20000)⟩, ⟨areaIndex (0,1,8),true,(74893/250000)⟩, ⟨areaIndex (2,3,8),true,(63033/200000)⟩,
   ⟨areaIndex (3,7,8),true,(102543/1000000)⟩, ⟨areaIndex (0,7,8),true,(47959/500000)⟩, ⟨areaIndex (3,7,9),true,(17843/100000)⟩,
   ⟨areaIndex (3,8,9),true,(39609/200000)⟩, ⟨areaIndex (2,5,8),false,(197729/500000)⟩, ⟨areaIndex (1,2,8),false,(295043/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 65,[26, 7, 220],⟨areaIndex (0,2,8),true,(78303/250000)⟩⟩, .regular ⟨.polynomial 65,[13, 8, 221],⟨areaIndex (0,2,7),false,(127609/500000)⟩⟩,
   .regular ⟨.polynomial 41,[249, 241, 10],⟨areaIndex (0,3,9),true,(36443/100000)⟩⟩, .regular ⟨.polynomial 66,[18, 33, 220],⟨areaIndex (1,3,5),true,(356413/500000)⟩⟩,
   .regular ⟨.polynomial 43,[32, 232, 10],⟨areaIndex (1,3,8),true,(21309/62500)⟩⟩, .regular ⟨.polynomial 8,[27, 36, 257, 241, 28],⟨areaIndex (0,2,9),true,(7067/62500)⟩⟩,
   .regular ⟨.polynomial 12,[260, 6, 24, 23, 212],⟨areaIndex (0,2,5),true,(26943/200000)⟩⟩, .regular ⟨.polynomial 46,[0, 224, 25, 228, 171],⟨areaIndex (0,5,8),true,(25613/250000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 228, 34, 236, 211],⟨areaIndex (1,2,7),true,(44807/250000)⟩⟩, .regular ⟨.polynomial 68,[8, 238, 251, 25, 211],⟨areaIndex (2,4,8),true,(287269/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 230, 9, 238, 21],⟨areaIndex (0,7,8),true,(96577/1000000)⟩⟩, .regular ⟨.polynomial 14,[257, 240, 253, 6, 213],⟨areaIndex (3,4,8),true,(68427/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(68427/500000)⟩, ⟨areaIndex (0,7,8),true,(96577/1000000)⟩, ⟨areaIndex (2,4,8),true,(287269/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(44807/250000)⟩, ⟨areaIndex (0,5,8),true,(25613/250000)⟩, ⟨areaIndex (0,2,5),true,(26943/200000)⟩,
   ⟨areaIndex (0,2,9),true,(7067/62500)⟩, ⟨areaIndex (1,3,8),true,(21309/62500)⟩, ⟨areaIndex (1,3,5),true,(356413/500000)⟩,
   ⟨areaIndex (0,3,9),true,(36443/100000)⟩, ⟨areaIndex (0,2,7),false,(127609/500000)⟩, ⟨areaIndex (0,2,8),true,(78303/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[254, 42, 4, 241, 214],⟨areaIndex (4,5,8),true,(25927/200000)⟩⟩, .regular ⟨.polynomial 48,[12, 230, 259, 234, 158],⟨areaIndex (0,5,8),true,(20589/200000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 234, 242, 19, 25],⟨areaIndex (3,7,8),true,(20681/200000)⟩⟩, .regular ⟨.polynomial 15,[9, 233, 16, 240, 224],⟨areaIndex (2,4,9),true,(23867/250000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 258, 237, 18, 32, 260, 227],⟨areaIndex (1,5,8),true,(283269/1000000)⟩⟩, .regular ⟨.polynomial 16,[175, 228, 34, 259, 238, 19, 33],⟨areaIndex (0,4,5),false,(115993/250000)⟩⟩,
   .regular ⟨.polynomial 50,[32, 257, 243, 45, 254, 265, 16],⟨areaIndex (1,3,9),true,(39831/200000)⟩⟩, .regular ⟨.polynomial 51,[40, 249, 246, 46, 38, 10, 230],⟨areaIndex (1,3,7),true,(1489/10000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 248, 262, 0, 266, 250, 23],⟨areaIndex (0,1,7),true,(126413/500000)⟩⟩, .regular ⟨.polynomial 62,[275, 241, 7, 12, 25, 243, 179],⟨areaIndex (0,2,7),true,(126209/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 242, 239, 13, 17, 244, 180],⟨areaIndex (2,3,7),true,(65831/250000)⟩⟩, .regular ⟨.polynomial 54,[7, 12, 24, 243, 17, 239, 234],⟨areaIndex (7,8,9),true,(957/10000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(957/10000)⟩, ⟨areaIndex (2,3,7),true,(65831/250000)⟩, ⟨areaIndex (0,2,7),true,(126209/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126413/500000)⟩, ⟨areaIndex (1,3,7),true,(1489/10000)⟩, ⟨areaIndex (1,3,9),true,(39831/200000)⟩,
   ⟨areaIndex (0,4,5),false,(115993/250000)⟩, ⟨areaIndex (1,5,8),true,(283269/1000000)⟩, ⟨areaIndex (2,4,9),true,(23867/250000)⟩,
   ⟨areaIndex (3,7,8),true,(20681/200000)⟩, ⟨areaIndex (0,5,8),true,(20589/200000)⟩, ⟨areaIndex (4,5,8),true,(25927/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[237, 26, 235],⟨areaIndex (1,2,4),false,(370763/500000)⟩⟩, .regular ⟨.polynomial 55,[29, 37, 41],⟨areaIndex (0,1,2),true,(54279/250000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 273, 3],⟨areaIndex (0,2,3),true,(482533/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 16, 247],⟨areaIndex (0,2,8),true,(157893/500000)⟩⟩,
   .regular ⟨.polynomial 27,[274, 270, 16],⟨areaIndex (0,3,4),true,(161427/500000)⟩⟩, .regular ⟨.polynomial 57,[275, 15, 246],⟨areaIndex (0,3,5),true,(57789/200000)⟩⟩,
   .regular ⟨.polynomial 67,[46, 13, 40],⟨areaIndex (1,2,5),true,(249491/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 259, 251],⟨areaIndex (1,2,8),true,(91307/250000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 260, 17],⟨areaIndex (1,3,8),true,(69061/200000)⟩⟩, .regular ⟨.polynomial 69,[23, 254, 20],⟨areaIndex (2,4,5),true,(21747/31250)⟩⟩,
   .regular ⟨.polynomial 63,[8],⟨areaIndex (1,2,3),true,(54279/250000)⟩⟩, .regular ⟨.polynomial 35,[35],⟨areaIndex (3,4,5),false,(297607/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(297607/1000000)⟩, ⟨areaIndex (1,2,3),true,(54279/250000)⟩, ⟨areaIndex (2,4,5),true,(21747/31250)⟩,
   ⟨areaIndex (1,3,8),true,(69061/200000)⟩, ⟨areaIndex (1,2,8),true,(91307/250000)⟩, ⟨areaIndex (1,2,5),true,(249491/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(57789/200000)⟩, ⟨areaIndex (0,3,4),true,(161427/500000)⟩, ⟨areaIndex (0,2,8),true,(157893/500000)⟩,
   ⟨areaIndex (0,2,3),true,(482533/1000000)⟩, ⟨areaIndex (0,1,2),true,(54279/250000)⟩, ⟨areaIndex (1,2,4),false,(370763/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,4),false,(9503/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[249, 266, 279, 41, 11, 248],⟨areaIndex (0,2,8),false,(442721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[250, 267, 280, 42, 251, 13],⟨areaIndex (1,2,8),false,(117849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[251, 268, 281, 43, 32, 8, 243],⟨areaIndex (2,5,8),false,(195773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[252, 269, 282, 44, 37, 21, 258],⟨areaIndex (3,8,9),true,(200907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 261, 30, 19, 38, 266, 0],⟨areaIndex (3,7,9),true,(180779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[3, 262, 270, 33, 46, 14],⟨areaIndex (0,7,8),true,(97121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[4, 263, 271, 34, 10, 48],⟨areaIndex (3,7,8),true,(104241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[249, 31, 27, 273, 9, 271, 44],⟨areaIndex (2,3,8),true,(317749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[249, 32, 266, 35, 19, 47, 299],⟨areaIndex (0,1,8),true,(151007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[250, 33, 267, 36, 9, 10],⟨areaIndex (3,4,8),false,(102871/500000)⟩⟩, .regular ⟨.polynomial 0,[4, 275],⟨areaIndex (0,1,4),true,(696971/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(696971/1000000)⟩, ⟨areaIndex (3,4,8),false,(102871/500000)⟩, ⟨areaIndex (0,1,8),true,(151007/500000)⟩,
   ⟨areaIndex (2,3,8),true,(317749/1000000)⟩, ⟨areaIndex (3,7,8),true,(104241/1000000)⟩, ⟨areaIndex (0,7,8),true,(97121/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(180779/1000000)⟩, ⟨areaIndex (3,8,9),true,(200907/1000000)⟩, ⟨areaIndex (2,5,8),false,(195773/500000)⟩,
   ⟨areaIndex (1,2,8),false,(117849/200000)⟩, ⟨areaIndex (0,2,8),false,(442721/1000000)⟩, ⟨areaIndex (2,3,4),false,(9503/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 64,[264, 24],⟨areaIndex (0,4,9),true,(13911/20000)⟩⟩, .regular ⟨.polynomial 37,[269, 5],⟨areaIndex (2,3,5),true,(704091/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[262, 4, 292],⟨areaIndex (1,4,8),false,(398271/1000000)⟩⟩, .regular ⟨.polynomial 2,[23, 293, 41],⟨areaIndex (0,2,4),true,(139211/200000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 9, 272],⟨areaIndex (0,2,8),true,(31633/100000)⟩⟩, .regular ⟨.polynomial 65,[15, 10, 273],⟨areaIndex (0,2,7),false,(1263/5000)⟩⟩,
   .regular ⟨.polynomial 41,[301, 293, 12],⟨areaIndex (0,3,9),true,(366779/1000000)⟩⟩, .regular ⟨.polynomial 66,[22, 38, 272],⟨areaIndex (1,3,5),true,(360787/500000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 284, 12],⟨areaIndex (1,3,8),true,(346141/1000000)⟩⟩, .regular ⟨.polynomial 8,[31, 41, 5, 293, 32],⟨areaIndex (0,2,9),true,(115249/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[29, 24, 40, 21, 269],⟨areaIndex (3,4,5),true,(94811/1000000)⟩⟩, .regular ⟨.polynomial 12,[313, 9, 29, 28, 265],⟨areaIndex (0,2,5),true,(27787/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(27787/200000)⟩, ⟨areaIndex (3,4,5),true,(94811/1000000)⟩, ⟨areaIndex (0,2,9),true,(115249/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(346141/1000000)⟩, ⟨areaIndex (1,3,5),true,(360787/500000)⟩, ⟨areaIndex (0,3,9),true,(366779/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(1263/5000)⟩, ⟨areaIndex (0,2,8),true,(31633/100000)⟩, ⟨areaIndex (0,2,4),true,(139211/200000)⟩,
   ⟨areaIndex (1,4,8),false,(398271/1000000)⟩, ⟨areaIndex (2,3,5),true,(704091/1000000)⟩, ⟨areaIndex (0,4,9),true,(13911/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[0, 277, 30, 281, 224],⟨areaIndex (0,5,8),true,(103127/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 281, 39, 289, 264],⟨areaIndex (1,2,7),true,(182233/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 291, 304, 30, 264],⟨areaIndex (2,4,8),true,(290117/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 283, 10, 291, 24],⟨areaIndex (0,7,8),true,(12199/125000)⟩⟩,
   .regular ⟨.polynomial 14,[310, 293, 306, 7, 266],⟨areaIndex (3,4,8),true,(138001/1000000)⟩⟩, .regular ⟨.polynomial 47,[307, 48, 4, 294, 267],⟨areaIndex (4,5,8),true,(130829/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 283, 312, 287, 211],⟨areaIndex (0,5,8),true,(103487/1000000)⟩⟩, .regular ⟨.polynomial 61,[10, 287, 295, 22, 28],⟨areaIndex (3,7,8),true,(104781/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 286, 19, 293, 277],⟨areaIndex (2,4,9),true,(19159/200000)⟩⟩, .regular ⟨.polynomial 16,[38, 311, 290, 21, 37, 313, 280],⟨areaIndex (1,5,8),true,(17839/62500)⟩⟩,
   .regular ⟨.polynomial 16,[228, 281, 39, 312, 291, 22, 38],⟨areaIndex (0,4,5),false,(227583/500000)⟩⟩, .regular ⟨.polynomial 50,[36, 310, 296, 50, 307, 318, 17],⟨areaIndex (1,3,9),true,(103629/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(103629/500000)⟩, ⟨areaIndex (0,4,5),false,(227583/500000)⟩, ⟨areaIndex (1,5,8),true,(17839/62500)⟩,
   ⟨areaIndex (2,4,9),true,(19159/200000)⟩, ⟨areaIndex (3,7,8),true,(104781/1000000)⟩, ⟨areaIndex (0,5,8),true,(103487/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(130829/1000000)⟩, ⟨areaIndex (3,4,8),true,(138001/1000000)⟩, ⟨areaIndex (0,7,8),true,(12199/125000)⟩,
   ⟨areaIndex (2,4,8),true,(290117/1000000)⟩, ⟨areaIndex (1,2,7),true,(182233/1000000)⟩, ⟨areaIndex (0,5,8),true,(103127/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[45, 302, 299, 51, 43, 10, 283],⟨areaIndex (1,3,7),true,(37901/250000)⟩⟩, .regular ⟨.polynomial 52,[44, 301, 315, 0, 319, 303, 26],⟨areaIndex (0,1,7),true,(256503/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[328, 294, 7, 12, 28, 296, 232],⟨areaIndex (0,2,7),true,(127667/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 295, 292, 13, 18, 297, 233],⟨areaIndex (2,3,7),true,(4171/15625)⟩⟩,
   .regular ⟨.polynomial 54,[7, 12, 27, 296, 18, 292, 287],⟨areaIndex (7,8,9),true,(48069/500000)⟩⟩, .regular ⟨.polynomial 24,[290, 29, 288],⟨areaIndex (1,2,4),false,(740323/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 40, 46],⟨areaIndex (0,1,2),true,(224521/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 326, 3],⟨areaIndex (0,2,3),true,(487611/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 16, 300],⟨areaIndex (0,2,8),true,(318259/1000000)⟩⟩, .regular ⟨.polynomial 27,[327, 323, 16],⟨areaIndex (0,3,4),true,(324001/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[328, 15, 299],⟨areaIndex (0,3,5),true,(289487/1000000)⟩⟩, .regular ⟨.polynomial 71,[51, 32, 20],⟨areaIndex (1,2,4),true,(128537/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(128537/500000)⟩, ⟨areaIndex (0,3,5),true,(289487/1000000)⟩, ⟨areaIndex (0,3,4),true,(324001/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(318259/1000000)⟩, ⟨areaIndex (0,2,3),true,(487611/1000000)⟩, ⟨areaIndex (0,1,2),true,(224521/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(740323/1000000)⟩, ⟨areaIndex (7,8,9),true,(48069/500000)⟩, ⟨areaIndex (2,3,7),true,(4171/15625)⟩,
   ⟨areaIndex (0,2,7),true,(127667/1000000)⟩, ⟨areaIndex (0,1,7),true,(256503/1000000)⟩, ⟨areaIndex (1,3,7),true,(37901/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 67,[52, 14, 44],⟨areaIndex (1,2,5),true,(129553/500000)⟩⟩, .regular ⟨.polynomial 29,[23, 313, 305],⟨areaIndex (1,2,8),true,(368233/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 314, 18],⟨areaIndex (1,3,8),true,(69877/200000)⟩⟩, .regular ⟨.polynomial 69,[24, 308, 21],⟨areaIndex (2,4,5),true,(349973/500000)⟩⟩,
   .regular ⟨.polynomial 63,[9],⟨areaIndex (1,2,3),true,(224521/1000000)⟩⟩, .regular ⟨.polynomial 35,[30],⟨areaIndex (2,3,5),false,(905189/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40],⟨areaIndex (3,4,5),false,(295909/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(150027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[304, 321, 334, 46, 13, 303],⟨areaIndex (0,2,8),false,(441853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[305, 322, 335, 47, 306, 15],⟨areaIndex (1,2,8),false,(294303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[306, 323, 336, 48, 34, 9, 298],⟨areaIndex (2,5,8),false,(194467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[307, 324, 337, 49, 40, 23, 313],⟨areaIndex (3,8,9),true,(202683/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(202683/1000000)⟩, ⟨areaIndex (2,5,8),false,(194467/500000)⟩, ⟨areaIndex (1,2,8),false,(294303/500000)⟩,
   ⟨areaIndex (0,2,8),false,(441853/1000000)⟩, ⟨areaIndex (2,3,4),false,(150027/500000)⟩, ⟨areaIndex (3,4,5),false,(295909/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(905189/1000000)⟩, ⟨areaIndex (1,2,3),true,(224521/1000000)⟩, ⟨areaIndex (2,4,5),true,(349973/500000)⟩,
   ⟨areaIndex (1,3,8),true,(69877/200000)⟩, ⟨areaIndex (1,2,8),true,(368233/1000000)⟩, ⟨areaIndex (1,2,5),true,(129553/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[307, 33, 338, 15, 308, 12],⟨areaIndex (1,4,8),false,(79219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 317, 33, 22, 42, 322, 1],⟨areaIndex (3,7,9),true,(36463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[4, 318, 326, 36, 52, 17],⟨areaIndex (0,7,8),true,(98003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[5, 319, 327, 37, 12, 54],⟨areaIndex (3,7,8),true,(105407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[305, 34, 30, 329, 11, 327, 50],⟨areaIndex (2,3,8),true,(319519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 318, 322, 0, 41, 18],⟨areaIndex (0,5,8),true,(207/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 319, 323, 1, 12],⟨areaIndex (2,3,8),false,(533189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[307, 37, 324, 40, 24, 55, 357],⟨areaIndex (0,1,8),true,(303661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[308, 38, 325, 41, 12, 13],⟨areaIndex (3,4,8),false,(20373/100000)⟩⟩, .regular ⟨.polynomial 0,[6, 333],⟨areaIndex (0,1,4),true,(697853/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[322, 29],⟨areaIndex (0,4,9),true,(173997/250000)⟩⟩, .regular ⟨.polynomial 37,[327, 7],⟨areaIndex (2,3,5),true,(705257/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(705257/1000000)⟩, ⟨areaIndex (0,4,9),true,(173997/250000)⟩, ⟨areaIndex (0,1,4),true,(697853/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(20373/100000)⟩, ⟨areaIndex (0,1,8),true,(303661/1000000)⟩, ⟨areaIndex (2,3,8),false,(533189/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(207/2000)⟩, ⟨areaIndex (2,3,8),true,(319519/1000000)⟩, ⟨areaIndex (3,7,8),true,(105407/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(98003/1000000)⟩, ⟨areaIndex (3,7,9),true,(36463/200000)⟩, ⟨areaIndex (1,4,8),false,(79219/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 2,[27, 350, 45],⟨areaIndex (0,2,4),true,(10959/15625)⟩⟩, .regular ⟨.polynomial 65,[34, 10, 329],⟨areaIndex (0,2,8),true,(31867/100000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 11, 330],⟨areaIndex (0,2,7),false,(5017/20000)⟩⟩, .regular ⟨.polynomial 40,[357, 9, 328],⟨areaIndex (0,3,5),true,(579/2000)⟩⟩,
   .regular ⟨.polynomial 41,[359, 351, 14],⟨areaIndex (0,3,9),true,(73663/200000)⟩⟩, .regular ⟨.polynomial 66,[26, 43, 330],⟨areaIndex (1,3,5),true,(727809/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 342, 14],⟨areaIndex (1,3,8),true,(350011/1000000)⟩⟩, .regular ⟨.polynomial 8,[36, 46, 6, 351, 37],⟨areaIndex (0,2,9),true,(117159/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[34, 28, 45, 24, 327],⟨areaIndex (3,4,5),true,(51163/500000)⟩⟩, .regular ⟨.polynomial 12,[371, 9, 5, 32, 323],⟨areaIndex (0,2,5),true,(28399/200000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 335, 6, 339, 28],⟨areaIndex (0,5,8),true,(103819/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 339, 44, 347, 322],⟨areaIndex (1,2,7),true,(184701/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(184701/1000000)⟩, ⟨areaIndex (0,5,8),true,(103819/1000000)⟩, ⟨areaIndex (0,2,5),true,(28399/200000)⟩,
   ⟨areaIndex (3,4,5),true,(51163/500000)⟩, ⟨areaIndex (0,2,9),true,(117159/1000000)⟩, ⟨areaIndex (1,3,8),true,(350011/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(727809/1000000)⟩, ⟨areaIndex (0,3,9),true,(73663/200000)⟩, ⟨areaIndex (0,3,5),true,(579/2000)⟩,
   ⟨areaIndex (0,2,7),false,(5017/20000)⟩, ⟨areaIndex (0,2,8),true,(31867/100000)⟩, ⟨areaIndex (0,2,4),true,(10959/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 68,[10, 349, 362, 34, 322],⟨areaIndex (2,4,8),true,(29233/100000)⟩⟩, .regular ⟨.polynomial 60,[17, 341, 11, 349, 27],⟨areaIndex (0,7,8),true,(12291/125000)⟩⟩,
   .regular ⟨.polynomial 14,[368, 351, 364, 7, 324],⟨areaIndex (3,4,8),true,(17357/125000)⟩⟩, .regular ⟨.polynomial 47,[365, 53, 4, 352, 325],⟨areaIndex (4,5,8),true,(131763/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 341, 370, 345, 21],⟨areaIndex (0,5,8),true,(52123/500000)⟩⟩, .regular ⟨.polynomial 61,[10, 345, 353, 24, 31],⟨areaIndex (3,7,8),true,(52893/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 344, 19, 351, 335],⟨areaIndex (2,4,9),true,(96073/1000000)⟩⟩, .regular ⟨.polynomial 16,[42, 369, 348, 21, 41, 371, 338],⟨areaIndex (1,5,8),true,(57407/200000)⟩⟩,
   .regular ⟨.polynomial 16,[286, 339, 43, 370, 349, 22, 42],⟨areaIndex (0,4,5),false,(89671/200000)⟩⟩, .regular ⟨.polynomial 50,[40, 368, 354, 55, 365, 376, 18],⟨areaIndex (1,3,9),true,(212813/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 360, 357, 56, 48, 10, 341],⟨areaIndex (1,3,7),true,(153777/1000000)⟩⟩, .regular ⟨.polynomial 52,[49, 359, 373, 0, 377, 361, 26],⟨areaIndex (0,1,7),true,(32569/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32569/125000)⟩, ⟨areaIndex (1,3,7),true,(153777/1000000)⟩, ⟨areaIndex (1,3,9),true,(212813/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(89671/200000)⟩, ⟨areaIndex (1,5,8),true,(57407/200000)⟩, ⟨areaIndex (2,4,9),true,(96073/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(52893/500000)⟩, ⟨areaIndex (0,5,8),true,(52123/500000)⟩, ⟨areaIndex (4,5,8),true,(131763/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(17357/125000)⟩, ⟨areaIndex (0,7,8),true,(12291/125000)⟩, ⟨areaIndex (2,4,8),true,(29233/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 62,[386, 352, 7, 12, 28, 354, 290],⟨areaIndex (0,2,7),true,(4029/31250)⟩⟩, .regular ⟨.polynomial 53,[19, 353, 350, 13, 18, 355, 291],⟨areaIndex (2,3,7),true,(269629/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 12, 27, 354, 18, 350, 345],⟨areaIndex (7,8,9),true,(6031/62500)⟩⟩, .regular ⟨.polynomial 24,[348, 29, 346],⟨areaIndex (1,2,4),false,(739441/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 43, 50],⟨areaIndex (0,1,2),true,(230041/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 384, 3],⟨areaIndex (0,2,3),true,(491557/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 16, 358],⟨areaIndex (0,2,8),true,(5004/15625)⟩⟩, .regular ⟨.polynomial 27,[385, 381, 16],⟨areaIndex (0,3,4),true,(40607/125000)⟩⟩,
   .regular ⟨.polynomial 57,[386, 15, 357],⟨areaIndex (0,3,5),true,(145123/500000)⟩⟩, .regular ⟨.polynomial 71,[55, 44, 20],⟨areaIndex (1,2,4),true,(66117/250000)⟩⟩,
   .regular ⟨.polynomial 67,[56, 14, 47],⟨areaIndex (1,2,5),true,(133167/500000)⟩⟩, .regular ⟨.polynomial 29,[23, 371, 363],⟨areaIndex (1,2,8),true,(370701/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(370701/1000000)⟩, ⟨areaIndex (1,2,5),true,(133167/500000)⟩, ⟨areaIndex (1,2,4),true,(66117/250000)⟩,
   ⟨areaIndex (0,3,5),true,(145123/500000)⟩, ⟨areaIndex (0,3,4),true,(40607/125000)⟩, ⟨areaIndex (0,2,8),true,(5004/15625)⟩,
   ⟨areaIndex (0,2,3),true,(491557/1000000)⟩, ⟨areaIndex (0,1,2),true,(230041/1000000)⟩, ⟨areaIndex (1,2,4),false,(739441/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(6031/62500)⟩, ⟨areaIndex (2,3,7),true,(269629/1000000)⟩, ⟨areaIndex (0,2,7),true,(4029/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 58,[13, 372, 18],⟨areaIndex (1,3,8),true,(352563/1000000)⟩⟩, .regular ⟨.polynomial 69,[24, 366, 21],⟨areaIndex (2,4,5),true,(703093/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[9],⟨areaIndex (1,2,3),true,(230041/1000000)⟩⟩, .regular ⟨.polynomial 35,[30],⟨areaIndex (2,3,5),false,(448837/500000)⟩⟩,
   .regular ⟨.polynomial 35,[40],⟨areaIndex (3,4,5),false,(294743/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(296907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[362, 379, 392, 46, 13, 361],⟨areaIndex (0,2,8),false,(88241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[363, 380, 393, 47, 364, 15],⟨areaIndex (1,2,8),false,(294069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[364, 381, 394, 48, 34, 9, 356],⟨areaIndex (2,5,8),false,(387011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[365, 382, 395, 49, 40, 23, 371],⟨areaIndex (3,8,9),true,(1631/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[365, 33, 396, 15, 366, 12],⟨areaIndex (1,4,8),false,(196759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 375, 33, 22, 42, 380, 1],⟨areaIndex (3,7,9),true,(22929/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(22929/125000)⟩, ⟨areaIndex (1,4,8),false,(196759/500000)⟩, ⟨areaIndex (3,8,9),true,(1631/8000)⟩,
   ⟨areaIndex (2,5,8),false,(387011/1000000)⟩, ⟨areaIndex (1,2,8),false,(294069/500000)⟩, ⟨areaIndex (0,2,8),false,(88241/200000)⟩,
   ⟨areaIndex (2,3,4),false,(296907/1000000)⟩, ⟨areaIndex (3,4,5),false,(294743/1000000)⟩, ⟨areaIndex (2,3,5),false,(448837/500000)⟩,
   ⟨areaIndex (1,2,3),true,(230041/1000000)⟩, ⟨areaIndex (2,4,5),true,(703093/1000000)⟩, ⟨areaIndex (1,3,8),true,(352563/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[4, 376, 384, 36, 52, 17],⟨areaIndex (0,7,8),true,(98657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[5, 377, 385, 37, 12, 56],⟨areaIndex (3,7,8),true,(106273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[363, 34, 30, 387, 11, 385, 50],⟨areaIndex (2,3,8),true,(12833/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 376, 380, 0, 41, 18],⟨areaIndex (0,5,8),true,(2623/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 377, 381, 1, 12],⟨areaIndex (2,3,8),false,(262837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[365, 37, 382, 40, 24, 55, 415],⟨areaIndex (0,1,8),true,(60981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[366, 38, 383, 41, 12, 13],⟨areaIndex (3,4,8),false,(8089/40000)⟩⟩, .regular ⟨.polynomial 0,[6, 391],⟨areaIndex (0,1,4),true,(698507/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[380, 29],⟨areaIndex (0,4,9),true,(348173/500000)⟩⟩, .regular ⟨.polynomial 37,[385, 7],⟨areaIndex (2,3,5),true,(706123/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 408, 45],⟨areaIndex (0,2,4),true,(352793/500000)⟩⟩, .regular ⟨.polynomial 65,[34, 10, 387],⟨areaIndex (0,2,8),true,(64117/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(64117/200000)⟩, ⟨areaIndex (0,2,4),true,(352793/500000)⟩, ⟨areaIndex (2,3,5),true,(706123/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(348173/500000)⟩, ⟨areaIndex (0,1,4),true,(698507/1000000)⟩, ⟨areaIndex (3,4,8),false,(8089/40000)⟩,
   ⟨areaIndex (0,1,8),true,(60981/200000)⟩, ⟨areaIndex (2,3,8),false,(262837/500000)⟩, ⟨areaIndex (0,5,8),true,(2623/25000)⟩,
   ⟨areaIndex (2,3,8),true,(12833/40000)⟩, ⟨areaIndex (3,7,8),true,(106273/1000000)⟩, ⟨areaIndex (0,7,8),true,(98657/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 65,[17, 11, 388],⟨areaIndex (0,2,7),false,(62387/250000)⟩⟩, .regular ⟨.polynomial 40,[415, 9, 386],⟨areaIndex (0,3,5),true,(7273/25000)⟩⟩,
   .regular ⟨.polynomial 41,[417, 409, 14],⟨areaIndex (0,3,9),true,(46179/125000)⟩⟩, .regular ⟨.polynomial 66,[26, 43, 388],⟨areaIndex (1,3,5),true,(366299/500000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 400, 14],⟨areaIndex (1,3,8),true,(7061/20000)⟩⟩, .regular ⟨.polynomial 8,[36, 46, 6, 409, 37],⟨areaIndex (0,2,9),true,(11863/100000)⟩⟩,
   .regular ⟨.polynomial 70,[34, 28, 45, 24, 385],⟨areaIndex (3,4,5),true,(108083/1000000)⟩⟩, .regular ⟨.polynomial 12,[429, 9, 5, 32, 381],⟨areaIndex (0,2,5),true,(36143/250000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 393, 6, 397, 28],⟨areaIndex (0,5,8),true,(26349/250000)⟩⟩, .regular ⟨.polynomial 13,[45, 397, 44, 405, 380],⟨areaIndex (1,2,7),true,(93627/500000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 407, 420, 34, 380],⟨areaIndex (2,4,8),true,(294143/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 399, 11, 407, 27],⟨areaIndex (0,7,8),true,(49453/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(49453/500000)⟩, ⟨areaIndex (2,4,8),true,(294143/1000000)⟩, ⟨areaIndex (1,2,7),true,(93627/500000)⟩,
   ⟨areaIndex (0,5,8),true,(26349/250000)⟩, ⟨areaIndex (0,2,5),true,(36143/250000)⟩, ⟨areaIndex (3,4,5),true,(108083/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(11863/100000)⟩, ⟨areaIndex (1,3,8),true,(7061/20000)⟩, ⟨areaIndex (1,3,5),true,(366299/500000)⟩,
   ⟨areaIndex (0,3,9),true,(46179/125000)⟩, ⟨areaIndex (0,3,5),true,(7273/25000)⟩, ⟨areaIndex (0,2,7),false,(62387/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 14,[426, 409, 422, 7, 382],⟨areaIndex (3,4,8),true,(139527/1000000)⟩⟩, .regular ⟨.polynomial 47,[423, 53, 4, 410, 383],⟨areaIndex (4,5,8),true,(133163/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 399, 428, 403, 21],⟨areaIndex (0,5,8),true,(26519/250000)⟩⟩, .regular ⟨.polynomial 61,[10, 403, 411, 24, 31],⟨areaIndex (3,7,8),true,(106557/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 402, 19, 409, 393],⟨areaIndex (2,4,9),true,(96289/1000000)⟩⟩, .regular ⟨.polynomial 16,[42, 427, 406, 21, 41, 429, 396],⟨areaIndex (1,5,8),true,(36033/125000)⟩⟩,
   .regular ⟨.polynomial 16,[344, 397, 43, 428, 407, 22, 42],⟨areaIndex (0,4,5),false,(88613/200000)⟩⟩, .regular ⟨.polynomial 50,[40, 426, 412, 55, 423, 434, 18],⟨areaIndex (1,3,9),true,(217489/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 418, 415, 56, 48, 10, 399],⟨areaIndex (1,3,7),true,(155857/1000000)⟩⟩, .regular ⟨.polynomial 52,[49, 417, 431, 0, 435, 419, 26],⟨areaIndex (0,1,7),true,(263841/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[444, 410, 7, 12, 28, 412, 348],⟨areaIndex (0,2,7),true,(130591/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 411, 408, 13, 18, 413, 349],⟨areaIndex (2,3,7),true,(135923/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(135923/500000)⟩, ⟨areaIndex (0,2,7),true,(130591/1000000)⟩, ⟨areaIndex (0,1,7),true,(263841/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(155857/1000000)⟩, ⟨areaIndex (1,3,9),true,(217489/1000000)⟩, ⟨areaIndex (0,4,5),false,(88613/200000)⟩,
   ⟨areaIndex (1,5,8),true,(36033/125000)⟩, ⟨areaIndex (2,4,9),true,(96289/1000000)⟩, ⟨areaIndex (3,7,8),true,(106557/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(26519/250000)⟩, ⟨areaIndex (4,5,8),true,(133163/1000000)⟩, ⟨areaIndex (3,4,8),true,(139527/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 54,[7, 12, 27, 412, 18, 408, 403],⟨areaIndex (7,8,9),true,(12097/125000)⟩⟩, .regular ⟨.polynomial 24,[406, 29, 404],⟨areaIndex (1,2,4),false,(738787/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 43, 50],⟨areaIndex (0,1,2),true,(234401/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 442, 3],⟨areaIndex (0,2,3),true,(495437/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 16, 416],⟨areaIndex (0,2,8),true,(322497/1000000)⟩⟩, .regular ⟨.polynomial 27,[443, 439, 16],⟨areaIndex (0,3,4),true,(325527/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[444, 15, 415],⟨areaIndex (0,3,5),true,(73019/250000)⟩⟩, .regular ⟨.polynomial 71,[55, 44, 20],⟨areaIndex (1,2,4),true,(135663/500000)⟩⟩,
   .regular ⟨.polynomial 67,[56, 14, 47],⟨areaIndex (1,2,5),true,(135977/500000)⟩⟩, .regular ⟨.polynomial 29,[23, 429, 421],⟨areaIndex (1,2,8),true,(186627/500000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 430, 18],⟨areaIndex (1,3,8),true,(177707/500000)⟩⟩, .regular ⟨.polynomial 69,[24, 424, 21],⟨areaIndex (2,4,5),true,(353153/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(353153/500000)⟩, ⟨areaIndex (1,3,8),true,(177707/500000)⟩, ⟨areaIndex (1,2,8),true,(186627/500000)⟩,
   ⟨areaIndex (1,2,5),true,(135977/500000)⟩, ⟨areaIndex (1,2,4),true,(135663/500000)⟩, ⟨areaIndex (0,3,5),true,(73019/250000)⟩,
   ⟨areaIndex (0,3,4),true,(325527/1000000)⟩, ⟨areaIndex (0,2,8),true,(322497/1000000)⟩, ⟨areaIndex (0,2,3),true,(495437/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(234401/1000000)⟩, ⟨areaIndex (1,2,4),false,(738787/1000000)⟩, ⟨areaIndex (7,8,9),true,(12097/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 63,[9],⟨areaIndex (1,2,3),true,(234401/1000000)⟩⟩, .regular ⟨.polynomial 35,[30],⟨areaIndex (2,3,5),false,(891917/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40],⟨areaIndex (3,4,5),false,(293877/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(146847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[420, 437, 450, 46, 13, 419],⟨areaIndex (0,2,8),false,(220347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[421, 438, 451, 47, 422, 15],⟨areaIndex (1,2,8),false,(58779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[422, 439, 452, 48, 34, 9, 414],⟨areaIndex (2,5,8),false,(192723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[423, 440, 453, 49, 40, 23, 429],⟨areaIndex (3,8,9),true,(12801/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[423, 33, 454, 15, 424, 12],⟨areaIndex (1,4,8),false,(195389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 433, 33, 22, 42, 438, 1],⟨areaIndex (3,7,9),true,(18447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[4, 434, 442, 36, 52, 17],⟨areaIndex (0,7,8),true,(99267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[5, 435, 443, 37, 12, 56],⟨areaIndex (3,7,8),true,(53497/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(53497/500000)⟩, ⟨areaIndex (0,7,8),true,(99267/1000000)⟩, ⟨areaIndex (3,7,9),true,(18447/100000)⟩,
   ⟨areaIndex (1,4,8),false,(195389/500000)⟩, ⟨areaIndex (3,8,9),true,(12801/62500)⟩, ⟨areaIndex (2,5,8),false,(192723/500000)⟩,
   ⟨areaIndex (1,2,8),false,(58779/100000)⟩, ⟨areaIndex (0,2,8),false,(220347/500000)⟩, ⟨areaIndex (2,3,4),false,(146847/500000)⟩,
   ⟨areaIndex (3,4,5),false,(293877/1000000)⟩, ⟨areaIndex (2,3,5),false,(891917/1000000)⟩, ⟨areaIndex (1,2,3),true,(234401/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[421, 34, 30, 445, 11, 443, 50],⟨areaIndex (2,3,8),true,(64387/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 434, 438, 0, 41, 18],⟨areaIndex (0,5,8),true,(53219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 435, 439, 1, 12],⟨areaIndex (2,3,8),false,(519917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[423, 37, 440, 40, 24, 55, 473],⟨areaIndex (0,1,8),true,(76497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[424, 38, 441, 41, 12, 13],⟨areaIndex (3,4,8),false,(50211/250000)⟩⟩, .regular ⟨.polynomial 0,[6, 449],⟨areaIndex (0,1,4),true,(699117/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[438, 29],⟨areaIndex (0,4,9),true,(348313/500000)⟩⟩, .regular ⟨.polynomial 37,[443, 7],⟨areaIndex (2,3,5),true,(176711/250000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 466, 45],⟨areaIndex (0,2,4),true,(17741/25000)⟩⟩, .regular ⟨.polynomial 65,[34, 10, 445],⟨areaIndex (0,2,8),true,(161429/500000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 11, 446],⟨areaIndex (0,2,7),false,(248427/1000000)⟩⟩, .regular ⟨.polynomial 40,[473, 9, 444],⟨areaIndex (0,3,5),true,(146219/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(146219/500000)⟩, ⟨areaIndex (0,2,7),false,(248427/1000000)⟩, ⟨areaIndex (0,2,8),true,(161429/500000)⟩,
   ⟨areaIndex (0,2,4),true,(17741/25000)⟩, ⟨areaIndex (2,3,5),true,(176711/250000)⟩, ⟨areaIndex (0,4,9),true,(348313/500000)⟩,
   ⟨areaIndex (0,1,4),true,(699117/1000000)⟩, ⟨areaIndex (3,4,8),false,(50211/250000)⟩, ⟨areaIndex (0,1,8),true,(76497/250000)⟩,
   ⟨areaIndex (2,3,8),false,(519917/1000000)⟩, ⟨areaIndex (0,5,8),true,(53219/500000)⟩, ⟨areaIndex (2,3,8),true,(64387/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[475, 467, 14],⟨areaIndex (0,3,9),true,(37047/100000)⟩⟩, .regular ⟨.polynomial 66,[26, 43, 446],⟨areaIndex (1,3,5),true,(368339/500000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 458, 14],⟨areaIndex (1,3,8),true,(355851/1000000)⟩⟩, .regular ⟨.polynomial 8,[36, 46, 6, 467, 37],⟨areaIndex (0,2,9),true,(119881/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[34, 28, 45, 24, 443],⟨areaIndex (3,4,5),true,(113201/1000000)⟩⟩, .regular ⟨.polynomial 12,[487, 9, 5, 32, 439],⟨areaIndex (0,2,5),true,(36677/250000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 451, 6, 455, 28],⟨areaIndex (0,5,8),true,(53387/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 455, 44, 463, 438],⟨areaIndex (1,2,7),true,(37927/200000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 465, 478, 34, 438],⟨areaIndex (2,4,8),true,(74053/250000)⟩⟩, .regular ⟨.polynomial 60,[17, 457, 11, 465, 27],⟨areaIndex (0,7,8),true,(19899/200000)⟩⟩,
   .regular ⟨.polynomial 14,[484, 467, 480, 7, 440],⟨areaIndex (3,4,8),true,(28029/200000)⟩⟩, .regular ⟨.polynomial 47,[481, 53, 4, 468, 441],⟨areaIndex (4,5,8),true,(134347/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(134347/1000000)⟩, ⟨areaIndex (3,4,8),true,(28029/200000)⟩, ⟨areaIndex (0,7,8),true,(19899/200000)⟩,
   ⟨areaIndex (2,4,8),true,(74053/250000)⟩, ⟨areaIndex (1,2,7),true,(37927/200000)⟩, ⟨areaIndex (0,5,8),true,(53387/500000)⟩,
   ⟨areaIndex (0,2,5),true,(36677/250000)⟩, ⟨areaIndex (3,4,5),true,(113201/1000000)⟩, ⟨areaIndex (0,2,9),true,(119881/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(355851/1000000)⟩, ⟨areaIndex (1,3,5),true,(368339/500000)⟩, ⟨areaIndex (0,3,9),true,(37047/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 48,[14, 457, 486, 461, 21],⟨areaIndex (0,5,8),true,(107657/1000000)⟩⟩, .regular ⟨.polynomial 61,[10, 461, 469, 24, 31],⟨areaIndex (3,7,8),true,(107239/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 460, 19, 467, 451],⟨areaIndex (2,4,9),true,(9647/100000)⟩⟩, .regular ⟨.polynomial 50,[38, 482, 468, 53, 479, 490, 16],⟨areaIndex (1,3,9),true,(110667/500000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 474, 471, 54, 46, 8, 455],⟨areaIndex (1,3,7),true,(15773/100000)⟩⟩, .regular ⟨.polynomial 52,[47, 473, 487, 0, 491, 475, 24],⟨areaIndex (0,1,7),true,(266833/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[500, 466, 5, 10, 26, 468, 404],⟨areaIndex (0,2,7),true,(132091/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 467, 464, 11, 16, 469, 405],⟨areaIndex (2,3,7),true,(8557/31250)⟩⟩,
   .regular ⟨.polynomial 72,[53, 8, 48, 7, 26, 469, 459],⟨areaIndex (1,5,8),true,(29011/100000)⟩⟩, .regular ⟨.polynomial 54,[6, 11, 26, 469, 17, 465, 460],⟨areaIndex (7,8,9),true,(97023/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[463, 28, 461],⟨areaIndex (1,2,4),false,(738177/1000000)⟩⟩, .regular ⟨.polynomial 55,[31, 42, 49],⟨areaIndex (0,1,2),true,(59637/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(59637/250000)⟩, ⟨areaIndex (1,2,4),false,(738177/1000000)⟩, ⟨areaIndex (7,8,9),true,(97023/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(29011/100000)⟩, ⟨areaIndex (2,3,7),true,(8557/31250)⟩, ⟨areaIndex (0,2,7),true,(132091/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(266833/1000000)⟩, ⟨areaIndex (1,3,7),true,(15773/100000)⟩, ⟨areaIndex (1,3,9),true,(110667/500000)⟩,
   ⟨areaIndex (2,4,9),true,(9647/100000)⟩, ⟨areaIndex (3,7,8),true,(107239/1000000)⟩, ⟨areaIndex (0,5,8),true,(107657/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 56,[5, 499, 4],⟨areaIndex (0,2,3),true,(99783/200000)⟩⟩, .regular ⟨.polynomial 26,[6, 15, 473],⟨areaIndex (0,2,8),true,(162293/500000)⟩⟩,
   .regular ⟨.polynomial 27,[500, 496, 15],⟨areaIndex (0,3,4),true,(65229/200000)⟩⟩, .regular ⟨.polynomial 57,[501, 14, 472],⟨areaIndex (0,3,5),true,(293657/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[54, 43, 19],⟨areaIndex (1,2,4),true,(8709/31250)⟩⟩, .regular ⟨.polynomial 67,[55, 8, 46],⟨areaIndex (1,2,5),true,(138959/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 486, 478],⟨areaIndex (1,2,8),true,(75127/200000)⟩⟩, .regular ⟨.polynomial 58,[14, 487, 17],⟨areaIndex (1,3,8),true,(357969/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[23, 481, 20],⟨areaIndex (2,4,5),true,(709559/1000000)⟩⟩, .regular ⟨.polynomial 63,[9],⟨areaIndex (1,2,3),true,(59637/250000)⟩⟩,
   .regular ⟨.polynomial 35,[29],⟨areaIndex (2,3,5),false,(886799/1000000)⟩⟩, .regular ⟨.polynomial 35,[39],⟨areaIndex (3,4,5),false,(73289/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(73289/250000)⟩, ⟨areaIndex (2,3,5),false,(886799/1000000)⟩, ⟨areaIndex (1,2,3),true,(59637/250000)⟩,
   ⟨areaIndex (2,4,5),true,(709559/1000000)⟩, ⟨areaIndex (1,3,8),true,(357969/1000000)⟩, ⟨areaIndex (1,2,8),true,(75127/200000)⟩,
   ⟨areaIndex (1,2,5),true,(138959/500000)⟩, ⟨areaIndex (1,2,4),true,(8709/31250)⟩, ⟨areaIndex (0,3,5),true,(293657/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(65229/200000)⟩, ⟨areaIndex (0,2,8),true,(162293/500000)⟩, ⟨areaIndex (0,2,3),true,(99783/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(290441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[477, 494, 507, 45, 13, 476],⟨areaIndex (0,2,8),false,(27513/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[478, 495, 508, 46, 479, 15],⟨areaIndex (1,2,8),false,(293733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[479, 496, 509, 47, 38, 23, 485],⟨areaIndex (3,8,9),true,(205631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 488, 30, 21, 39, 493, 0],⟨areaIndex (3,7,9),true,(37083/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[2, 489, 497, 33, 49, 15],⟨areaIndex (0,7,8),true,(6239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[3, 490, 498, 34, 10, 53],⟨areaIndex (3,7,8),true,(107633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[476, 31, 22, 500, 9, 498, 47],⟨areaIndex (2,3,8),true,(322951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[9, 489, 493, 0, 38, 16],⟨areaIndex (0,5,8),true,(53887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 490, 494, 1, 10],⟨areaIndex (2,3,8),false,(514799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[478, 34, 495, 37, 22, 52, 528],⟨areaIndex (0,1,8),true,(307003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[479, 35, 496, 38, 10, 11],⟨areaIndex (3,4,8),false,(39993/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(39993/200000)⟩, ⟨areaIndex (0,1,8),true,(307003/1000000)⟩, ⟨areaIndex (2,3,8),false,(514799/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(53887/500000)⟩, ⟨areaIndex (2,3,8),true,(322951/1000000)⟩, ⟨areaIndex (3,7,8),true,(107633/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6239/62500)⟩, ⟨areaIndex (3,7,9),true,(37083/200000)⟩, ⟨areaIndex (3,8,9),true,(205631/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(293733/500000)⟩, ⟨areaIndex (0,2,8),false,(27513/62500)⟩, ⟨areaIndex (2,3,4),false,(290441/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 0,[6, 504],⟨areaIndex (0,1,4),true,(349837/500000)⟩⟩, .regular ⟨.polynomial 64,[493, 27],⟨areaIndex (0,4,9),true,(696873/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[498, 7],⟨areaIndex (2,3,5),true,(707483/1000000)⟩⟩, .regular ⟨.polynomial 65,[32, 9, 499],⟨areaIndex (0,2,8),true,(64983/200000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 10, 500],⟨areaIndex (0,2,7),false,(30923/125000)⟩⟩, .regular ⟨.polynomial 40,[527, 8, 498],⟨areaIndex (0,3,5),true,(146887/500000)⟩⟩,
   .regular ⟨.polynomial 41,[529, 521, 13],⟨areaIndex (0,3,9),true,(74283/200000)⟩⟩, .regular ⟨.polynomial 66,[23, 34, 500],⟨areaIndex (1,3,5),true,(741079/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[39, 512, 13],⟨areaIndex (1,3,8),true,(358363/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 512, 30, 28, 496],⟨areaIndex (1,3,4),true,(19709/100000)⟩⟩,
   .regular ⟨.polynomial 45,[498, 10, 528, 0, 515],⟨areaIndex (0,3,4),false,(502867/1000000)⟩⟩, .regular ⟨.polynomial 12,[541, 8, 5, 29, 493],⟨areaIndex (0,2,5),true,(18613/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(18613/125000)⟩, ⟨areaIndex (0,3,4),false,(502867/1000000)⟩, ⟨areaIndex (1,3,4),true,(19709/100000)⟩,
   ⟨areaIndex (1,3,8),true,(358363/1000000)⟩, ⟨areaIndex (1,3,5),true,(741079/1000000)⟩, ⟨areaIndex (0,3,9),true,(74283/200000)⟩,
   ⟨areaIndex (0,3,5),true,(146887/500000)⟩, ⟨areaIndex (0,2,7),false,(30923/125000)⟩, ⟨areaIndex (0,2,8),true,(64983/200000)⟩,
   ⟨areaIndex (2,3,5),true,(707483/1000000)⟩, ⟨areaIndex (0,4,9),true,(696873/1000000)⟩, ⟨areaIndex (0,1,4),true,(349837/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 46,[0, 505, 6, 509, 25],⟨areaIndex (0,5,8),true,(108041/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 509, 42, 517, 492],⟨areaIndex (1,2,7),true,(38359/200000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 519, 532, 31, 492],⟨areaIndex (2,4,8),true,(2981/10000)⟩⟩, .regular ⟨.polynomial 60,[16, 511, 11, 519, 24],⟨areaIndex (0,7,8),true,(100037/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[538, 521, 534, 7, 494],⟨areaIndex (3,4,8),true,(140699/1000000)⟩⟩, .regular ⟨.polynomial 47,[535, 44, 4, 522, 495],⟨areaIndex (4,5,8),true,(135593/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 511, 540, 515, 20],⟨areaIndex (0,5,8),true,(109099/1000000)⟩⟩, .regular ⟨.polynomial 50,[33, 534, 520, 49, 531, 542, 14],⟨areaIndex (1,3,9),true,(224951/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 526, 523, 50, 41, 6, 507],⟨areaIndex (1,3,7),true,(159431/1000000)⟩⟩, .regular ⟨.polynomial 52,[42, 525, 539, 0, 543, 527, 21],⟨areaIndex (0,1,7),true,(67271/250000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 518, 527, 51, 540, 8, 500],⟨areaIndex (2,4,7),true,(284273/1000000)⟩⟩, .regular ⟨.polynomial 62,[553, 519, 4, 9, 24, 521, 457],⟨areaIndex (0,2,7),true,(133477/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(133477/1000000)⟩, ⟨areaIndex (2,4,7),true,(284273/1000000)⟩, ⟨areaIndex (0,1,7),true,(67271/250000)⟩,
   ⟨areaIndex (1,3,7),true,(159431/1000000)⟩, ⟨areaIndex (1,3,9),true,(224951/1000000)⟩, ⟨areaIndex (0,5,8),true,(109099/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(135593/1000000)⟩, ⟨areaIndex (3,4,8),true,(140699/1000000)⟩, ⟨areaIndex (0,7,8),true,(100037/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2981/10000)⟩, ⟨areaIndex (1,2,7),true,(38359/200000)⟩, ⟨areaIndex (0,5,8),true,(108041/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 53,[16, 520, 517, 10, 15, 522, 458],⟨areaIndex (2,3,7),true,(137881/500000)⟩⟩, .regular ⟨.polynomial 72,[49, 7, 44, 6, 24, 522, 512],⟨areaIndex (1,5,8),true,(29261/100000)⟩⟩,
   .regular ⟨.polynomial 24,[515, 25, 513],⟨areaIndex (1,2,4),false,(36881/50000)⟩⟩, .regular ⟨.polynomial 55,[28, 37, 44],⟨areaIndex (0,1,2),true,(24243/100000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 546, 13],⟨areaIndex (0,2,4),true,(143203/200000)⟩⟩, .regular ⟨.polynomial 27,[551, 547, 12],⟨areaIndex (0,3,4),true,(326699/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[552, 11, 523],⟨areaIndex (0,3,5),true,(295099/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 535, 527],⟨areaIndex (1,2,8),true,(75559/200000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 524, 523],⟨areaIndex (4,5,7),true,(321593/1000000)⟩⟩, .regular ⟨.polynomial 63,[5],⟨areaIndex (1,2,3),true,(24243/100000)⟩⟩,
   .regular ⟨.polynomial 35,[31],⟨areaIndex (3,4,5),false,(292517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[523, 540, 553, 36, 7, 522],⟨areaIndex (0,2,8),false,(439753/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(439753/1000000)⟩, ⟨areaIndex (3,4,5),false,(292517/1000000)⟩, ⟨areaIndex (1,2,3),true,(24243/100000)⟩,
   ⟨areaIndex (4,5,7),true,(321593/1000000)⟩, ⟨areaIndex (1,2,8),true,(75559/200000)⟩, ⟨areaIndex (0,3,5),true,(295099/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(326699/1000000)⟩, ⟨areaIndex (0,2,4),true,(143203/200000)⟩, ⟨areaIndex (0,1,2),true,(24243/100000)⟩,
   ⟨areaIndex (1,2,4),false,(36881/50000)⟩, ⟨areaIndex (1,5,8),true,(29261/100000)⟩, ⟨areaIndex (2,3,7),true,(137881/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[524, 541, 554, 37, 525, 9],⟨areaIndex (1,2,8),false,(587171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[525, 542, 555, 38, 30, 17, 531],⟨areaIndex (3,8,9),true,(51597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 534, 22, 14, 31, 539, 0],⟨areaIndex (3,7,9),true,(23287/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[2, 535, 543, 25, 38, 10, 557],⟨areaIndex (0,4,7),true,(143883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[521, 22, 14, 545, 6, 543, 37],⟨areaIndex (2,3,8),true,(4049/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[521, 23, 538, 26, 13, 40, 571],⟨areaIndex (0,1,8),true,(153991/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(153991/500000)⟩, ⟨areaIndex (2,3,8),true,(4049/12500)⟩, ⟨areaIndex (0,4,7),true,(143883/500000)⟩,
   ⟨areaIndex (3,7,9),true,(23287/125000)⟩, ⟨areaIndex (3,8,9),true,(51597/250000)⟩, ⟨areaIndex (1,2,8),false,(587171/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(24243/100000)⟩, ⟨areaIndex (0,1,4),true,(349837/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(67271/250000)⟩, ⟨areaIndex (0,1,8),true,(153991/500000)⟩, ⟨areaIndex (0,3,4),true,(326699/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(502867/1000000)⟩, ⟨areaIndex (0,3,5),true,(295099/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(74283/200000)⟩, ⟨areaIndex (0,4,7),true,(143883/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(696873/1000000)⟩, ⟨areaIndex (0,5,8),true,(109099/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(36881/50000)⟩, ⟨areaIndex (1,2,7),true,(38359/200000)⟩, ⟨areaIndex (1,2,8),true,(75559/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(224951/1000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(29261/100000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(707483/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(137881/500000)⟩, ⟨areaIndex (2,3,8),true,(4049/12500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(284273/1000000)⟩, ⟨areaIndex (2,4,8),true,(2981/10000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(292517/1000000)⟩, ⟨areaIndex (3,4,8),true,(140699/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(23287/125000)⟩, ⟨areaIndex (3,8,9),true,(51597/250000)⟩,
   ⟨areaIndex (4,5,7),true,(321593/1000000)⟩, ⟨areaIndex (4,5,8),true,(135593/1000000)⟩]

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
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmpStage0
