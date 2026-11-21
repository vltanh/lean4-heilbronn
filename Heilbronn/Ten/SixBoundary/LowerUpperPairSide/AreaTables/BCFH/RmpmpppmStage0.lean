module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1356819391/1562500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩,
   ⟨areaIndex (2,3,4),false,(71171/125000)⟩, ⟨areaIndex (1,5,9),false,(2419227881/2500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(884409510097/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(142784454259/200000000000)⟩, ⟨areaIndex (0,1,3),false,(825054224947/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1356819391/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119993903/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (2419227881/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (884409510097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142784454259/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (825054224947/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 7 1 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,2,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 5 0 3 7 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 0 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (0,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 40, 21],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 31, 16],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 26, 22],⟨areaIndex (3,5,7),false,(12093/15625)⟩⟩, .regular ⟨.polynomial 3,[55, 25, 51, 38, 10],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 22, 51, 25, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 21, 28, 22, 8],⟨areaIndex (3,5,9),true,(128547/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 31, 49, 2, 11],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩, .regular ⟨.polynomial 7,[3, 22, 39, 26, 9],⟨areaIndex (1,5,8),true,(3307/15625)⟩⟩,
   .regular ⟨.polynomial 8,[30, 23, 27, 25, 10],⟨areaIndex (4,5,8),true,(11783/125000)⟩⟩, .regular ⟨.polynomial 9,[34, 46, 3, 56, 32, 48, 9],⟨areaIndex (0,3,7),true,(98053/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 28, 25, 44, 40, 30, 8],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 26, 23, 36, 29, 28, 8],⟨areaIndex (2,4,8),true,(107211/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(107211/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (0,3,7),true,(98053/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11783/125000)⟩, ⟨areaIndex (1,5,8),true,(3307/15625)⟩, ⟨areaIndex (0,2,5),true,(11763/125000)⟩,
   ⟨areaIndex (3,5,9),true,(128547/1000000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,7),false,(12093/15625)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 23, 29, 30, 37, 24, 13],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 13,[45, 50, 56, 40, 64, 27, 23],⟨areaIndex (5,7,9),true,(120159/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 4, 3],⟨areaIndex (0,2,3),true,(175713/500000)⟩⟩, .regular ⟨.polynomial 15,[22, 62, 10],⟨areaIndex (0,4,7),false,(341677/500000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 56, 4],⟨areaIndex (0,2,8),false,(340683/500000)⟩⟩, .regular ⟨.polynomial 17,[48, 45, 4],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 5, 29],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 19,[10, 31, 30],⟨areaIndex (4,5,7),true,(35033/125000)⟩⟩,
   .regular ⟨.polynomial 20,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[33, 54, 13, 73, 68, 56, 46],⟨areaIndex (2,7,9),true,(22793/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(22793/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,7),true,(35033/125000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩,
   ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (0,2,8),false,(340683/500000)⟩, ⟨areaIndex (0,4,7),false,(341677/500000)⟩,
   ⟨areaIndex (0,2,3),true,(175713/500000)⟩, ⟨areaIndex (5,7,9),true,(120159/1000000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[33, 51, 61, 74, 66, 6, 37],⟨areaIndex (3,7,8),true,(117557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[8, 43, 63, 72, 74, 13],⟨areaIndex (2,4,7),true,(109357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[10, 38, 64, 66, 75, 0],⟨areaIndex (2,4,8),true,(109331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[32, 42, 19, 9, 63, 52],⟨areaIndex (2,3,8),true,(41209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[33, 43, 20, 10, 24, 7],⟨areaIndex (2,5,8),false,(554303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 10, 49, 18, 8],⟨areaIndex (3,5,7),false,(653627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[9, 11, 50, 19, 31, 8],⟨areaIndex (4,5,7),false,(333341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 46, 50, 3, 24, 74],⟨areaIndex (0,5,8),true,(95471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 47, 51, 4, 68, 37],⟨areaIndex (1,3,8),false,(574523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 48, 52, 5, 12],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[13, 49, 53, 6, 56, 51],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[36, 15, 55, 9, 12, 13],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩,
   ⟨areaIndex (1,3,8),false,(574523/1000000)⟩, ⟨areaIndex (0,5,8),true,(95471/1000000)⟩, ⟨areaIndex (4,5,7),false,(333341/500000)⟩,
   ⟨areaIndex (3,5,7),false,(653627/1000000)⟩, ⟨areaIndex (2,5,8),false,(554303/1000000)⟩, ⟨areaIndex (2,3,8),true,(41209/200000)⟩,
   ⟨areaIndex (2,4,8),true,(109331/1000000)⟩, ⟨areaIndex (2,4,7),true,(109357/1000000)⟩, ⟨areaIndex (3,7,8),true,(117557/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[37, 1, 55, 9, 13, 14],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[38, 2, 56, 10, 60, 53, 31],⟨areaIndex (3,8,9),true,(1522/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 49, 56, 58, 60, 11],⟨areaIndex (2,4,7),true,(134781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 50, 57, 59, 62, 33, 1],⟨areaIndex (3,7,9),true,(99703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[9, 51, 52, 5, 62, 1],⟨areaIndex (2,4,8),true,(5849/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[10, 52, 53, 6, 57, 35, 1],⟨areaIndex (3,8,9),true,(98961/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 17],⟨areaIndex (2,3,5),true,(717407/1000000)⟩⟩, .regular ⟨.polynomial 23,[90, 80, 19],⟨areaIndex (0,2,9),true,(59993/200000)⟩⟩,
   .regular ⟨.polynomial 24,[86, 12, 59],⟨areaIndex (0,3,5),true,(281471/1000000)⟩⟩, .regular ⟨.polynomial 25,[79, 74, 6],⟨areaIndex (1,2,4),true,(320781/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 74, 21],⟨areaIndex (1,3,8),true,(303557/1000000)⟩⟩, .regular ⟨.polynomial 27,[67, 23, 33],⟨areaIndex (2,5,9),true,(81781/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(81781/250000)⟩, ⟨areaIndex (1,3,8),true,(303557/1000000)⟩, ⟨areaIndex (1,2,4),true,(320781/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(281471/1000000)⟩, ⟨areaIndex (0,2,9),true,(59993/200000)⟩, ⟨areaIndex (2,3,5),true,(717407/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(98961/1000000)⟩, ⟨areaIndex (2,4,8),true,(5849/50000)⟩, ⟨areaIndex (3,7,9),true,(99703/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(134781/1000000)⟩, ⟨areaIndex (3,8,9),true,(1522/15625)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[63, 23, 59],⟨areaIndex (3,5,7),true,(303557/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 61, 60],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[102, 72, 43, 4, 57],⟨areaIndex (1,2,5),true,(107453/1000000)⟩⟩, .regular ⟨.polynomial 30,[77, 3, 74, 73, 30],⟨areaIndex (2,4,9),true,(113871/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[74, 70, 11, 72, 23],⟨areaIndex (2,4,7),true,(2126/15625)⟩⟩, .regular ⟨.polynomial 32,[38, 69, 97, 76, 30],⟨areaIndex (0,3,9),true,(479/2500)⟩⟩,
   .regular ⟨.polynomial 5,[11, 70, 77, 71, 31],⟨areaIndex (3,5,9),true,(2463/10000)⟩⟩, .regular ⟨.polynomial 6,[106, 12, 10, 4, 60],⟨areaIndex (0,2,5),true,(48963/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 71, 88, 75, 35],⟨areaIndex (1,5,8),true,(224497/1000000)⟩⟩, .regular ⟨.polynomial 33,[47, 86, 98, 88, 21],⟨areaIndex (0,1,7),true,(32027/250000)⟩⟩,
   .regular ⟨.polynomial 34,[89, 5, 87, 47, 22],⟨areaIndex (1,2,7),true,(50359/500000)⟩⟩, .regular ⟨.polynomial 35,[90, 9, 88, 10, 23],⟨areaIndex (1,5,7),true,(20023/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(20023/100000)⟩, ⟨areaIndex (1,2,7),true,(50359/500000)⟩, ⟨areaIndex (0,1,7),true,(32027/250000)⟩,
   ⟨areaIndex (1,5,8),true,(224497/1000000)⟩, ⟨areaIndex (0,2,5),true,(48963/500000)⟩, ⟨areaIndex (3,5,9),true,(2463/10000)⟩,
   ⟨areaIndex (0,3,9),true,(479/2500)⟩, ⟨areaIndex (2,4,7),true,(2126/15625)⟩, ⟨areaIndex (2,4,9),true,(113871/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(107453/1000000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩, ⟨areaIndex (3,5,7),true,(303557/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[106, 75, 102, 79, 26],⟨areaIndex (0,5,8),true,(48499/500000)⟩⟩, .regular ⟨.polynomial 37,[103, 73, 101, 36, 24],⟨areaIndex (0,7,8),true,(46811/500000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 113, 99, 94, 8, 2, 66],⟨areaIndex (0,3,7),true,(115923/1000000)⟩⟩, .regular ⟨.polynomial 39,[79, 4, 11, 94, 86, 92, 40],⟨areaIndex (1,7,9),true,(46741/500000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 79, 76, 21, 82, 81, 34],⟨areaIndex (2,4,8),true,(67333/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 102, 20, 41, 9, 25, 73],⟨areaIndex (5,7,9),true,(30687/250000)⟩⟩,
   .regular ⟨.polynomial 41,[108, 5, 81],⟨areaIndex (0,3,5),true,(141499/500000)⟩⟩, .regular ⟨.polynomial 42,[107, 5, 79],⟨areaIndex (0,4,7),true,(139811/500000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 96, 86],⟨areaIndex (1,2,8),true,(143359/500000)⟩⟩, .regular ⟨.polynomial 44,[74, 22, 84],⟨areaIndex (1,5,8),false,(296807/500000)⟩⟩,
   .regular ⟨.polynomial 45,[71, 17, 90],⟨areaIndex (4,5,7),false,(652513/1000000)⟩⟩, .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 42] ⟨areaIndex (1,2,5),true,(65681/500000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(65681/500000)⟩, ⟨areaIndex (4,5,7),false,(652513/1000000)⟩, ⟨areaIndex (1,5,8),false,(296807/500000)⟩,
   ⟨areaIndex (1,2,8),true,(143359/500000)⟩, ⟨areaIndex (0,4,7),true,(139811/500000)⟩, ⟨areaIndex (0,3,5),true,(141499/500000)⟩,
   ⟨areaIndex (5,7,9),true,(30687/250000)⟩, ⟨areaIndex (2,4,8),true,(67333/500000)⟩, ⟨areaIndex (1,7,9),true,(46741/500000)⟩,
   ⟨areaIndex (0,3,7),true,(115923/1000000)⟩, ⟨areaIndex (0,7,8),true,(46811/500000)⟩, ⟨areaIndex (0,5,8),true,(48499/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 39] ⟨areaIndex (1,2,3),true,(25139/200000)⟩, .regular ⟨.polynomial 20,[30],⟨areaIndex (3,4,5),false,(282593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[84, 105, 11, 16, 30, 107, 97],⟨areaIndex (2,7,9),true,(116329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[84, 11, 112, 17, 117, 28, 33],⟨areaIndex (3,7,8),true,(60749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[82, 1, 113, 123, 9, 33, 21],⟨areaIndex (3,5,7),true,(157791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[82, 92, 20, 30, 4, 34],⟨areaIndex (2,3,8),true,(231741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[83, 93, 21, 31, 6, 57],⟨areaIndex (2,5,8),false,(106283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[58, 94, 98, 1, 23, 12],⟨areaIndex (0,5,8),true,(97093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[59, 95, 99, 2, 7, 85],⟨areaIndex (1,3,8),false,(571171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[60, 96, 100, 3, 9, 113],⟨areaIndex (1,5,8),true,(56737/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[83, 32, 102, 29, 59, 8],⟨areaIndex (3,4,7),false,(270107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[84, 48, 102, 18, 60, 9],⟨areaIndex (3,4,8),false,(205583/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(205583/1000000)⟩, ⟨areaIndex (3,4,7),false,(270107/1000000)⟩, ⟨areaIndex (1,5,8),true,(56737/250000)⟩,
   ⟨areaIndex (1,3,8),false,(571171/1000000)⟩, ⟨areaIndex (0,5,8),true,(97093/1000000)⟩, ⟨areaIndex (2,5,8),false,(106283/200000)⟩,
   ⟨areaIndex (2,3,8),true,(231741/1000000)⟩, ⟨areaIndex (3,5,7),true,(157791/500000)⟩, ⟨areaIndex (3,7,8),true,(60749/500000)⟩,
   ⟨areaIndex (2,7,9),true,(116329/1000000)⟩, ⟨areaIndex (3,4,5),false,(282593/1000000)⟩, ⟨areaIndex (1,2,3),true,(25139/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[85, 49, 103, 19, 107, 100, 29],⟨areaIndex (3,8,9),true,(116417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 96, 103, 105, 42, 7],⟨areaIndex (2,3,7),true,(33221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 97, 104, 106, 108, 21],⟨areaIndex (2,4,7),true,(7251/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 98, 105, 107, 110, 32, 2],⟨areaIndex (3,7,9),true,(61963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[17, 99, 100, 53, 104, 33, 0],⟨areaIndex (3,8,9),true,(119577/1000000)⟩⟩, .regular ⟨.polynomial 22,[107, 13],⟨areaIndex (2,3,5),true,(180337/250000)⟩⟩,
   .regular ⟨.polynomial 48,[137, 27, 4],⟨areaIndex (0,2,3),true,(93757/250000)⟩⟩, .regular ⟨.polynomial 23,[138, 128, 16],⟨areaIndex (0,2,9),true,(302329/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 12, 107],⟨areaIndex (0,3,5),true,(283093/1000000)⟩⟩, .regular ⟨.polynomial 26,[124, 121, 17],⟨areaIndex (1,3,8),true,(153749/500000)⟩⟩,
   .regular ⟨.polynomial 2,[73, 8, 114],⟨areaIndex (3,5,7),false,(129579/200000)⟩⟩, .regular ⟨.polynomial 49,[96, 8, 115],⟨areaIndex (4,5,7),false,(643557/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(643557/1000000)⟩, ⟨areaIndex (3,5,7),false,(129579/200000)⟩, ⟨areaIndex (1,3,8),true,(153749/500000)⟩,
   ⟨areaIndex (0,3,5),true,(283093/1000000)⟩, ⟨areaIndex (0,2,9),true,(302329/1000000)⟩, ⟨areaIndex (0,2,3),true,(93757/250000)⟩,
   ⟨areaIndex (2,3,5),true,(180337/250000)⟩, ⟨areaIndex (3,8,9),true,(119577/1000000)⟩, ⟨areaIndex (3,7,9),true,(61963/500000)⟩,
   ⟨areaIndex (2,4,7),true,(7251/50000)⟩, ⟨areaIndex (2,3,7),true,(33221/200000)⟩, ⟨areaIndex (3,8,9),true,(116417/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[116, 21, 30],⟨areaIndex (2,5,9),true,(332077/1000000)⟩⟩, .regular ⟨.polynomial 30,[123, 0, 120, 119, 76],⟨areaIndex (2,4,9),true,(114517/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 116, 20, 118, 19],⟨areaIndex (2,3,7),true,(83397/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 115, 143, 122, 76],⟨areaIndex (0,3,9),true,(198773/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 116, 123, 117, 77],⟨areaIndex (3,5,9),true,(247497/1000000)⟩⟩, .regular ⟨.polynomial 6,[152, 11, 8, 29, 106],⟨areaIndex (0,2,5),true,(26327/250000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 117, 9, 121, 81],⟨areaIndex (0,5,8),true,(97879/1000000)⟩⟩, .regular ⟨.polynomial 33,[40, 132, 35, 134, 20],⟨areaIndex (0,1,7),true,(136189/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[135, 17, 133, 5, 21],⟨areaIndex (1,2,7),true,(671/6250)⟩⟩, .regular ⟨.polynomial 35,[136, 55, 134, 28, 22],⟨areaIndex (1,5,7),true,(207049/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[148, 118, 146, 30, 22],⟨areaIndex (0,7,8),true,(12129/125000)⟩⟩, .regular ⟨.polynomial 38,[19, 158, 144, 139, 7, 1, 111],⟨areaIndex (0,3,7),true,(7571/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(7571/62500)⟩, ⟨areaIndex (0,7,8),true,(12129/125000)⟩, ⟨areaIndex (1,5,7),true,(207049/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(671/6250)⟩, ⟨areaIndex (0,1,7),true,(136189/1000000)⟩, ⟨areaIndex (0,5,8),true,(97879/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(26327/250000)⟩, ⟨areaIndex (3,5,9),true,(247497/1000000)⟩, ⟨areaIndex (0,3,9),true,(198773/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(83397/500000)⟩, ⟨areaIndex (2,4,9),true,(114517/1000000)⟩, ⟨areaIndex (2,5,9),true,(332077/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[124, 3, 10, 139, 131, 137, 85],⟨areaIndex (1,7,9),true,(95697/1000000)⟩⟩, .regular ⟨.polynomial 10,[141, 127, 124, 4, 15, 129, 39],⟨areaIndex (2,3,7),true,(173721/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 125, 122, 20, 128, 127, 15],⟨areaIndex (2,4,8),true,(137709/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 148, 18, 36, 9, 23, 119],⟨areaIndex (5,7,9),true,(25569/200000)⟩⟩,
   .regular ⟨.polynomial 14,[159, 4, 2],⟨areaIndex (0,2,3),true,(387857/1000000)⟩⟩, .regular ⟨.polynomial 41,[155, 10, 128],⟨areaIndex (0,3,5),true,(283879/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[154, 7, 126],⟨areaIndex (0,4,7),true,(35379/125000)⟩⟩, .regular ⟨.polynomial 43,[10, 143, 133],⟨areaIndex (1,2,8),true,(3667/12500)⟩⟩,
   .regular ⟨.polynomial 44,[121, 22, 131],⟨areaIndex (1,5,8),false,(589673/1000000)⟩⟩, .regular ⟨.polynomial 52,[96, 7, 137],⟨areaIndex (3,5,7),false,(640279/1000000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 39] ⟨areaIndex (1,2,5),true,(140969/1000000)⟩, .support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 38] ⟨areaIndex (1,2,3),true,(4049/31250)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(4049/31250)⟩, ⟨areaIndex (1,2,5),true,(140969/1000000)⟩, ⟨areaIndex (3,5,7),false,(640279/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(589673/1000000)⟩, ⟨areaIndex (1,2,8),true,(3667/12500)⟩, ⟨areaIndex (0,4,7),true,(35379/125000)⟩,
   ⟨areaIndex (0,3,5),true,(283879/1000000)⟩, ⟨areaIndex (0,2,3),true,(387857/1000000)⟩, ⟨areaIndex (5,7,9),true,(25569/200000)⟩,
   ⟨areaIndex (2,4,8),true,(137709/1000000)⟩, ⟨areaIndex (2,3,7),true,(173721/1000000)⟩, ⟨areaIndex (1,7,9),true,(95697/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[30],⟨areaIndex (3,4,5),false,(69663/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[131, 152, 13, 17, 29, 154, 144],⟨areaIndex (2,7,9),true,(23319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[131, 13, 159, 18, 164, 28, 33],⟨areaIndex (3,7,8),true,(126011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[129, 1, 160, 170, 9, 33, 22],⟨areaIndex (3,5,7),true,(79277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[129, 139, 42, 30, 4, 34],⟨areaIndex (2,3,8),true,(29523/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[130, 140, 43, 31, 6, 104],⟨areaIndex (2,5,8),false,(263451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[105, 141, 145, 1, 24, 12],⟨areaIndex (0,5,8),true,(98121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[106, 142, 146, 2, 7, 132],⟨areaIndex (1,3,8),false,(285387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[107, 143, 147, 3, 9, 160],⟨areaIndex (1,5,8),true,(227933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[108, 144, 148, 4, 106, 8],⟨areaIndex (3,4,8),false,(204751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[131, 80, 150, 43, 107, 9],⟨areaIndex (3,4,7),false,(269221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 142, 149, 151, 153, 20],⟨areaIndex (2,4,7),true,(146799/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(146799/1000000)⟩, ⟨areaIndex (3,4,7),false,(269221/1000000)⟩, ⟨areaIndex (3,4,8),false,(204751/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(227933/1000000)⟩, ⟨areaIndex (1,3,8),false,(285387/500000)⟩, ⟨areaIndex (0,5,8),true,(98121/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(263451/500000)⟩, ⟨areaIndex (2,3,8),true,(29523/125000)⟩, ⟨areaIndex (3,5,7),true,(79277/250000)⟩,
   ⟨areaIndex (3,7,8),true,(126011/1000000)⟩, ⟨areaIndex (2,7,9),true,(23319/200000)⟩, ⟨areaIndex (3,4,5),false,(69663/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 143, 150, 152, 155, 31, 43],⟨areaIndex (3,7,9),true,(781/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[37, 144, 145, 98, 149, 32, 0],⟨areaIndex (3,8,9),true,(3007/25000)⟩⟩,
   .regular ⟨.polynomial 22,[152, 11],⟨areaIndex (2,3,5),true,(725861/1000000)⟩⟩, .regular ⟨.polynomial 23,[182, 172, 13],⟨areaIndex (0,2,9),true,(60519/200000)⟩⟩,
   .regular ⟨.polynomial 24,[178, 9, 151],⟨areaIndex (0,3,5),true,(284121/1000000)⟩⟩, .regular ⟨.polynomial 26,[168, 165, 14],⟨areaIndex (1,3,8),true,(312011/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[139, 6, 158],⟨areaIndex (4,5,7),false,(320889/500000)⟩⟩, .regular ⟨.polynomial 27,[159, 17, 27],⟨areaIndex (2,5,9),true,(2109/6250)⟩⟩,
   .regular ⟨.polynomial 30,[166, 0, 163, 162, 119],⟨areaIndex (2,4,9),true,(115217/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 157, 185, 164, 118],⟨areaIndex (0,3,9),true,(12667/62500)⟩⟩,
   .regular ⟨.polynomial 5,[7, 158, 165, 159, 119],⟨areaIndex (3,5,9),true,(248869/1000000)⟩⟩, .regular ⟨.polynomial 6,[194, 8, 6, 24, 148],⟨areaIndex (0,2,5),true,(869/8000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(869/8000)⟩, ⟨areaIndex (3,5,9),true,(248869/1000000)⟩, ⟨areaIndex (0,3,9),true,(12667/62500)⟩,
   ⟨areaIndex (2,4,9),true,(115217/1000000)⟩, ⟨areaIndex (2,5,9),true,(2109/6250)⟩, ⟨areaIndex (4,5,7),false,(320889/500000)⟩,
   ⟨areaIndex (1,3,8),true,(312011/1000000)⟩, ⟨areaIndex (0,3,5),true,(284121/1000000)⟩, ⟨areaIndex (0,2,9),true,(60519/200000)⟩,
   ⟨areaIndex (2,3,5),true,(725861/1000000)⟩, ⟨areaIndex (3,8,9),true,(3007/25000)⟩, ⟨areaIndex (3,7,9),true,(781/6250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[0, 159, 7, 163, 123],⟨areaIndex (0,5,8),true,(19707/200000)⟩⟩, .regular ⟨.polynomial 33,[37, 174, 30, 176, 14],⟨areaIndex (0,1,7),true,(4363/31250)⟩⟩,
   .regular ⟨.polynomial 34,[177, 14, 175, 36, 15],⟨areaIndex (1,2,7),true,(346/3125)⟩⟩, .regular ⟨.polynomial 35,[178, 97, 176, 23, 16],⟨areaIndex (1,5,7),true,(208257/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[190, 160, 188, 25, 18],⟨areaIndex (0,7,8),true,(99477/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 200, 186, 181, 7, 1, 153],⟨areaIndex (0,3,7),true,(122323/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[166, 3, 9, 181, 173, 179, 127],⟨areaIndex (1,7,9),true,(96931/1000000)⟩⟩, .regular ⟨.polynomial 10,[183, 169, 166, 4, 13, 171, 34],⟨areaIndex (2,3,7),true,(44031/250000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 167, 164, 17, 170, 169, 34],⟨areaIndex (2,4,8),true,(140261/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 190, 16, 31, 9, 20, 161],⟨areaIndex (5,7,9),true,(32283/250000)⟩⟩,
   .regular ⟨.polynomial 14,[201, 4, 2],⟨areaIndex (0,2,3),true,(391447/1000000)⟩⟩, .regular ⟨.polynomial 41,[197, 10, 170],⟨areaIndex (0,3,5),true,(56907/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(56907/200000)⟩, ⟨areaIndex (0,2,3),true,(391447/1000000)⟩, ⟨areaIndex (5,7,9),true,(32283/250000)⟩,
   ⟨areaIndex (2,4,8),true,(140261/1000000)⟩, ⟨areaIndex (2,3,7),true,(44031/250000)⟩, ⟨areaIndex (1,7,9),true,(96931/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(122323/1000000)⟩, ⟨areaIndex (0,7,8),true,(99477/1000000)⟩, ⟨areaIndex (1,5,7),true,(208257/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(346/3125)⟩, ⟨areaIndex (0,1,7),true,(4363/31250)⟩, ⟨areaIndex (0,5,8),true,(19707/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[196, 7, 168],⟨areaIndex (0,4,7),true,(285477/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 185, 175],⟨areaIndex (1,2,8),true,(3709/12500)⟩⟩,
   .regular ⟨.polynomial 44,[163, 20, 173],⟨areaIndex (1,5,8),false,(14629/25000)⟩⟩, .regular ⟨.polynomial 52,[138, 7, 179],⟨areaIndex (3,5,7),false,(159469/250000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 34] ⟨areaIndex (1,2,5),true,(35973/250000)⟩, .support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 33] ⟨areaIndex (1,2,3),true,(131167/1000000)⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(274139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[173, 194, 13, 17, 27, 196, 186],⟨areaIndex (2,7,9),true,(933/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[173, 13, 201, 18, 206, 26, 30],⟨areaIndex (3,7,8),true,(7929/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[171, 1, 202, 212, 9, 30, 22],⟨areaIndex (3,5,7),true,(159391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[171, 181, 37, 28, 4, 31],⟨areaIndex (2,3,8),true,(60261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[172, 182, 38, 29, 6, 146],⟨areaIndex (2,5,8),false,(261247/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(261247/500000)⟩, ⟨areaIndex (2,3,8),true,(60261/250000)⟩, ⟨areaIndex (3,5,7),true,(159391/500000)⟩,
   ⟨areaIndex (3,7,8),true,(7929/62500)⟩, ⟨areaIndex (2,7,9),true,(933/8000)⟩, ⟨areaIndex (3,4,5),false,(274139/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(131167/1000000)⟩, ⟨areaIndex (1,2,5),true,(35973/250000)⟩, ⟨areaIndex (3,5,7),false,(159469/250000)⟩,
   ⟨areaIndex (1,5,8),false,(14629/25000)⟩, ⟨areaIndex (1,2,8),true,(3709/12500)⟩, ⟨areaIndex (0,4,7),true,(285477/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[147, 183, 187, 1, 24, 12],⟨areaIndex (0,5,8),true,(98663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[148, 184, 188, 2, 7, 174],⟨areaIndex (1,3,8),false,(57061/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[149, 185, 189, 3, 9, 202],⟨areaIndex (1,5,8),true,(228233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[150, 186, 190, 4, 148, 8],⟨areaIndex (3,4,8),false,(40681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[173, 122, 192, 40, 149, 9],⟨areaIndex (3,4,7),false,(134207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 184, 191, 193, 195, 20],⟨areaIndex (2,4,7),true,(37123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 185, 192, 194, 197, 31, 40],⟨areaIndex (3,7,9),true,(125599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[36, 186, 187, 140, 191, 32, 0],⟨areaIndex (3,8,9),true,(60327/500000)⟩⟩,
   .regular ⟨.polynomial 22,[194, 11],⟨areaIndex (2,3,5),true,(363357/500000)⟩⟩, .regular ⟨.polynomial 23,[224, 214, 13],⟨areaIndex (0,2,9),true,(2421/8000)⟩⟩,
   .regular ⟨.polynomial 24,[220, 9, 193],⟨areaIndex (0,3,5),true,(284663/1000000)⟩⟩, .regular ⟨.polynomial 26,[210, 207, 14],⟨areaIndex (1,3,8),true,(9777/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(9777/31250)⟩, ⟨areaIndex (0,3,5),true,(284663/1000000)⟩, ⟨areaIndex (0,2,9),true,(2421/8000)⟩,
   ⟨areaIndex (2,3,5),true,(363357/500000)⟩, ⟨areaIndex (3,8,9),true,(60327/500000)⟩, ⟨areaIndex (3,7,9),true,(125599/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(37123/250000)⟩, ⟨areaIndex (3,4,7),false,(134207/500000)⟩, ⟨areaIndex (3,4,8),false,(40681/200000)⟩,
   ⟨areaIndex (1,5,8),true,(228233/1000000)⟩, ⟨areaIndex (1,3,8),false,(57061/100000)⟩, ⟨areaIndex (0,5,8),true,(98663/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[181, 6, 200],⟨areaIndex (4,5,7),false,(128017/200000)⟩⟩, .regular ⟨.polynomial 27,[201, 17, 27],⟨areaIndex (2,5,9),true,(338757/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[208, 0, 205, 204, 161],⟨areaIndex (2,4,9),true,(115389/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 199, 227, 206, 160],⟨areaIndex (0,3,9),true,(203763/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 200, 207, 201, 161],⟨areaIndex (3,5,9),true,(31141/125000)⟩⟩, .regular ⟨.polynomial 6,[236, 8, 6, 24, 190],⟨areaIndex (0,2,5),true,(54811/500000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 201, 7, 205, 165],⟨areaIndex (0,5,8),true,(24701/250000)⟩⟩, .regular ⟨.polynomial 33,[37, 216, 30, 218, 14],⟨areaIndex (0,1,7),true,(70647/500000)⟩⟩,
   .regular ⟨.polynomial 34,[219, 14, 217, 36, 15],⟨areaIndex (1,2,7),true,(14059/125000)⟩⟩, .regular ⟨.polynomial 35,[220, 139, 218, 23, 16],⟨areaIndex (1,5,7),true,(209463/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[232, 202, 230, 25, 18],⟨areaIndex (0,7,8),true,(4021/40000)⟩⟩, .regular ⟨.polynomial 38,[16, 242, 228, 223, 7, 1, 195],⟨areaIndex (0,3,7),true,(122873/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(122873/1000000)⟩, ⟨areaIndex (0,7,8),true,(4021/40000)⟩, ⟨areaIndex (1,5,7),true,(209463/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(14059/125000)⟩, ⟨areaIndex (0,1,7),true,(70647/500000)⟩, ⟨areaIndex (0,5,8),true,(24701/250000)⟩,
   ⟨areaIndex (0,2,5),true,(54811/500000)⟩, ⟨areaIndex (3,5,9),true,(31141/125000)⟩, ⟨areaIndex (0,3,9),true,(203763/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(115389/1000000)⟩, ⟨areaIndex (2,5,9),true,(338757/1000000)⟩, ⟨areaIndex (4,5,7),false,(128017/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 39,[208, 3, 9, 223, 215, 221, 169],⟨areaIndex (1,7,9),true,(24379/250000)⟩⟩, .regular ⟨.polynomial 10,[225, 211, 208, 4, 13, 213, 34],⟨areaIndex (2,3,7),true,(177897/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 209, 206, 17, 212, 211, 34],⟨areaIndex (2,4,8),true,(3529/25000)⟩⟩, .regular ⟨.polynomial 40,[18, 232, 16, 31, 9, 20, 203],⟨areaIndex (5,7,9),true,(129523/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[243, 4, 2],⟨areaIndex (0,2,3),true,(39377/100000)⟩⟩, .regular ⟨.polynomial 41,[239, 10, 212],⟨areaIndex (0,3,5),true,(71201/250000)⟩⟩,
   .regular ⟨.polynomial 42,[238, 7, 210],⟨areaIndex (0,4,7),true,(11461/40000)⟩⟩, .regular ⟨.polynomial 43,[10, 227, 217],⟨areaIndex (1,2,8),true,(37309/125000)⟩⟩,
   .regular ⟨.polynomial 44,[205, 20, 215],⟨areaIndex (1,5,8),false,(584307/1000000)⟩⟩, .regular ⟨.polynomial 52,[180, 7, 221],⟨areaIndex (3,5,7),false,(636103/1000000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 34] ⟨areaIndex (1,2,5),true,(36507/250000)⟩, .support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 33] ⟨areaIndex (1,2,3),true,(131989/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(131989/1000000)⟩, ⟨areaIndex (1,2,5),true,(36507/250000)⟩, ⟨areaIndex (3,5,7),false,(636103/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(584307/1000000)⟩, ⟨areaIndex (1,2,8),true,(37309/125000)⟩, ⟨areaIndex (0,4,7),true,(11461/40000)⟩,
   ⟨areaIndex (0,3,5),true,(71201/250000)⟩, ⟨areaIndex (0,2,3),true,(39377/100000)⟩, ⟨areaIndex (5,7,9),true,(129523/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(3529/25000)⟩, ⟨areaIndex (2,3,7),true,(177897/1000000)⟩, ⟨areaIndex (1,7,9),true,(24379/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(136643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[215, 236, 13, 17, 27, 238, 228],⟨areaIndex (2,7,9),true,(29157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[215, 13, 243, 18, 248, 26, 30],⟨areaIndex (3,7,8),true,(127113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[213, 1, 244, 254, 9, 30, 22],⟨areaIndex (3,5,7),true,(159561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[213, 223, 37, 28, 4, 31],⟨areaIndex (2,3,8),true,(7563/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[214, 224, 38, 29, 6, 188],⟨areaIndex (2,5,8),false,(65189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[189, 2, 230, 16, 187, 5],⟨areaIndex (3,4,7),false,(16763/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[190, 226, 230, 2, 25, 13],⟨areaIndex (0,5,8),true,(3089/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[191, 227, 231, 3, 8, 217],⟨areaIndex (1,3,8),false,(22821/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[192, 228, 232, 4, 10, 245],⟨areaIndex (1,5,8),true,(57113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[193, 229, 233, 5, 191, 9],⟨areaIndex (3,4,8),false,(203143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 226, 233, 235, 237, 20],⟨areaIndex (2,4,7),true,(37233/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(37233/250000)⟩, ⟨areaIndex (3,4,8),false,(203143/1000000)⟩, ⟨areaIndex (1,5,8),true,(57113/250000)⟩,
   ⟨areaIndex (1,3,8),false,(22821/40000)⟩, ⟨areaIndex (0,5,8),true,(3089/31250)⟩, ⟨areaIndex (3,4,7),false,(16763/62500)⟩,
   ⟨areaIndex (2,5,8),false,(65189/125000)⟩, ⟨areaIndex (2,3,8),true,(7563/31250)⟩, ⟨areaIndex (3,5,7),true,(159561/500000)⟩,
   ⟨areaIndex (3,7,8),true,(127113/1000000)⟩, ⟨areaIndex (2,7,9),true,(29157/250000)⟩, ⟨areaIndex (3,4,5),false,(136643/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 227, 234, 236, 239, 31, 40],⟨areaIndex (3,7,9),true,(125773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[36, 228, 229, 182, 233, 32, 0],⟨areaIndex (3,8,9),true,(15099/125000)⟩⟩,
   .regular ⟨.polynomial 22,[236, 11],⟨areaIndex (2,3,5),true,(726963/1000000)⟩⟩, .regular ⟨.polynomial 23,[266, 256, 13],⟨areaIndex (0,2,9),true,(75657/250000)⟩⟩,
   .regular ⟨.polynomial 24,[262, 8, 235],⟨areaIndex (0,3,5),true,(17803/62500)⟩⟩, .regular ⟨.polynomial 26,[252, 249, 14],⟨areaIndex (1,3,8),true,(313113/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[223, 6, 242],⟨areaIndex (4,5,7),false,(127929/200000)⟩⟩, .regular ⟨.polynomial 27,[243, 17, 27],⟨areaIndex (2,5,9),true,(339151/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[250, 0, 247, 246, 203],⟨areaIndex (2,4,9),true,(115441/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 241, 269, 248, 202],⟨areaIndex (0,3,9),true,(204469/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 242, 249, 243, 203],⟨areaIndex (3,5,9),true,(62301/250000)⟩⟩, .regular ⟨.polynomial 6,[278, 8, 6, 24, 232],⟨areaIndex (0,2,5),true,(110287/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(110287/1000000)⟩, ⟨areaIndex (3,5,9),true,(62301/250000)⟩, ⟨areaIndex (0,3,9),true,(204469/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(115441/1000000)⟩, ⟨areaIndex (2,5,9),true,(339151/1000000)⟩, ⟨areaIndex (4,5,7),false,(127929/200000)⟩,
   ⟨areaIndex (1,3,8),true,(313113/1000000)⟩, ⟨areaIndex (0,3,5),true,(17803/62500)⟩, ⟨areaIndex (0,2,9),true,(75657/250000)⟩,
   ⟨areaIndex (2,3,5),true,(726963/1000000)⟩, ⟨areaIndex (3,8,9),true,(15099/125000)⟩, ⟨areaIndex (3,7,9),true,(125773/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[0, 243, 7, 247, 207],⟨areaIndex (0,5,8),true,(98929/1000000)⟩⟩, .regular ⟨.polynomial 33,[37, 258, 30, 260, 18],⟨areaIndex (0,1,7),true,(141957/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[261, 14, 259, 36, 19],⟨areaIndex (1,2,7),true,(56663/500000)⟩⟩, .regular ⟨.polynomial 35,[262, 181, 260, 23, 20],⟨areaIndex (1,5,7),true,(104871/500000)⟩⟩,
   .regular ⟨.polynomial 37,[274, 244, 272, 25, 17],⟨areaIndex (0,7,8),true,(3149/31250)⟩⟩, .regular ⟨.polynomial 38,[16, 284, 270, 265, 7, 1, 237],⟨areaIndex (0,3,7),true,(123101/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[250, 3, 9, 265, 257, 263, 211],⟨areaIndex (1,7,9),true,(97791/1000000)⟩⟩, .regular ⟨.polynomial 10,[267, 253, 250, 4, 13, 255, 34],⟨areaIndex (2,3,7),true,(44583/250000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 251, 248, 17, 254, 253, 34],⟨areaIndex (2,4,8),true,(28331/200000)⟩⟩, .regular ⟨.polynomial 40,[18, 274, 16, 31, 9, 20, 245],⟨areaIndex (5,7,9),true,(12969/100000)⟩⟩,
   .regular ⟨.polynomial 14,[285, 4, 2],⟨areaIndex (0,2,3),true,(394433/1000000)⟩⟩, .regular ⟨.polynomial 41,[281, 10, 254],⟨areaIndex (0,3,5),true,(284929/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(284929/1000000)⟩, ⟨areaIndex (0,2,3),true,(394433/1000000)⟩, ⟨areaIndex (5,7,9),true,(12969/100000)⟩,
   ⟨areaIndex (2,4,8),true,(28331/200000)⟩, ⟨areaIndex (2,3,7),true,(44583/250000)⟩, ⟨areaIndex (1,7,9),true,(97791/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(123101/1000000)⟩, ⟨areaIndex (0,7,8),true,(3149/31250)⟩, ⟨areaIndex (1,5,7),true,(104871/500000)⟩,
   ⟨areaIndex (1,2,7),true,(56663/500000)⟩, ⟨areaIndex (0,1,7),true,(141957/1000000)⟩, ⟨areaIndex (0,5,8),true,(98929/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[280, 7, 252],⟨areaIndex (0,4,7),true,(17923/62500)⟩⟩, .regular ⟨.polynomial 43,[10, 269, 259],⟨areaIndex (1,2,8),true,(149663/500000)⟩⟩,
   .regular ⟨.polynomial 44,[247, 20, 257],⟨areaIndex (1,5,8),false,(292029/500000)⟩⟩, .regular ⟨.polynomial 52,[222, 7, 263],⟨areaIndex (3,5,7),false,(158917/250000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 34] ⟨areaIndex (1,2,5),true,(146733/1000000)⟩, .support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 32] ⟨areaIndex (1,2,3),true,(16549/125000)⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(273037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[257, 278, 13, 17, 27, 280, 270],⟨areaIndex (2,7,9),true,(116629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[257, 13, 285, 18, 290, 26, 30],⟨areaIndex (3,7,8),true,(127199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[255, 1, 286, 296, 9, 30, 22],⟨areaIndex (3,5,7),true,(31923/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[255, 265, 36, 28, 4, 31],⟨areaIndex (2,3,8),true,(48463/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[256, 266, 37, 29, 6, 230],⟨areaIndex (2,5,8),false,(260609/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(260609/500000)⟩, ⟨areaIndex (2,3,8),true,(48463/200000)⟩, ⟨areaIndex (3,5,7),true,(31923/100000)⟩,
   ⟨areaIndex (3,7,8),true,(127199/1000000)⟩, ⟨areaIndex (2,7,9),true,(116629/1000000)⟩, ⟨areaIndex (3,4,5),false,(273037/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16549/125000)⟩, ⟨areaIndex (1,2,5),true,(146733/1000000)⟩, ⟨areaIndex (3,5,7),false,(158917/250000)⟩,
   ⟨areaIndex (1,5,8),false,(292029/500000)⟩, ⟨areaIndex (1,2,8),true,(149663/500000)⟩, ⟨areaIndex (0,4,7),true,(17923/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[231, 2, 272, 16, 229, 5],⟨areaIndex (3,4,7),false,(268143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[232, 268, 272, 2, 25, 13],⟨areaIndex (0,5,8),true,(49477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[233, 269, 273, 3, 8, 259],⟨areaIndex (1,3,8),false,(142621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[234, 270, 274, 4, 10, 287],⟨areaIndex (1,5,8),true,(57131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[235, 271, 275, 5, 233, 9],⟨areaIndex (3,4,8),false,(101533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 268, 275, 277, 279, 20],⟨areaIndex (2,4,7),true,(9319/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 269, 276, 278, 281, 31, 40],⟨areaIndex (3,7,9),true,(12583/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[36, 270, 271, 224, 275, 32, 0],⟨areaIndex (3,8,9),true,(120831/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[278, 11],⟨areaIndex (2,3,5),true,(727049/1000000)⟩⟩, .regular ⟨.polynomial 24,[303, 7, 276],⟨areaIndex (0,3,5),true,(142477/500000)⟩⟩,
   .regular ⟨.polynomial 26,[293, 290, 13],⟨areaIndex (1,3,8),true,(313199/1000000)⟩⟩, .regular ⟨.polynomial 49,[264, 5, 283],⟨areaIndex (4,5,7),false,(639473/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(639473/1000000)⟩, ⟨areaIndex (1,3,8),true,(313199/1000000)⟩, ⟨areaIndex (0,3,5),true,(142477/500000)⟩,
   ⟨areaIndex (2,3,5),true,(727049/1000000)⟩, ⟨areaIndex (3,8,9),true,(120831/1000000)⟩, ⟨areaIndex (3,7,9),true,(12583/100000)⟩,
   ⟨areaIndex (2,4,7),true,(9319/62500)⟩, ⟨areaIndex (3,4,8),false,(101533/500000)⟩, ⟨areaIndex (1,5,8),true,(57131/250000)⟩,
   ⟨areaIndex (1,3,8),false,(142621/250000)⟩, ⟨areaIndex (0,5,8),true,(49477/500000)⟩, ⟨areaIndex (3,4,7),false,(268143/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[284, 16, 26],⟨areaIndex (2,5,9),true,(339319/1000000)⟩⟩, .regular ⟨.polynomial 30,[291, 0, 288, 287, 244],⟨areaIndex (2,4,9),true,(115463/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 282, 310, 289, 243],⟨areaIndex (0,3,9),true,(20467/100000)⟩⟩, .regular ⟨.polynomial 5,[6, 283, 290, 284, 244],⟨areaIndex (3,5,9),true,(24923/100000)⟩⟩,
   .regular ⟨.polynomial 6,[319, 7, 6, 23, 273],⟨areaIndex (0,2,5),true,(55257/500000)⟩⟩, .regular ⟨.polynomial 51,[0, 284, 7, 288, 248],⟨areaIndex (0,5,8),true,(19797/200000)⟩⟩,
   .regular ⟨.polynomial 33,[36, 299, 29, 301, 17],⟨areaIndex (0,1,7),true,(71077/500000)⟩⟩, .regular ⟨.polynomial 34,[302, 13, 300, 35, 18],⟨areaIndex (1,2,7),true,(28391/250000)⟩⟩,
   .regular ⟨.polynomial 35,[303, 222, 301, 22, 19],⟨areaIndex (1,5,7),true,(209831/1000000)⟩⟩, .regular ⟨.polynomial 37,[315, 285, 313, 24, 16],⟨areaIndex (0,7,8),true,(50423/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 325, 311, 306, 7, 1, 278],⟨areaIndex (0,3,7),true,(123169/1000000)⟩⟩, .regular ⟨.polynomial 39,[291, 3, 9, 306, 298, 304, 252],⟨areaIndex (1,7,9),true,(9787/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(9787/100000)⟩, ⟨areaIndex (0,3,7),true,(123169/1000000)⟩, ⟨areaIndex (0,7,8),true,(50423/500000)⟩,
   ⟨areaIndex (1,5,7),true,(209831/1000000)⟩, ⟨areaIndex (1,2,7),true,(28391/250000)⟩, ⟨areaIndex (0,1,7),true,(71077/500000)⟩,
   ⟨areaIndex (0,5,8),true,(19797/200000)⟩, ⟨areaIndex (0,2,5),true,(55257/500000)⟩, ⟨areaIndex (3,5,9),true,(24923/100000)⟩,
   ⟨areaIndex (0,3,9),true,(20467/100000)⟩, ⟨areaIndex (2,4,9),true,(115463/1000000)⟩, ⟨areaIndex (2,5,9),true,(339319/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[308, 294, 291, 4, 13, 296, 33],⟨areaIndex (2,3,7),true,(178459/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 292, 289, 16, 295, 294, 33],⟨areaIndex (2,4,8),true,(141789/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 315, 16, 30, 9, 19, 286],⟨areaIndex (5,7,9),true,(129753/1000000)⟩⟩, .regular ⟨.polynomial 14,[326, 4, 2],⟨areaIndex (0,2,3),true,(98657/250000)⟩⟩,
   .regular ⟨.polynomial 41,[322, 10, 295],⟨areaIndex (0,3,5),true,(56997/200000)⟩⟩, .regular ⟨.polynomial 42,[321, 7, 293],⟨areaIndex (0,4,7),true,(143423/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 310, 300],⟨areaIndex (1,2,8),true,(74891/250000)⟩⟩, .regular ⟨.polynomial 44,[288, 20, 298],⟨areaIndex (1,5,8),false,(145993/250000)⟩⟩,
   .regular ⟨.polynomial 52,[263, 7, 304],⟨areaIndex (3,5,7),false,(635541/1000000)⟩⟩, .regular ⟨.polynomial 53,[305, 37, 6],⟨areaIndex (2,5,9),true,(169691/500000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [3, 34] ⟨areaIndex (1,2,5),true,(18367/125000)⟩, .support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 32] ⟨areaIndex (1,2,3),true,(132509/1000000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(132509/1000000)⟩, ⟨areaIndex (1,2,5),true,(18367/125000)⟩, ⟨areaIndex (2,5,9),true,(169691/500000)⟩,
   ⟨areaIndex (3,5,7),false,(635541/1000000)⟩, ⟨areaIndex (1,5,8),false,(145993/250000)⟩, ⟨areaIndex (1,2,8),true,(74891/250000)⟩,
   ⟨areaIndex (0,4,7),true,(143423/500000)⟩, ⟨areaIndex (0,3,5),true,(56997/200000)⟩, ⟨areaIndex (0,2,3),true,(98657/250000)⟩,
   ⟨areaIndex (5,7,9),true,(129753/1000000)⟩, ⟨areaIndex (2,4,8),true,(141789/1000000)⟩, ⟨areaIndex (2,3,7),true,(178459/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(272951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[298, 13, 326, 18, 331, 26, 29],⟨areaIndex (3,7,8),true,(63613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[296, 42, 327, 337, 9, 29, 22],⟨areaIndex (3,5,7),true,(319269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[296, 306, 35, 28, 3, 30],⟨areaIndex (2,3,8),true,(242417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[297, 307, 36, 29, 5, 271],⟨areaIndex (2,5,8),false,(3257/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[272, 2, 313, 16, 270, 4],⟨areaIndex (3,4,7),false,(134061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[273, 309, 313, 2, 25, 13],⟨areaIndex (0,5,8),true,(19799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[274, 310, 314, 3, 7, 300],⟨areaIndex (1,3,8),false,(71309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[275, 311, 315, 4, 9, 328],⟨areaIndex (1,5,8),true,(45709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[276, 312, 316, 5, 274, 8],⟨areaIndex (3,4,8),false,(203039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 309, 316, 318, 320, 20],⟨areaIndex (2,4,7),true,(37289/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 310, 317, 319, 322, 31, 39],⟨areaIndex (3,7,9),true,(125847/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125847/1000000)⟩, ⟨areaIndex (2,4,7),true,(37289/250000)⟩, ⟨areaIndex (3,4,8),false,(203039/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(45709/200000)⟩, ⟨areaIndex (1,3,8),false,(71309/125000)⟩, ⟨areaIndex (0,5,8),true,(19799/200000)⟩,
   ⟨areaIndex (3,4,7),false,(134061/500000)⟩, ⟨areaIndex (2,5,8),false,(3257/6250)⟩, ⟨areaIndex (2,3,8),true,(242417/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(319269/1000000)⟩, ⟨areaIndex (3,7,8),true,(63613/500000)⟩, ⟨areaIndex (3,4,5),false,(272951/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[36, 311, 312, 265, 316, 32, 0],⟨areaIndex (3,8,9),true,(24169/200000)⟩⟩, .regular ⟨.polynomial 22,[319, 11],⟨areaIndex (2,3,5),true,(181769/250000)⟩⟩,
   .regular ⟨.polynomial 24,[344, 7, 317],⟨areaIndex (0,3,5),true,(56999/200000)⟩⟩, .regular ⟨.polynomial 26,[334, 331, 13],⟨areaIndex (1,3,8),true,(156613/500000)⟩⟩,
   .regular ⟨.polynomial 49,[305, 5, 324],⟨areaIndex (4,5,7),false,(639421/1000000)⟩⟩, .regular ⟨.polynomial 30,[331, 19, 328, 327, 284],⟨areaIndex (2,4,9),true,(115471/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 322, 350, 329, 283],⟨areaIndex (0,3,9),true,(20473/100000)⟩⟩, .regular ⟨.polynomial 5,[5, 323, 330, 324, 284],⟨areaIndex (3,5,9),true,(124619/500000)⟩⟩,
   .regular ⟨.polynomial 6,[359, 6, 5, 21, 313],⟨areaIndex (0,2,5),true,(110581/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 324, 6, 328, 288],⟨areaIndex (0,5,8),true,(19801/200000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 339, 28, 341, 16],⟨areaIndex (0,1,7),true,(17777/125000)⟩⟩, .regular ⟨.polynomial 34,[342, 12, 340, 34, 17],⟨areaIndex (1,2,7),true,(22727/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(22727/200000)⟩, ⟨areaIndex (0,1,7),true,(17777/125000)⟩, ⟨areaIndex (0,5,8),true,(19801/200000)⟩,
   ⟨areaIndex (0,2,5),true,(110581/1000000)⟩, ⟨areaIndex (3,5,9),true,(124619/500000)⟩, ⟨areaIndex (0,3,9),true,(20473/100000)⟩,
   ⟨areaIndex (2,4,9),true,(115471/1000000)⟩, ⟨areaIndex (4,5,7),false,(639421/1000000)⟩, ⟨areaIndex (1,3,8),true,(156613/500000)⟩,
   ⟨areaIndex (0,3,5),true,(56999/200000)⟩, ⟨areaIndex (2,3,5),true,(181769/250000)⟩, ⟨areaIndex (3,8,9),true,(24169/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[343, 262, 341, 21, 18],⟨areaIndex (1,5,7),true,(10493/50000)⟩⟩, .regular ⟨.polynomial 37,[355, 325, 353, 23, 15],⟨areaIndex (0,7,8),true,(12609/125000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 365, 351, 346, 7, 1, 318],⟨areaIndex (0,3,7),true,(12319/100000)⟩⟩, .regular ⟨.polynomial 39,[331, 3, 9, 346, 338, 344, 292],⟨areaIndex (1,7,9),true,(48947/500000)⟩⟩,
   .regular ⟨.polynomial 10,[348, 334, 331, 4, 12, 336, 32],⟨areaIndex (2,3,7),true,(178501/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 332, 329, 15, 335, 334, 32],⟨areaIndex (2,4,8),true,(141829/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 355, 15, 70, 9, 18, 326],⟨areaIndex (5,7,9),true,(129773/1000000)⟩⟩, .regular ⟨.polynomial 14,[366, 4, 2],⟨areaIndex (0,2,3),true,(394691/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[362, 10, 335],⟨areaIndex (0,3,5),true,(57001/200000)⟩⟩, .regular ⟨.polynomial 42,[361, 7, 333],⟨areaIndex (0,4,7),true,(35859/125000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 350, 340],⟨areaIndex (1,2,8),true,(59927/200000)⟩⟩, .regular ⟨.polynomial 44,[328, 19, 338],⟨areaIndex (1,5,8),false,(116789/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(116789/200000)⟩, ⟨areaIndex (1,2,8),true,(59927/200000)⟩, ⟨areaIndex (0,4,7),true,(35859/125000)⟩,
   ⟨areaIndex (0,3,5),true,(57001/200000)⟩, ⟨areaIndex (0,2,3),true,(394691/1000000)⟩, ⟨areaIndex (5,7,9),true,(129773/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(141829/1000000)⟩, ⟨areaIndex (2,3,7),true,(178501/1000000)⟩, ⟨areaIndex (1,7,9),true,(48947/500000)⟩,
   ⟨areaIndex (0,3,7),true,(12319/100000)⟩, ⟨areaIndex (0,7,8),true,(12609/125000)⟩, ⟨areaIndex (1,5,7),true,(10493/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 52,[303, 7, 344],⟨areaIndex (3,5,7),false,(635499/1000000)⟩⟩, .regular ⟨.polynomial 53,[345, 77, 6],⟨areaIndex (2,5,9),true,(169701/500000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [3, 33] ⟨areaIndex (1,2,5),true,(146999/1000000)⟩, .support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 31] ⟨areaIndex (1,2,3),true,(2071/15625)⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (3,4,5),false,(68231/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[338, 13, 366, 18, 371, 25, 28],⟨areaIndex (3,7,8),true,(63617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[336, 82, 367, 377, 9, 28, 22],⟨areaIndex (3,5,7),true,(319281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[336, 346, 34, 27, 3, 29],⟨areaIndex (2,3,8),true,(15153/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[337, 347, 35, 28, 5, 311],⟨areaIndex (2,5,8),false,(521089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[312, 2, 353, 16, 310, 4],⟨areaIndex (3,4,7),false,(53623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[313, 349, 353, 2, 25, 13],⟨areaIndex (0,5,8),true,(1547/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[314, 350, 354, 3, 7, 340],⟨areaIndex (1,3,8),false,(570469/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(570469/1000000)⟩, ⟨areaIndex (0,5,8),true,(1547/15625)⟩, ⟨areaIndex (3,4,7),false,(53623/200000)⟩,
   ⟨areaIndex (2,5,8),false,(521089/1000000)⟩, ⟨areaIndex (2,3,8),true,(15153/62500)⟩, ⟨areaIndex (3,5,7),true,(319281/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(63617/500000)⟩, ⟨areaIndex (3,4,5),false,(68231/250000)⟩, ⟨areaIndex (1,2,3),true,(2071/15625)⟩,
   ⟨areaIndex (1,2,5),true,(146999/1000000)⟩, ⟨areaIndex (2,5,9),true,(169701/500000)⟩, ⟨areaIndex (3,5,7),false,(635499/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[315, 351, 355, 4, 9, 368],⟨areaIndex (1,5,8),true,(28569/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[316, 352, 356, 5, 314, 8],⟨areaIndex (3,4,8),false,(203031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 349, 356, 358, 360, 20],⟨areaIndex (2,4,7),true,(37293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 350, 357, 359, 362, 31, 38],⟨areaIndex (3,7,9),true,(125853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[35, 351, 352, 305, 356, 32, 0],⟨areaIndex (3,8,9),true,(120849/1000000)⟩⟩, .regular ⟨.polynomial 22,[359, 11],⟨areaIndex (2,3,5),true,(181771/250000)⟩⟩,
   .regular ⟨.polynomial 24,[384, 7, 357],⟨areaIndex (0,3,5),true,(17813/62500)⟩⟩, .regular ⟨.polynomial 26,[374, 371, 13],⟨areaIndex (1,3,8),true,(156617/500000)⟩⟩,
   .regular ⟨.polynomial 49,[345, 5, 364],⟨areaIndex (4,5,7),false,(127881/200000)⟩⟩, .regular ⟨.polynomial 30,[371, 19, 368, 367, 324],⟨areaIndex (2,4,9),true,(57737/500000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 362, 390, 369, 323],⟨areaIndex (0,3,9),true,(204749/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 363, 370, 364, 324],⟨areaIndex (3,5,9),true,(249241/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(249241/1000000)⟩, ⟨areaIndex (0,3,9),true,(204749/1000000)⟩, ⟨areaIndex (2,4,9),true,(57737/500000)⟩,
   ⟨areaIndex (4,5,7),false,(127881/200000)⟩, ⟨areaIndex (1,3,8),true,(156617/500000)⟩, ⟨areaIndex (0,3,5),true,(17813/62500)⟩,
   ⟨areaIndex (2,3,5),true,(181771/250000)⟩, ⟨areaIndex (3,8,9),true,(120849/1000000)⟩, ⟨areaIndex (3,7,9),true,(125853/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(37293/250000)⟩, ⟨areaIndex (3,4,8),false,(203031/1000000)⟩, ⟨areaIndex (1,5,8),true,(28569/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 6,[399, 6, 5, 21, 353],⟨areaIndex (0,2,5),true,(110601/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 364, 6, 368, 328],⟨areaIndex (0,5,8),true,(99011/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 379, 28, 381, 16],⟨areaIndex (0,1,7),true,(35559/250000)⟩⟩, .regular ⟨.polynomial 34,[382, 12, 380, 34, 17],⟨areaIndex (1,2,7),true,(56829/500000)⟩⟩,
   .regular ⟨.polynomial 35,[383, 302, 381, 21, 18],⟨areaIndex (1,5,7),true,(20987/100000)⟩⟩, .regular ⟨.polynomial 37,[395, 365, 393, 23, 15],⟨areaIndex (0,7,8),true,(100879/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 405, 391, 386, 7, 1, 358],⟨areaIndex (0,3,7),true,(123197/1000000)⟩⟩, .regular ⟨.polynomial 39,[371, 3, 9, 386, 378, 384, 332],⟨areaIndex (1,7,9),true,(48951/500000)⟩⟩,
   .regular ⟨.polynomial 10,[388, 374, 371, 4, 12, 376, 32],⟨areaIndex (2,3,7),true,(35703/200000)⟩⟩, .regular ⟨.polynomial 11,[18, 372, 369, 15, 375, 374, 32],⟨areaIndex (2,4,8),true,(70921/500000)⟩⟩,
   .regular ⟨.polynomial 41,[400, 8, 373],⟨areaIndex (0,3,5),true,(285011/1000000)⟩⟩, .regular ⟨.polynomial 42,[399, 5, 371],⟨areaIndex (0,4,7),true,(286879/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(286879/1000000)⟩, ⟨areaIndex (0,3,5),true,(285011/1000000)⟩, ⟨areaIndex (2,4,8),true,(70921/500000)⟩,
   ⟨areaIndex (2,3,7),true,(35703/200000)⟩, ⟨areaIndex (1,7,9),true,(48951/500000)⟩, ⟨areaIndex (0,3,7),true,(123197/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(100879/1000000)⟩, ⟨areaIndex (1,5,7),true,(20987/100000)⟩, ⟨areaIndex (1,2,7),true,(56829/500000)⟩,
   ⟨areaIndex (0,1,7),true,(35559/250000)⟩, ⟨areaIndex (0,5,8),true,(99011/1000000)⟩, ⟨areaIndex (0,2,5),true,(110601/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[8, 388, 378],⟨areaIndex (1,2,8),true,(149829/500000)⟩⟩, .regular ⟨.polynomial 52,[340, 4, 381],⟨areaIndex (3,5,7),false,(127097/200000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [1, 29] ⟨areaIndex (1,2,5),true,(7351/50000)⟩, .support 47 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 27] ⟨areaIndex (1,2,3),true,(26511/200000)⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(68229/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[374, 9, 402, 14, 407, 21, 24],⟨areaIndex (3,7,8),true,(127237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[372, 118, 403, 413, 7, 24, 18],⟨areaIndex (3,5,7),true,(63857/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[372, 382, 30, 23, 3, 25],⟨areaIndex (2,3,8),true,(121229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[373, 383, 31, 24, 5, 347],⟨areaIndex (2,5,8),false,(13027/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[348, 2, 389, 12, 346, 4],⟨areaIndex (3,4,7),false,(268113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[349, 385, 389, 2, 21, 11],⟨areaIndex (0,5,8),true,(24753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[350, 386, 390, 3, 7, 376],⟨areaIndex (1,3,8),false,(570467/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(570467/1000000)⟩, ⟨areaIndex (0,5,8),true,(24753/250000)⟩, ⟨areaIndex (3,4,7),false,(268113/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(13027/25000)⟩, ⟨areaIndex (2,3,8),true,(121229/500000)⟩, ⟨areaIndex (3,5,7),true,(63857/200000)⟩,
   ⟨areaIndex (3,7,8),true,(127237/1000000)⟩, ⟨areaIndex (3,4,5),false,(68229/250000)⟩, ⟨areaIndex (1,2,3),true,(26511/200000)⟩,
   ⟨areaIndex (1,2,5),true,(7351/50000)⟩, ⟨areaIndex (3,5,7),false,(127097/200000)⟩, ⟨areaIndex (1,2,8),true,(149829/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[351, 387, 391, 4, 9, 404],⟨areaIndex (1,5,8),true,(114277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 384, 391, 393, 395, 15],⟨areaIndex (2,4,7),true,(149177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 385, 392, 394, 397, 26, 33],⟨areaIndex (3,7,9),true,(25171/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[30, 386, 387, 340, 391, 27, 0],⟨areaIndex (3,8,9),true,(120851/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[394, 10],⟨areaIndex (2,3,5),true,(727087/1000000)⟩⟩, .regular ⟨.polynomial 24,[419, 6, 392],⟨areaIndex (0,3,5),true,(71253/250000)⟩⟩,
   .regular ⟨.polynomial 26,[409, 406, 12],⟨areaIndex (1,3,8),true,(313237/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 395, 402, 396, 356],⟨areaIndex (3,5,9),true,(124621/500000)⟩⟩,
   .regular ⟨.polynomial 6,[431, 3, 2, 17, 385],⟨areaIndex (0,2,5),true,(6913/62500)⟩⟩, .regular ⟨.polynomial 51,[0, 396, 3, 400, 360],⟨areaIndex (0,5,8),true,(99013/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 411, 22, 413, 12],⟨areaIndex (0,1,7),true,(71121/500000)⟩⟩, .regular ⟨.polynomial 34,[414, 9, 412, 26, 13],⟨areaIndex (1,2,7),true,(56833/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(56833/500000)⟩, ⟨areaIndex (0,1,7),true,(71121/500000)⟩, ⟨areaIndex (0,5,8),true,(99013/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(6913/62500)⟩, ⟨areaIndex (3,5,9),true,(124621/500000)⟩, ⟨areaIndex (1,3,8),true,(313237/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(71253/250000)⟩, ⟨areaIndex (2,3,5),true,(727087/1000000)⟩, ⟨areaIndex (3,8,9),true,(120851/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(25171/200000)⟩, ⟨areaIndex (2,4,7),true,(149177/1000000)⟩, ⟨areaIndex (1,5,8),true,(114277/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[415, 334, 413, 17, 14],⟨areaIndex (1,5,7),true,(209873/1000000)⟩⟩, .regular ⟨.polynomial 39,[401, 1, 39, 416, 408, 414, 362],⟨areaIndex (1,7,9),true,(19581/200000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 401, 398, 9, 404, 403, 24],⟨areaIndex (2,4,8),true,(70923/500000)⟩⟩, .regular ⟨.polynomial 41,[429, 5, 402],⟨areaIndex (0,3,5),true,(285013/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 417, 14],⟨areaIndex (1,2,4),true,(355843/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 417, 407],⟨areaIndex (1,2,8),true,(149833/500000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [0, 21] ⟨areaIndex (1,2,5),true,(73513/500000)⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (3,4,5),false,(272913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[401, 6, 429, 9, 434, 13, 16],⟨areaIndex (3,7,8),true,(63619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[398, 408, 20, 14, 2, 372],⟨areaIndex (2,5,8),false,(521077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[22, 1, 422, 425, 445, 6, 12],⟨areaIndex (0,5,7),true,(125283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 406, 413, 415, 417, 8],⟨areaIndex (2,4,7),true,(74589/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(74589/500000)⟩, ⟨areaIndex (0,5,7),true,(125283/1000000)⟩, ⟨areaIndex (2,5,8),false,(521077/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(63619/500000)⟩, ⟨areaIndex (3,4,5),false,(272913/1000000)⟩, ⟨areaIndex (1,2,5),true,(73513/500000)⟩,
   ⟨areaIndex (1,2,8),true,(149833/500000)⟩, ⟨areaIndex (1,2,4),true,(355843/1000000)⟩, ⟨areaIndex (0,3,5),true,(285013/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70923/500000)⟩, ⟨areaIndex (1,7,9),true,(19581/200000)⟩, ⟨areaIndex (1,5,7),true,(209873/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(285013/1000000)⟩, ⟨areaIndex (0,5,7),true,(125283/1000000)⟩, ⟨areaIndex (0,5,8),true,(99013/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(355843/1000000)⟩, ⟨areaIndex (1,2,7),true,(56833/500000)⟩,
   ⟨areaIndex (1,2,8),true,(149833/500000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(209873/1000000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(74589/500000)⟩,
   ⟨areaIndex (2,4,8),true,(70923/500000)⟩, ⟨areaIndex (3,4,5),false,(272913/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(124621/500000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmStage0
