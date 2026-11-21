module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(143679/500000)), ((60981/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(143679/500000)), ((38007/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(404647/500000)), ((212863/1000000),(293437/500000)), ((352143/500000),(907/1000)), ((237971/500000),(427423/500000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(858764771/1000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(734983/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(1524958779973/2000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(810352128003/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(13029/31250)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(303761314371/500000000000)⟩, ⟨areaIndex (1,3,4),true,(356321/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(182649883383/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(15661327959/50000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(709127849921/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(22315857619/62500000000)⟩, ⟨areaIndex (0,1,8),true,(122053602723/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (858764771/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (734983/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1524958779973/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (810352128003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1681785812689/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (13029/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303761314371/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (356321/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (182649883383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (15661327959/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (709127849921/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (22315857619/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (122053602723/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 1 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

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

def relation17 : Relation := .fan (1,3,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 1 3 4

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 37, 17],⟨areaIndex (0,3,4),true,(249613/500000)⟩⟩, .regular ⟨.polynomial 1,[40, 37, 16],⟨areaIndex (0,3,5),true,(368649/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 30, 19],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[50, 21, 2, 32, 4],⟨areaIndex (0,3,7),true,(105341/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 21, 43, 35, 11],⟨areaIndex (1,3,8),true,(24797/250000)⟩⟩, .regular ⟨.polynomial 5,[48, 22, 44, 29, 12],⟨areaIndex (2,3,8),true,(58973/500000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 1, 25, 37, 26, 35, 9],⟨areaIndex (4,7,8),true,(146177/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 33, 22, 53, 46, 34, 8],⟨areaIndex (0,5,8),true,(24231/125000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 27, 25, 41, 3, 29, 5],⟨areaIndex (2,3,7),true,(118803/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 1, 24],⟨areaIndex (0,3,5),true,(47481/125000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 44, 23],⟨areaIndex (0,3,9),true,(291341/1000000)⟩⟩, .regular ⟨.polynomial 11,[44, 40, 2],⟨areaIndex (1,2,3),true,(304803/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(304803/1000000)⟩, ⟨areaIndex (0,3,9),true,(291341/1000000)⟩, ⟨areaIndex (0,3,5),true,(47481/125000)⟩,
   ⟨areaIndex (2,3,7),true,(118803/1000000)⟩, ⟨areaIndex (0,5,8),true,(24231/125000)⟩, ⟨areaIndex (4,7,8),true,(146177/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(58973/500000)⟩, ⟨areaIndex (1,3,8),true,(24797/250000)⟩, ⟨areaIndex (0,3,7),true,(105341/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,5),true,(368649/1000000)⟩, ⟨areaIndex (0,3,4),true,(249613/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 31, 5],⟨areaIndex (2,4,8),true,(332177/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 27, 6],⟨areaIndex (3,4,7),true,(332177/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(304803/1000000)⟩⟩, .regular ⟨.polynomial 15,[38],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[24, 35, 51, 57, 5, 38, 28],⟨areaIndex (3,7,9),true,(117191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[24, 34, 54, 56, 63, 18],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[25, 35, 55, 57, 60, 18],⟨areaIndex (2,4,8),false,(1957/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[24, 2, 53, 15, 67, 7, 51],⟨areaIndex (1,2,7),true,(14753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[23, 11, 49, 0, 64, 60, 59],⟨areaIndex (0,7,8),true,(61449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[22, 38, 47, 16, 69, 31, 30],⟨areaIndex (0,2,8),false,(740389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[23, 39, 48, 17, 67, 12, 60],⟨areaIndex (0,5,8),true,(226729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[24, 40, 49, 18, 26, 25],⟨areaIndex (1,2,8),false,(10266/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(10266/15625)⟩, ⟨areaIndex (0,5,8),true,(226729/1000000)⟩, ⟨areaIndex (0,2,8),false,(740389/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(61449/500000)⟩, ⟨areaIndex (1,2,7),true,(14753/125000)⟩, ⟨areaIndex (2,4,8),false,(1957/3125)⟩,
   ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,9),true,(117191/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (1,2,5),true,(304803/1000000)⟩, ⟨areaIndex (3,4,7),true,(332177/1000000)⟩, ⟨areaIndex (2,4,8),true,(332177/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 10, 45, 15, 72, 71, 70],⟨areaIndex (0,1,7),true,(10323/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[25, 11, 46, 16, 10, 55, 52],⟨areaIndex (1,5,7),true,(237057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[26, 43, 13, 20, 74, 73, 72],⟨areaIndex (0,1,8),true,(125011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[8, 20, 46, 48, 69, 67],⟨areaIndex (0,2,7),true,(94087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 21, 47, 49, 50, 44, 40],⟨areaIndex (3,7,9),true,(120621/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 8, 48],⟨areaIndex (0,2,8),true,(61997/200000)⟩⟩,
   .regular ⟨.polynomial 1,[69, 7, 45],⟨areaIndex (0,3,5),true,(412729/1000000)⟩⟩, .regular ⟨.polynomial 17,[60, 56, 2],⟨areaIndex (1,3,9),true,(306621/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 51, 2, 53, 13],⟨areaIndex (0,2,7),true,(98689/1000000)⟩⟩, .regular ⟨.polynomial 3,[80, 19, 32, 62, 34],⟨areaIndex (0,3,7),true,(28881/250000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 29, 53, 65, 21, 63, 37],⟨areaIndex (4,7,8),true,(153303/1000000)⟩⟩, .regular ⟨.polynomial 8,[66, 54, 52, 15, 30, 56, 17],⟨areaIndex (2,3,7),true,(1982/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1982/15625)⟩, ⟨areaIndex (4,7,8),true,(153303/1000000)⟩, ⟨areaIndex (0,3,7),true,(28881/250000)⟩,
   ⟨areaIndex (0,2,7),true,(98689/1000000)⟩, ⟨areaIndex (1,3,9),true,(306621/1000000)⟩, ⟨areaIndex (0,3,5),true,(412729/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(61997/200000)⟩, ⟨areaIndex (3,7,9),true,(120621/1000000)⟩, ⟨areaIndex (0,2,7),true,(94087/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125011/1000000)⟩, ⟨areaIndex (1,5,7),true,(237057/1000000)⟩, ⟨areaIndex (0,1,7),true,(10323/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[3, 15, 55],⟨areaIndex (0,2,8),true,(314587/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 71, 8],⟨areaIndex (0,3,9),true,(65829/200000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 67, 2],⟨areaIndex (1,2,3),true,(21117/62500)⟩⟩, .regular ⟨.polynomial 20,[39, 3, 60],⟨areaIndex (3,4,7),false,(638917/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[61, 59, 5],⟨areaIndex (2,4,8),true,(339303/1000000)⟩⟩, .regular ⟨.polynomial 13,[58, 55, 6],⟨areaIndex (3,4,7),true,(339303/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(21117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[21, 62, 22, 10, 5, 65, 55],⟨areaIndex (3,7,9),true,(61331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[50, 59, 21, 83, 19, 73, 18],⟨areaIndex (1,7,8),true,(54651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[50, 1, 79, 11, 93, 6, 77],⟨areaIndex (1,2,7),true,(121931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[49, 10, 75, 0, 19, 9, 85],⟨areaIndex (0,7,8),true,(4017/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[23, 66, 2, 1, 15, 69, 59],⟨areaIndex (3,7,9),true,(123237/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(123237/1000000)⟩, ⟨areaIndex (0,7,8),true,(4017/31250)⟩, ⟨areaIndex (1,2,7),true,(121931/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(54651/500000)⟩, ⟨areaIndex (3,7,9),true,(61331/500000)⟩, ⟨areaIndex (1,2,5),true,(21117/62500)⟩,
   ⟨areaIndex (3,4,7),true,(339303/1000000)⟩, ⟨areaIndex (2,4,8),true,(339303/1000000)⟩, ⟨areaIndex (3,4,7),false,(638917/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21117/62500)⟩, ⟨areaIndex (0,3,9),true,(65829/200000)⟩, ⟨areaIndex (0,2,8),true,(314587/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[49, 65, 74, 43, 93, 17, 86],⟨areaIndex (0,5,8),true,(121029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[49, 7, 70, 13, 97, 96, 95],⟨areaIndex (0,1,7),true,(103349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[50, 8, 71, 14, 7, 80, 77],⟨areaIndex (1,5,7),true,(125887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[51, 68, 10, 45, 99, 98, 97],⟨areaIndex (0,1,8),true,(125661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 17, 66, 69, 76, 16],⟨areaIndex (2,3,8),true,(119481/1000000)⟩⟩, .regular ⟨.polynomial 1,[92, 4, 68],⟨areaIndex (0,3,5),true,(214029/500000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 79, 6],⟨areaIndex (1,3,9),true,(309237/1000000)⟩⟩, .regular ⟨.polynomial 3,[102, 13, 54, 84, 56],⟨areaIndex (0,3,7),true,(14611/125000)⟩⟩,
   .regular ⟨.polynomial 6,[77, 51, 75, 87, 15, 85, 59],⟨areaIndex (4,7,8),true,(77129/500000)⟩⟩, .regular ⟨.polynomial 21,[104, 78, 56, 11, 103, 21, 58],⟨areaIndex (0,2,7),true,(20173/200000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 77, 75, 12, 53, 79, 40],⟨areaIndex (2,3,7),true,(127381/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 12, 78],⟨areaIndex (0,2,8),true,(322409/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(322409/1000000)⟩, ⟨areaIndex (2,3,7),true,(127381/1000000)⟩, ⟨areaIndex (0,2,7),true,(20173/200000)⟩,
   ⟨areaIndex (4,7,8),true,(77129/500000)⟩, ⟨areaIndex (0,3,7),true,(14611/125000)⟩, ⟨areaIndex (1,3,9),true,(309237/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(214029/500000)⟩, ⟨areaIndex (2,3,8),true,(119481/1000000)⟩, ⟨areaIndex (0,1,8),true,(125661/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(125887/500000)⟩, ⟨areaIndex (0,1,7),true,(103349/1000000)⟩, ⟨areaIndex (0,5,8),true,(121029/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[14, 89, 1],⟨areaIndex (1,2,3),true,(42789/125000)⟩⟩, .regular ⟨.polynomial 20,[61, 2, 82],⟨areaIndex (3,4,7),false,(39899/62500)⟩⟩,
   .regular ⟨.polynomial 12,[83, 81, 5],⟨areaIndex (2,4,8),true,(170129/500000)⟩⟩, .regular ⟨.polynomial 13,[80, 77, 6],⟨areaIndex (3,4,7),true,(170129/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(42789/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[71, 80, 16, 104, 15, 94, 14],⟨areaIndex (1,7,8),true,(11087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[71, 18, 100, 10, 114, 5, 98],⟨areaIndex (1,2,7),true,(15307/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[70, 8, 96, 0, 15, 7, 106],⟨areaIndex (0,7,8),true,(16217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 87, 2, 1, 13, 90, 80],⟨areaIndex (3,7,9),true,(123607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[70, 86, 95, 64, 114, 15, 107],⟨areaIndex (0,5,8),true,(49841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[70, 6, 91, 11, 118, 117, 116],⟨areaIndex (0,1,7),true,(103357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[71, 7, 92, 12, 6, 101, 98],⟨areaIndex (1,5,7),true,(7931/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(7931/31250)⟩, ⟨areaIndex (0,1,7),true,(103357/1000000)⟩, ⟨areaIndex (0,5,8),true,(49841/200000)⟩,
   ⟨areaIndex (3,7,9),true,(123607/1000000)⟩, ⟨areaIndex (0,7,8),true,(16217/125000)⟩, ⟨areaIndex (1,2,7),true,(15307/125000)⟩,
   ⟨areaIndex (1,7,8),true,(11087/100000)⟩, ⟨areaIndex (1,2,5),true,(42789/125000)⟩, ⟨areaIndex (3,4,7),true,(170129/500000)⟩,
   ⟨areaIndex (2,4,8),true,(170129/500000)⟩, ⟨areaIndex (3,4,7),false,(39899/62500)⟩, ⟨areaIndex (1,2,3),true,(42789/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[72, 89, 9, 19, 120, 119, 118],⟨areaIndex (0,1,8),true,(12577/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[11, 16, 87, 90, 97, 14],⟨areaIndex (2,3,8),true,(119659/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[113, 4, 89],⟨areaIndex (0,3,5),true,(87041/200000)⟩⟩, .regular ⟨.polynomial 3,[122, 11, 74, 104, 76],⟨areaIndex (0,3,7),true,(117071/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[97, 71, 95, 107, 13, 105, 79],⟨areaIndex (4,7,8),true,(77193/500000)⟩⟩, .regular ⟨.polynomial 21,[124, 98, 76, 10, 123, 18, 78],⟨areaIndex (0,2,7),true,(101221/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[109, 97, 95, 11, 73, 99, 60],⟨areaIndex (2,3,7),true,(31863/250000)⟩⟩, .regular ⟨.polynomial 19,[1, 11, 98],⟨areaIndex (0,2,8),true,(323957/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 109, 1],⟨areaIndex (1,2,3),true,(85727/250000)⟩⟩, .regular ⟨.polynomial 20,[81, 2, 102],⟨areaIndex (3,4,7),false,(638313/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[103, 101, 5],⟨areaIndex (2,4,8),true,(170193/500000)⟩⟩, .regular ⟨.polynomial 13,[100, 97, 6],⟨areaIndex (3,4,7),true,(170193/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(170193/500000)⟩, ⟨areaIndex (2,4,8),true,(170193/500000)⟩, ⟨areaIndex (3,4,7),false,(638313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(85727/250000)⟩, ⟨areaIndex (0,2,8),true,(323957/1000000)⟩, ⟨areaIndex (2,3,7),true,(31863/250000)⟩,
   ⟨areaIndex (0,2,7),true,(101221/1000000)⟩, ⟨areaIndex (4,7,8),true,(77193/500000)⟩, ⟨areaIndex (0,3,7),true,(117071/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(87041/200000)⟩, ⟨areaIndex (2,3,8),true,(119659/1000000)⟩, ⟨areaIndex (0,1,8),true,(12577/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(85727/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 100, 15, 124, 14, 114, 13],⟨areaIndex (1,7,8),true,(27771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[91, 17, 120, 10, 134, 5, 118],⟨areaIndex (1,2,7),true,(61263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[90, 8, 116, 0, 14, 7, 126],⟨areaIndex (0,7,8),true,(129967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[89, 105, 114, 83, 133, 13, 126],⟨areaIndex (0,5,8),true,(252537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[89, 5, 110, 10, 137, 136, 135],⟨areaIndex (0,1,7),true,(51679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[90, 6, 111, 11, 5, 120, 117],⟨areaIndex (1,5,7),true,(254063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[91, 108, 8, 17, 139, 138, 137],⟨areaIndex (0,1,8),true,(25157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[10, 15, 106, 109, 116, 13],⟨areaIndex (2,3,8),true,(59841/500000)⟩⟩, .regular ⟨.polynomial 1,[132, 4, 108],⟨areaIndex (0,3,5),true,(438537/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 8, 113],⟨areaIndex (1,2,8),true,(32661/100000)⟩⟩, .regular ⟨.polynomial 6,[116, 90, 114, 126, 12, 124, 98],⟨areaIndex (4,7,8),true,(154403/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(154403/1000000)⟩, ⟨areaIndex (1,2,8),true,(32661/100000)⟩, ⟨areaIndex (0,3,5),true,(438537/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(59841/500000)⟩, ⟨areaIndex (0,1,8),true,(25157/200000)⟩, ⟨areaIndex (1,5,7),true,(254063/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(51679/500000)⟩, ⟨areaIndex (0,5,8),true,(252537/1000000)⟩, ⟨areaIndex (0,7,8),true,(129967/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(61263/500000)⟩, ⟨areaIndex (1,7,8),true,(27771/250000)⟩, ⟨areaIndex (1,2,5),true,(85727/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[143, 117, 95, 9, 142, 17, 97],⟨areaIndex (0,2,7),true,(101269/1000000)⟩⟩, .regular ⟨.polynomial 8,[128, 116, 114, 10, 92, 118, 79],⟨areaIndex (2,3,7),true,(63731/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 10, 117],⟨areaIndex (0,2,8),true,(81059/250000)⟩⟩, .regular ⟨.polynomial 11,[12, 128, 1],⟨areaIndex (1,2,3),true,(85747/250000)⟩⟩,
   .regular ⟨.polynomial 12,[121, 119, 4],⟨areaIndex (2,4,8),true,(340403/1000000)⟩⟩, .regular ⟨.polynomial 13,[118, 115, 5],⟨areaIndex (3,4,7),true,(340403/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(85747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[109, 118, 14, 142, 13, 132, 12],⟨areaIndex (1,7,8),true,(111113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[108, 115, 138, 16, 152, 9, 136],⟨areaIndex (1,2,7),true,(122559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[108, 7, 134, 0, 13, 6, 144],⟨areaIndex (0,7,8),true,(16251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[107, 123, 132, 101, 151, 12, 144],⟨areaIndex (0,5,8),true,(25409/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[107, 5, 128, 9, 4, 137, 134],⟨areaIndex (1,5,7),true,(2541/10000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(2541/10000)⟩, ⟨areaIndex (0,5,8),true,(25409/100000)⟩, ⟨areaIndex (0,7,8),true,(16251/125000)⟩,
   ⟨areaIndex (1,2,7),true,(122559/1000000)⟩, ⟨areaIndex (1,7,8),true,(111113/1000000)⟩, ⟨areaIndex (1,2,5),true,(85747/250000)⟩,
   ⟨areaIndex (3,4,7),true,(340403/1000000)⟩, ⟨areaIndex (2,4,8),true,(340403/1000000)⟩, ⟨areaIndex (1,2,3),true,(85747/250000)⟩,
   ⟨areaIndex (0,2,8),true,(81059/250000)⟩, ⟨areaIndex (2,3,7),true,(63731/500000)⟩, ⟨areaIndex (0,2,7),true,(101269/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[108, 125, 7, 15, 156, 155, 154],⟨areaIndex (0,1,8),true,(125787/1000000)⟩⟩, .regular ⟨.polynomial 1,[148, 2, 124],⟨areaIndex (0,3,5),true,(44009/100000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 6, 129],⟨areaIndex (1,2,8),true,(20417/62500)⟩⟩, .regular ⟨.polynomial 6,[132, 106, 130, 142, 10, 140, 114],⟨areaIndex (4,7,8),true,(30881/200000)⟩⟩,
   .regular ⟨.polynomial 21,[159, 133, 111, 7, 158, 14, 113],⟨areaIndex (0,2,7),true,(12661/125000)⟩⟩, .regular ⟨.polynomial 8,[144, 132, 130, 8, 108, 134, 95],⟨areaIndex (2,3,7),true,(63733/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 8, 133],⟨areaIndex (0,2,8),true,(40537/125000)⟩⟩, .regular ⟨.polynomial 11,[10, 144, 1],⟨areaIndex (1,2,3),true,(13721/40000)⟩⟩,
   .regular ⟨.polynomial 12,[137, 135, 4],⟨areaIndex (2,4,8),true,(68081/200000)⟩⟩, .regular ⟨.polynomial 13,[134, 131, 5],⟨areaIndex (3,4,7),true,(68081/200000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(13721/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[125, 134, 12, 158, 29, 148, 11],⟨areaIndex (1,7,8),true,(111117/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(111117/1000000)⟩, ⟨areaIndex (1,2,5),true,(13721/40000)⟩, ⟨areaIndex (3,4,7),true,(68081/200000)⟩,
   ⟨areaIndex (2,4,8),true,(68081/200000)⟩, ⟨areaIndex (1,2,3),true,(13721/40000)⟩, ⟨areaIndex (0,2,8),true,(40537/125000)⟩,
   ⟨areaIndex (2,3,7),true,(63733/500000)⟩, ⟨areaIndex (0,2,7),true,(12661/125000)⟩, ⟨areaIndex (4,7,8),true,(30881/200000)⟩,
   ⟨areaIndex (1,2,8),true,(20417/62500)⟩, ⟨areaIndex (0,3,5),true,(44009/100000)⟩, ⟨areaIndex (0,1,8),true,(125787/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[124, 131, 154, 14, 168, 9, 152],⟨areaIndex (1,2,7),true,(122567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[124, 7, 150, 0, 12, 6, 160],⟨areaIndex (0,7,8),true,(4063/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[123, 139, 148, 117, 167, 12, 160],⟨areaIndex (0,5,8),true,(127407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[123, 5, 144, 9, 4, 153, 150],⟨areaIndex (1,5,7),true,(50823/200000)⟩⟩,
   .regular ⟨.polynomial 1,[163, 1, 139],⟨areaIndex (0,3,5),true,(220407/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 5, 144],⟨areaIndex (1,2,8),true,(81671/250000)⟩⟩,
   .regular ⟨.polynomial 6,[147, 121, 145, 157, 9, 155, 129],⟨areaIndex (4,7,8),true,(77203/500000)⟩⟩, .regular ⟨.polynomial 21,[174, 148, 126, 6, 173, 13, 128],⟨areaIndex (0,2,7),true,(101293/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[159, 147, 145, 7, 123, 149, 110],⟨areaIndex (2,3,7),true,(31867/250000)⟩⟩, .regular ⟨.polynomial 19,[1, 7, 148],⟨areaIndex (0,2,8),true,(324309/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 159, 1],⟨areaIndex (1,2,3),true,(68607/200000)⟩⟩, .regular ⟨.polynomial 13,[148, 145, 4],⟨areaIndex (3,4,7),true,(170203/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(170203/500000)⟩, ⟨areaIndex (1,2,3),true,(68607/200000)⟩, ⟨areaIndex (0,2,8),true,(324309/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(31867/250000)⟩, ⟨areaIndex (0,2,7),true,(101293/1000000)⟩, ⟨areaIndex (4,7,8),true,(77203/500000)⟩,
   ⟨areaIndex (1,2,8),true,(81671/250000)⟩, ⟨areaIndex (0,3,5),true,(220407/500000)⟩, ⟨areaIndex (1,5,7),true,(50823/200000)⟩,
   ⟨areaIndex (0,5,8),true,(127407/500000)⟩, ⟨areaIndex (0,7,8),true,(4063/31250)⟩, ⟨areaIndex (1,2,7),true,(122567/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(68607/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[139, 148, 10, 172, 43, 162, 9],⟨areaIndex (1,7,8),true,(55559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[138, 145, 168, 12, 182, 8, 166],⟨areaIndex (1,2,7),true,(15321/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[138, 6, 164, 0, 26, 5, 174],⟨areaIndex (0,7,8),true,(65009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[137, 153, 162, 131, 181, 11, 174],⟨areaIndex (0,5,8),true,(15947/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[137, 5, 158, 8, 4, 167, 164],⟨areaIndex (1,5,7),true,(254119/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 4, 157],⟨areaIndex (1,2,8),true,(163343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[145, 154, 2, 178, 49, 168, 1],⟨areaIndex (1,7,8),true,(111119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[144, 151, 174, 4, 188, 1, 172],⟨areaIndex (1,2,7),true,(122569/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 1, 160],⟨areaIndex (1,2,8),true,(10209/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(10209/31250)⟩, ⟨areaIndex (1,2,7),true,(122569/1000000)⟩, ⟨areaIndex (1,7,8),true,(111119/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(163343/500000)⟩, ⟨areaIndex (1,5,7),true,(254119/1000000)⟩, ⟨areaIndex (0,5,8),true,(15947/62500)⟩,
   ⟨areaIndex (0,7,8),true,(65009/500000)⟩, ⟨areaIndex (1,2,7),true,(15321/125000)⟩, ⟨areaIndex (1,7,8),true,(55559/500000)⟩,
   ⟨areaIndex (1,2,5),true,(68607/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(10209/31250)⟩,
   ⟨areaIndex (1,7,8),true,(111119/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhStage0
