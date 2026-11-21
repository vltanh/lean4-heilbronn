module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126811/1000000),(16503/25000)), ((213/2000),(201211/500000)), ((227081/500000),(419937/500000)), ((303299/500000),(907/1000)), ((213/2000),(52029/62500)), ((303299/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((413177/1000000),(419937/500000)), ((176349/1000000),(320187/500000)), ((213/2000),(154877/250000)), ((67727/250000),(843667/1000000)), ((813611/1000000),(1)), ((326231/1000000),(5893/8000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3521540333/4000000000)⟩, ⟨areaIndex (2,5,7),false,(169136384147/250000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(15551209/16000000)⟩, ⟨areaIndex (1,4,5),false,(52029/62500)⟩, ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩,
   ⟨areaIndex (1,2,5),false,(366687/500000)⟩, ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(2710837791/3125000000)⟩, ⟨areaIndex (0,1,4),false,(8578766563/12500000000)⟩,
   ⟨areaIndex (0,1,3),false,(2373343573/3125000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303299/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(172356011747/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(355816631/2000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (3521540333/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (169136384147/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478881467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (15551209/16000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (52029/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1980191/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (366687/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332585109/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (873189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2710837791/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (8578766563/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (2373343573/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (172356011747/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (355816631/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 1 2 3 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (0,5,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 0 3 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 3 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 1 3 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 25, 22],⟨areaIndex (3,5,7),false,(585763/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 33, 48, 35, 13],⟨areaIndex (1,2,5),true,(27111/250000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 24, 46, 27, 4],⟨areaIndex (0,2,7),true,(54723/500000)⟩⟩, .regular ⟨.polynomial 3,[28, 23, 27, 25, 5],⟨areaIndex (2,7,9),true,(94479/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 29, 35, 30, 11],⟨areaIndex (3,5,7),true,(181841/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 20, 36, 21, 4],⟨areaIndex (1,3,9),true,(111073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 19, 27, 1, 7],⟨areaIndex (3,5,8),true,(24079/200000)⟩⟩, .regular ⟨.polynomial 7,[41, 45, 33, 53, 5, 49, 12],⟨areaIndex (0,2,8),true,(5079/50000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 32, 44, 34, 45, 33, 18],⟨areaIndex (5,7,9),true,(5369/40000)⟩⟩, .regular ⟨.polynomial 9,[43, 23, 35, 38, 7, 27, 14],⟨areaIndex (2,4,8),true,(5079/50000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 48, 3],⟨areaIndex (0,3,5),true,(61279/200000)⟩⟩, .regular ⟨.polynomial 11,[1, 32, 25],⟨areaIndex (2,4,5),true,(14379/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(14379/50000)⟩, ⟨areaIndex (0,3,5),true,(61279/200000)⟩, ⟨areaIndex (2,4,8),true,(5079/50000)⟩,
   ⟨areaIndex (5,7,9),true,(5369/40000)⟩, ⟨areaIndex (0,2,8),true,(5079/50000)⟩, ⟨areaIndex (3,5,8),true,(24079/200000)⟩,
   ⟨areaIndex (1,3,9),true,(111073/1000000)⟩, ⟨areaIndex (3,5,7),true,(181841/1000000)⟩, ⟨areaIndex (2,7,9),true,(94479/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(54723/500000)⟩, ⟨areaIndex (1,2,5),true,(27111/250000)⟩, ⟨areaIndex (3,5,7),false,(585763/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[12, 8, 3],⟨areaIndex (2,5,7),false,(325841/500000)⟩⟩, .support 13 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [52, 0] ⟨areaIndex (0,2,5),true,(25317/250000)⟩,
   .regular ⟨.polynomial 14,[48],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 16,[43],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,3,4),false,(35621/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[29, 47, 58, 64, 63, 52, 45],⟨areaIndex (2,3,8),true,(8997/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[30, 48, 59, 65, 60, 13, 36],⟨areaIndex (3,8,9),true,(95449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[29, 16, 56, 17, 63, 47, 37],⟨areaIndex (3,4,7),true,(71623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[30, 17, 57, 18, 10, 47, 37],⟨areaIndex (3,5,7),true,(50647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[31, 18, 58, 19, 64, 3, 2],⟨areaIndex (3,7,8),true,(7469/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[31, 16, 61, 65, 59, 38, 14],⟨areaIndex (7,8,9),true,(9739/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(9739/100000)⟩, ⟨areaIndex (3,7,8),true,(7469/62500)⟩, ⟨areaIndex (3,5,7),true,(50647/250000)⟩,
   ⟨areaIndex (3,4,7),true,(71623/500000)⟩, ⟨areaIndex (3,8,9),true,(95449/1000000)⟩, ⟨areaIndex (2,3,8),true,(8997/31250)⟩,
   ⟨areaIndex (2,3,4),false,(35621/50000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(25317/250000)⟩, ⟨areaIndex (2,5,7),false,(325841/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[31, 49, 55, 57, 70, 16, 66],⟨areaIndex (0,7,8),true,(94199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[29, 39, 53, 54, 58, 48, 47],⟨areaIndex (2,7,8),true,(113779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 5, 49, 51, 76, 75, 74],⟨areaIndex (0,1,7),true,(32091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 6, 50, 52, 12, 59, 57],⟨areaIndex (1,5,7),true,(80441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 6, 50, 53, 62, 13],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 7, 51, 54, 13],⟨areaIndex (2,5,7),false,(152853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 8, 52, 55, 14],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 45, 52, 21, 81, 79, 78],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 45, 6, 53, 59, 51, 11],⟨areaIndex (3,4,8),true,(64467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 46, 7, 54, 59, 11],⟨areaIndex (3,5,8),true,(136377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 47, 8, 55, 54, 25],⟨areaIndex (5,8,9),true,(62989/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 48],⟨areaIndex (2,3,5),true,(359677/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(359677/500000)⟩, ⟨areaIndex (5,8,9),true,(62989/500000)⟩, ⟨areaIndex (3,5,8),true,(136377/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64467/500000)⟩, ⟨areaIndex (0,1,8),true,(116991/1000000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (2,5,7),false,(152853/250000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (1,5,7),true,(80441/250000)⟩,
   ⟨areaIndex (0,1,7),true,(32091/250000)⟩, ⟨areaIndex (2,7,8),true,(113779/1000000)⟩, ⟨areaIndex (0,7,8),true,(94199/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[49, 12],⟨areaIndex (2,5,9),true,(17431/25000)⟩⟩, .regular ⟨.polynomial 19,[5, 77, 66],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 78, 5],⟨areaIndex (0,3,4),true,(157467/500000)⟩⟩, .regular ⟨.polynomial 21,[81, 77, 5],⟨areaIndex (0,3,5),true,(322377/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[78, 15, 53],⟨areaIndex (0,5,7),true,(280199/1000000)⟩⟩, .regular ⟨.polynomial 23,[79, 76, 6],⟨areaIndex (0,5,9),true,(155989/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 73, 67],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩, .regular ⟨.polynomial 25,[68, 66, 22],⟨areaIndex (2,3,4),true,(164623/500000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 18, 21],⟨areaIndex (2,3,8),true,(326283/1000000)⟩⟩, .regular ⟨.polynomial 27,[66, 19, 58],⟨areaIndex (2,5,7),true,(299779/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[91, 0, 32, 71, 30],⟨areaIndex (0,2,7),true,(31079/250000)⟩⟩, .regular ⟨.polynomial 28,[4, 1, 32, 72, 31],⟨areaIndex (1,2,7),true,(3997/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3997/31250)⟩, ⟨areaIndex (0,2,7),true,(31079/250000)⟩, ⟨areaIndex (2,5,7),true,(299779/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(326283/1000000)⟩, ⟨areaIndex (2,3,4),true,(164623/500000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(155989/500000)⟩, ⟨areaIndex (0,5,7),true,(280199/1000000)⟩, ⟨areaIndex (0,3,5),true,(322377/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(157467/500000)⟩, ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (2,5,9),true,(17431/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[73, 11, 72, 2, 32],⟨areaIndex (2,7,9),true,(10223/100000)⟩⟩, .regular ⟨.polynomial 5,[81, 64, 80, 65, 18],⟨areaIndex (1,3,9),true,(30403/250000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 67, 74, 69, 32],⟨areaIndex (3,5,9),true,(21209/200000)⟩⟩, .regular ⟨.polynomial 30,[98, 15, 11, 36, 56],⟨areaIndex (0,2,5),true,(39603/250000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 18, 84, 73, 36],⟨areaIndex (1,5,8),true,(26037/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 66, 74, 31, 23],⟨areaIndex (3,5,8),true,(140233/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 92, 18, 22, 39, 96, 59],⟨areaIndex (0,2,8),true,(5577/40000)⟩⟩, .regular ⟨.polynomial 8,[14, 79, 91, 19, 13, 80, 65],⟨areaIndex (5,7,9),true,(140607/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[71, 4, 92, 20, 97, 10, 56],⟨areaIndex (0,3,7),true,(12439/100000)⟩⟩, .regular ⟨.polynomial 33,[99, 20, 37, 5, 98, 78, 41],⟨areaIndex (0,8,9),true,(48849/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 72, 22, 87, 43, 25, 63],⟨areaIndex (2,4,8),true,(3303/25000)⟩⟩, .regular ⟨.polynomial 10,[101, 97, 5],⟨areaIndex (0,3,5),true,(326233/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(326233/1000000)⟩, ⟨areaIndex (2,4,8),true,(3303/25000)⟩, ⟨areaIndex (0,8,9),true,(48849/500000)⟩,
   ⟨areaIndex (0,3,7),true,(12439/100000)⟩, ⟨areaIndex (5,7,9),true,(140607/1000000)⟩, ⟨areaIndex (0,2,8),true,(5577/40000)⟩,
   ⟨areaIndex (3,5,8),true,(140233/1000000)⟩, ⟨areaIndex (1,5,8),true,(26037/250000)⟩, ⟨areaIndex (0,2,5),true,(39603/250000)⟩,
   ⟨areaIndex (3,5,9),true,(21209/200000)⟩, ⟨areaIndex (1,3,9),true,(30403/250000)⟩, ⟨areaIndex (2,7,9),true,(10223/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[12, 91, 85],⟨areaIndex (1,2,3),true,(19619/62500)⟩⟩, .regular ⟨.polynomial 35,[90, 8, 75],⟨areaIndex (1,4,5),true,(72537/250000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 87, 16],⟨areaIndex (3,5,7),false,(514221/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 84, 77],⟨areaIndex (2,4,5),true,(7953/25000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(19619/62500)⟩⟩, .regular ⟨.polynomial 15,[29],⟨areaIndex (3,4,5),false,(140323/500000)⟩⟩,
   .regular ⟨.polynomial 16,[22],⟨areaIndex (2,4,5),false,(335377/500000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(17047/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[79, 97, 108, 36, 109, 18, 85],⟨areaIndex (3,8,9),true,(96877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[78, 20, 105, 22, 116, 75, 72],⟨areaIndex (1,5,7),false,(783107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[79, 21, 106, 23, 31, 26, 87],⟨areaIndex (3,4,7),true,(3147/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[80, 22, 107, 24, 11, 35, 20],⟨areaIndex (3,5,7),true,(110333/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(110333/500000)⟩, ⟨areaIndex (3,4,7),true,(3147/20000)⟩, ⟨areaIndex (1,5,7),false,(783107/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96877/1000000)⟩, ⟨areaIndex (2,3,4),false,(17047/25000)⟩, ⟨areaIndex (2,4,5),false,(335377/500000)⟩,
   ⟨areaIndex (3,4,5),false,(140323/500000)⟩, ⟨areaIndex (1,2,5),true,(19619/62500)⟩, ⟨areaIndex (2,4,5),true,(7953/25000)⟩,
   ⟨areaIndex (3,5,7),false,(514221/1000000)⟩, ⟨areaIndex (1,4,5),true,(72537/250000)⟩, ⟨areaIndex (1,2,3),true,(19619/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[81, 23, 108, 25, 114, 27, 3],⟨areaIndex (3,7,8),true,(24991/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[81, 19, 111, 115, 46, 104, 45],⟨areaIndex (1,7,8),true,(30761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[82, 20, 112, 116, 110, 89, 18],⟨areaIndex (7,8,9),true,(9807/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[82, 100, 106, 27, 43, 20, 117],⟨areaIndex (0,7,8),true,(20569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[80, 90, 23, 105, 15, 32, 40],⟨areaIndex (2,3,8),true,(180559/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[81, 91, 24, 106, 29, 100, 31],⟨areaIndex (2,7,8),true,(119999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[8, 91, 4, 25, 28, 27, 93],⟨areaIndex (3,8,9),true,(98447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 8, 102, 104, 129, 128, 41],⟨areaIndex (0,1,7),true,(6661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 9, 103, 105, 15, 112, 18],⟨areaIndex (1,5,7),true,(338789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[65, 9, 35, 106, 126, 29],⟨areaIndex (0,2,7),true,(2034/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[66, 10, 36, 107, 21, 17],⟨areaIndex (1,2,7),true,(135937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[67, 11, 37, 108, 67],⟨areaIndex (2,5,7),false,(296667/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(296667/500000)⟩, ⟨areaIndex (1,2,7),true,(135937/1000000)⟩, ⟨areaIndex (0,2,7),true,(2034/15625)⟩,
   ⟨areaIndex (1,5,7),true,(338789/1000000)⟩, ⟨areaIndex (0,1,7),true,(6661/50000)⟩, ⟨areaIndex (3,8,9),true,(98447/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(119999/1000000)⟩, ⟨areaIndex (2,3,8),true,(180559/500000)⟩, ⟨areaIndex (0,7,8),true,(20569/200000)⟩,
   ⟨areaIndex (7,8,9),true,(9807/100000)⟩, ⟨areaIndex (1,7,8),true,(30761/250000)⟩, ⟨areaIndex (3,7,8),true,(24991/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[68, 12, 38, 109, 16, 18],⟨areaIndex (3,4,7),false,(415367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[18, 99, 106, 26, 135, 47, 132],⟨areaIndex (0,1,8),true,(24423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 99, 8, 107, 42, 105, 15],⟨areaIndex (3,4,8),true,(28023/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 100, 9, 108, 51, 15],⟨areaIndex (3,5,8),true,(7367/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 101, 10, 109, 51, 32],⟨areaIndex (5,8,9),true,(5253/40000)⟩⟩, .regular ⟨.polynomial 17,[16, 102],⟨areaIndex (2,3,5),true,(144961/200000)⟩⟩,
   .regular ⟨.polynomial 18,[103, 15],⟨areaIndex (2,5,9),true,(2181/3125)⟩⟩, .regular ⟨.polynomial 19,[5, 131, 120],⟨areaIndex (0,1,4),true,(61623/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 35, 117],⟨areaIndex (0,2,3),true,(173783/500000)⟩⟩, .regular ⟨.polynomial 20,[135, 133, 6],⟨areaIndex (0,3,4),true,(65223/200000)⟩⟩,
   .regular ⟨.polynomial 21,[136, 132, 6],⟨areaIndex (0,3,5),true,(16667/50000)⟩⟩, .regular ⟨.polynomial 22,[133, 19, 108],⟨areaIndex (0,5,7),true,(57769/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(57769/200000)⟩, ⟨areaIndex (0,3,5),true,(16667/50000)⟩, ⟨areaIndex (0,3,4),true,(65223/200000)⟩,
   ⟨areaIndex (0,2,3),true,(173783/500000)⟩, ⟨areaIndex (0,1,4),true,(61623/200000)⟩, ⟨areaIndex (2,5,9),true,(2181/3125)⟩,
   ⟨areaIndex (2,3,5),true,(144961/200000)⟩, ⟨areaIndex (5,8,9),true,(5253/40000)⟩, ⟨areaIndex (3,5,8),true,(7367/50000)⟩,
   ⟨areaIndex (3,4,8),true,(28023/200000)⟩, ⟨areaIndex (0,1,8),true,(24423/200000)⟩, ⟨areaIndex (3,4,7),false,(415367/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[134, 38, 7],⟨areaIndex (0,5,9),true,(322023/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 128, 122],⟨areaIndex (1,2,3),true,(321937/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[123, 121, 27],⟨areaIndex (2,3,4),true,(6867/20000)⟩⟩, .regular ⟨.polynomial 27,[120, 21, 112],⟨areaIndex (2,5,7),true,(305999/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 0, 48, 125, 84],⟨areaIndex (0,2,7),true,(66751/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 1, 36, 126, 85],⟨areaIndex (1,2,7),true,(140799/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[127, 11, 126, 2, 86],⟨areaIndex (2,7,9),true,(102937/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 118, 46, 120, 18],⟨areaIndex (0,3,9),true,(100867/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[136, 119, 135, 53, 41],⟨areaIndex (1,3,9),true,(25777/200000)⟩⟩, .regular ⟨.polynomial 29,[15, 122, 129, 124, 37],⟨areaIndex (3,5,9),true,(55769/500000)⟩⟩,
   .regular ⟨.polynomial 30,[153, 16, 11, 41, 111],⟨areaIndex (0,2,5),true,(43441/250000)⟩⟩, .regular ⟨.polynomial 31,[42, 19, 139, 128, 91],⟨areaIndex (1,5,8),true,(11319/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(11319/100000)⟩, ⟨areaIndex (0,2,5),true,(43441/250000)⟩, ⟨areaIndex (3,5,9),true,(55769/500000)⟩,
   ⟨areaIndex (1,3,9),true,(25777/200000)⟩, ⟨areaIndex (0,3,9),true,(100867/1000000)⟩, ⟨areaIndex (2,7,9),true,(102937/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(140799/1000000)⟩, ⟨areaIndex (0,2,7),true,(66751/500000)⟩, ⟨areaIndex (2,5,7),true,(305999/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(6867/20000)⟩, ⟨areaIndex (1,2,3),true,(321937/1000000)⟩, ⟨areaIndex (0,5,9),true,(322023/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[18, 121, 129, 36, 24],⟨areaIndex (3,5,8),true,(74097/500000)⟩⟩, .regular ⟨.polynomial 7,[11, 147, 19, 23, 44, 151, 114],⟨areaIndex (0,2,8),true,(149119/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 134, 146, 20, 13, 135, 120],⟨areaIndex (5,7,9),true,(28639/200000)⟩⟩, .regular ⟨.polynomial 32,[126, 4, 147, 21, 7, 11, 111],⟨areaIndex (0,3,7),true,(129979/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[154, 21, 33, 5, 8, 133, 96],⟨areaIndex (0,8,9),true,(25191/250000)⟩⟩, .regular ⟨.polynomial 9,[15, 127, 23, 142, 48, 26, 118],⟨areaIndex (2,4,8),true,(142743/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 2, 139],⟨areaIndex (0,2,3),true,(356481/1000000)⟩⟩, .regular ⟨.polynomial 10,[157, 153, 6],⟨areaIndex (0,3,5),true,(167097/500000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 147, 141],⟨areaIndex (1,2,3),true,(326799/1000000)⟩⟩, .regular ⟨.polynomial 36,[101, 142, 17],⟨areaIndex (3,5,7),false,(508001/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 139, 132],⟨areaIndex (2,4,5),true,(328743/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(326799/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(326799/1000000)⟩, ⟨areaIndex (2,4,5),true,(328743/1000000)⟩, ⟨areaIndex (3,5,7),false,(508001/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(326799/1000000)⟩, ⟨areaIndex (0,3,5),true,(167097/500000)⟩, ⟨areaIndex (0,2,3),true,(356481/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(142743/1000000)⟩, ⟨areaIndex (0,8,9),true,(25191/250000)⟩, ⟨areaIndex (0,3,7),true,(129979/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(28639/200000)⟩, ⟨areaIndex (0,2,8),true,(149119/1000000)⟩, ⟨areaIndex (3,5,8),true,(74097/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[30],⟨areaIndex (3,4,5),false,(55039/200000)⟩⟩, .regular ⟨.polynomial 16,[22],⟨areaIndex (2,4,5),false,(13133/20000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(671257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[134, 152, 163, 37, 19, 18, 140],⟨areaIndex (3,8,9),true,(6183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[133, 21, 160, 23, 171, 130, 127],⟨areaIndex (1,5,7),false,(391011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[134, 22, 161, 24, 31, 26, 142],⟨areaIndex (3,4,7),true,(40281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[135, 23, 162, 25, 10, 36, 20],⟨areaIndex (3,5,7),true,(28343/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[136, 24, 163, 26, 169, 50, 3],⟨areaIndex (3,7,8),true,(130069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[136, 19, 166, 170, 48, 159, 47],⟨areaIndex (1,7,8),true,(31501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[137, 20, 167, 171, 165, 144, 18],⟨areaIndex (7,8,9),true,(49173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[137, 155, 161, 28, 44, 20, 172],⟨areaIndex (0,7,8),true,(26229/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[135, 145, 23, 160, 14, 32, 41],⟨areaIndex (2,3,8),true,(373513/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(373513/1000000)⟩, ⟨areaIndex (0,7,8),true,(26229/250000)⟩, ⟨areaIndex (7,8,9),true,(49173/500000)⟩,
   ⟨areaIndex (1,7,8),true,(31501/250000)⟩, ⟨areaIndex (3,7,8),true,(130069/1000000)⟩, ⟨areaIndex (3,5,7),true,(28343/125000)⟩,
   ⟨areaIndex (3,4,7),true,(40281/250000)⟩, ⟨areaIndex (1,5,7),false,(391011/500000)⟩, ⟨areaIndex (3,8,9),true,(6183/62500)⟩,
   ⟨areaIndex (2,3,4),false,(671257/1000000)⟩, ⟨areaIndex (2,4,5),false,(13133/20000)⟩, ⟨areaIndex (3,4,5),false,(55039/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[136, 146, 24, 161, 30, 155, 32],⟨areaIndex (2,7,8),true,(24427/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[8, 146, 4, 25, 28, 27, 148],⟨areaIndex (3,8,9),true,(50127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[118, 7, 34, 159, 19, 27],⟨areaIndex (0,2,7),true,(34521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[119, 8, 35, 160, 18, 15],⟨areaIndex (1,2,7),true,(71881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[120, 9, 36, 161, 120],⟨areaIndex (2,5,7),false,(73407/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[121, 10, 37, 162, 14, 16],⟨areaIndex (3,4,7),false,(202091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 152, 159, 24, 188, 46, 185],⟨areaIndex (0,1,8),true,(61733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 152, 6, 160, 40, 158, 13],⟨areaIndex (3,4,8),true,(71717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 153, 7, 161, 50, 13],⟨areaIndex (3,5,8),true,(15069/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 154, 8, 162, 50, 30],⟨areaIndex (5,8,9),true,(66601/500000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 155],⟨areaIndex (2,3,5),true,(729919/1000000)⟩⟩, .regular ⟨.polynomial 18,[156, 13],⟨areaIndex (2,5,9),true,(174549/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(174549/250000)⟩, ⟨areaIndex (2,3,5),true,(729919/1000000)⟩, ⟨areaIndex (5,8,9),true,(66601/500000)⟩,
   ⟨areaIndex (3,5,8),true,(15069/100000)⟩, ⟨areaIndex (3,4,8),true,(71717/500000)⟩, ⟨areaIndex (0,1,8),true,(61733/500000)⟩,
   ⟨areaIndex (3,4,7),false,(202091/500000)⟩, ⟨areaIndex (2,5,7),false,(73407/125000)⟩, ⟨areaIndex (1,2,7),true,(71881/500000)⟩,
   ⟨areaIndex (0,2,7),true,(34521/250000)⟩, ⟨areaIndex (3,8,9),true,(50127/500000)⟩, ⟨areaIndex (2,7,8),true,(24427/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[5, 184, 173],⟨areaIndex (0,1,4),true,(154733/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 170],⟨areaIndex (0,2,3),true,(361063/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[188, 186, 6],⟨areaIndex (0,3,4),true,(164717/500000)⟩⟩, .regular ⟨.polynomial 21,[189, 185, 6],⟨areaIndex (0,3,5),true,(33669/100000)⟩⟩,
   .regular ⟨.polynomial 22,[186, 17, 161],⟨areaIndex (0,5,7),true,(72729/250000)⟩⟩, .regular ⟨.polynomial 23,[187, 36, 7],⟨areaIndex (0,5,9),true,(163483/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 181, 175],⟨areaIndex (1,2,3),true,(164881/500000)⟩⟩, .regular ⟨.polynomial 25,[176, 174, 25],⟨areaIndex (2,3,4),true,(86781/250000)⟩⟩,
   .regular ⟨.polynomial 27,[173, 19, 165],⟨areaIndex (2,5,7),true,(61627/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 46, 178, 137],⟨areaIndex (0,2,7),true,(439/3125)⟩⟩,
   .regular ⟨.polynomial 28,[3, 1, 34, 179, 138],⟨areaIndex (1,2,7),true,(72769/500000)⟩⟩, .regular ⟨.polynomial 3,[180, 11, 179, 2, 139],⟨areaIndex (2,7,9),true,(6449/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(6449/62500)⟩, ⟨areaIndex (1,2,7),true,(72769/500000)⟩, ⟨areaIndex (0,2,7),true,(439/3125)⟩,
   ⟨areaIndex (2,5,7),true,(61627/200000)⟩, ⟨areaIndex (2,3,4),true,(86781/250000)⟩, ⟨areaIndex (1,2,3),true,(164881/500000)⟩,
   ⟨areaIndex (0,5,9),true,(163483/500000)⟩, ⟨areaIndex (0,5,7),true,(72729/250000)⟩, ⟨areaIndex (0,3,5),true,(33669/100000)⟩,
   ⟨areaIndex (0,3,4),true,(164717/500000)⟩, ⟨areaIndex (0,2,3),true,(361063/1000000)⟩, ⟨areaIndex (0,1,4),true,(154733/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[9, 171, 44, 173, 18],⟨areaIndex (0,3,9),true,(26427/250000)⟩⟩, .regular ⟨.polynomial 40,[6, 176, 189, 5, 141],⟨areaIndex (1,3,4),true,(265967/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[190, 173, 189, 52, 40],⟨areaIndex (1,3,9),true,(131469/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 176, 183, 178, 36],⟨areaIndex (3,5,9),true,(28503/250000)⟩⟩,
   .regular ⟨.polynomial 30,[207, 17, 12, 40, 165],⟨areaIndex (0,2,5),true,(44923/250000)⟩⟩, .regular ⟨.polynomial 31,[41, 20, 193, 182, 145],⟨areaIndex (1,5,8),true,(29123/250000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 175, 183, 35, 25],⟨areaIndex (3,5,8),true,(303/2000)⟩⟩, .regular ⟨.polynomial 7,[12, 201, 20, 24, 43, 205, 168],⟨areaIndex (0,2,8),true,(38173/250000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 188, 200, 21, 14, 189, 174],⟨areaIndex (5,7,9),true,(28899/200000)⟩⟩, .regular ⟨.polynomial 32,[180, 4, 201, 22, 8, 12, 165],⟨areaIndex (0,3,7),true,(26617/200000)⟩⟩,
   .regular ⟨.polynomial 33,[208, 22, 32, 5, 9, 187, 150],⟨areaIndex (0,8,9),true,(10229/100000)⟩⟩, .regular ⟨.polynomial 41,[9, 188, 27, 47, 196, 24, 45],⟨areaIndex (1,3,8),true,(53107/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(53107/250000)⟩, ⟨areaIndex (0,8,9),true,(10229/100000)⟩, ⟨areaIndex (0,3,7),true,(26617/200000)⟩,
   ⟨areaIndex (5,7,9),true,(28899/200000)⟩, ⟨areaIndex (0,2,8),true,(38173/250000)⟩, ⟨areaIndex (3,5,8),true,(303/2000)⟩,
   ⟨areaIndex (1,5,8),true,(29123/250000)⟩, ⟨areaIndex (0,2,5),true,(44923/250000)⟩, ⟨areaIndex (3,5,9),true,(28503/250000)⟩,
   ⟨areaIndex (1,3,9),true,(131469/1000000)⟩, ⟨areaIndex (1,3,4),true,(265967/1000000)⟩, ⟨areaIndex (0,3,9),true,(26427/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[199, 189, 40, 48, 0, 15, 152],⟨areaIndex (1,7,8),true,(16071/125000)⟩⟩, .regular ⟨.polynomial 9,[18, 183, 26, 198, 49, 29, 174],⟨areaIndex (2,4,8),true,(146879/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 4, 195],⟨areaIndex (0,2,3),true,(73313/200000)⟩⟩, .regular ⟨.polynomial 10,[213, 209, 8],⟨areaIndex (0,3,5),true,(27/80)⟩⟩,
   .regular ⟨.polynomial 34,[17, 203, 197],⟨areaIndex (1,2,3),true,(165769/500000)⟩⟩, .regular ⟨.polynomial 36,[157, 198, 20],⟨areaIndex (3,5,7),false,(101173/200000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 195, 188],⟨areaIndex (2,4,5),true,(332879/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(165769/500000)⟩⟩,
   .regular ⟨.polynomial 15,[33],⟨areaIndex (3,4,5),false,(270081/1000000)⟩⟩, .regular ⟨.polynomial 16,[25],⟨areaIndex (2,4,5),false,(163219/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(667121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[188, 23, 215, 25, 226, 185, 182],⟨areaIndex (1,5,7),false,(781643/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(781643/1000000)⟩, ⟨areaIndex (2,3,4),false,(667121/1000000)⟩, ⟨areaIndex (2,4,5),false,(163219/250000)⟩,
   ⟨areaIndex (3,4,5),false,(270081/1000000)⟩, ⟨areaIndex (1,2,5),true,(165769/500000)⟩, ⟨areaIndex (2,4,5),true,(332879/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(101173/200000)⟩, ⟨areaIndex (1,2,3),true,(165769/500000)⟩, ⟨areaIndex (0,3,5),true,(27/80)⟩,
   ⟨areaIndex (0,2,3),true,(73313/200000)⟩, ⟨areaIndex (2,4,8),true,(146879/1000000)⟩, ⟨areaIndex (1,7,8),true,(16071/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[189, 24, 216, 26, 33, 28, 197],⟨areaIndex (3,4,7),true,(162207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[190, 25, 217, 27, 9, 38, 21],⟨areaIndex (3,5,7),true,(9191/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[191, 26, 218, 28, 224, 50, 48],⟨areaIndex (3,7,8),true,(66029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[191, 20, 221, 225, 219, 198, 18],⟨areaIndex (7,8,9),true,(24621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[191, 209, 215, 29, 45, 20, 226],⟨areaIndex (0,7,8),true,(21121/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[189, 199, 23, 214, 12, 33, 42],⟨areaIndex (2,3,8),true,(23639/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[190, 200, 24, 215, 31, 209, 33],⟨areaIndex (2,7,8),true,(122903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 200, 18, 25, 28, 27, 202],⟨areaIndex (3,8,9),true,(101033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[172, 6, 35, 213, 17, 27],⟨areaIndex (0,2,7),true,(142957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[173, 7, 36, 214, 16, 13],⟨areaIndex (1,2,7),true,(146627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[174, 8, 37, 215, 174],⟨areaIndex (2,5,7),false,(23369/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[175, 9, 38, 216, 12, 14],⟨areaIndex (3,4,7),false,(39977/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(39977/100000)⟩, ⟨areaIndex (2,5,7),false,(23369/40000)⟩, ⟨areaIndex (1,2,7),true,(146627/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(142957/1000000)⟩, ⟨areaIndex (3,8,9),true,(101033/1000000)⟩, ⟨areaIndex (2,7,8),true,(122903/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(23639/62500)⟩, ⟨areaIndex (0,7,8),true,(21121/200000)⟩, ⟨areaIndex (7,8,9),true,(24621/250000)⟩,
   ⟨areaIndex (3,7,8),true,(66029/500000)⟩, ⟨areaIndex (3,5,7),true,(9191/40000)⟩, ⟨areaIndex (3,4,7),true,(162207/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 206, 213, 22, 242, 47, 239],⟨areaIndex (0,1,8),true,(61917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 206, 6, 214, 41, 212, 12],⟨areaIndex (3,4,8),true,(144469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 207, 7, 215, 51, 12],⟨areaIndex (3,5,8),true,(152769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 208, 8, 216, 51, 30],⟨areaIndex (5,8,9),true,(134143/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 209],⟨areaIndex (2,3,5),true,(182977/250000)⟩⟩, .regular ⟨.polynomial 18,[210, 13],⟨areaIndex (2,5,9),true,(349167/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 238, 227],⟨areaIndex (0,1,4),true,(154917/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 224],⟨areaIndex (0,2,3),true,(184521/500000)⟩⟩,
   .regular ⟨.polynomial 20,[242, 240, 6],⟨areaIndex (0,3,4),true,(330469/1000000)⟩⟩, .regular ⟨.polynomial 21,[243, 239, 6],⟨areaIndex (0,3,5),true,(338769/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[240, 17, 215],⟨areaIndex (0,5,7),true,(58321/200000)⟩⟩, .regular ⟨.polynomial 23,[241, 36, 7],⟨areaIndex (0,5,9),true,(329433/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(329433/1000000)⟩, ⟨areaIndex (0,5,7),true,(58321/200000)⟩, ⟨areaIndex (0,3,5),true,(338769/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(330469/1000000)⟩, ⟨areaIndex (0,2,3),true,(184521/500000)⟩, ⟨areaIndex (0,1,4),true,(154917/500000)⟩,
   ⟨areaIndex (2,5,9),true,(349167/500000)⟩, ⟨areaIndex (2,3,5),true,(182977/250000)⟩, ⟨areaIndex (5,8,9),true,(134143/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(152769/1000000)⟩, ⟨areaIndex (3,4,8),true,(144469/1000000)⟩, ⟨areaIndex (0,1,8),true,(61917/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[14, 235, 229],⟨areaIndex (1,2,3),true,(332627/1000000)⟩⟩, .regular ⟨.polynomial 25,[230, 228, 24],⟨areaIndex (2,3,4),true,(348207/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[227, 19, 219],⟨areaIndex (2,5,7),true,(308903/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 46, 232, 191],⟨areaIndex (0,2,7),true,(144111/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 1, 32, 233, 192],⟨areaIndex (1,2,7),true,(147279/1000000)⟩⟩, .regular ⟨.polynomial 3,[234, 11, 233, 2, 193],⟨areaIndex (2,7,9),true,(103277/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 225, 44, 227, 18],⟨areaIndex (0,3,9),true,(53919/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 230, 243, 5, 195],⟨areaIndex (1,3,4),true,(53397/200000)⟩⟩,
   .regular ⟨.polynomial 5,[244, 227, 243, 52, 38],⟨areaIndex (1,3,9),true,(132479/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 230, 237, 232, 34],⟨areaIndex (3,5,9),true,(28749/250000)⟩⟩,
   .regular ⟨.polynomial 30,[261, 17, 12, 38, 219],⟨areaIndex (0,2,5),true,(91093/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 20, 247, 236, 199],⟨areaIndex (1,5,8),true,(2951/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(2951/25000)⟩, ⟨areaIndex (0,2,5),true,(91093/500000)⟩, ⟨areaIndex (3,5,9),true,(28749/250000)⟩,
   ⟨areaIndex (1,3,9),true,(132479/1000000)⟩, ⟨areaIndex (1,3,4),true,(53397/200000)⟩, ⟨areaIndex (0,3,9),true,(53919/500000)⟩,
   ⟨areaIndex (2,7,9),true,(103277/1000000)⟩, ⟨areaIndex (1,2,7),true,(147279/1000000)⟩, ⟨areaIndex (0,2,7),true,(144111/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(308903/1000000)⟩, ⟨areaIndex (2,3,4),true,(348207/1000000)⟩, ⟨areaIndex (1,2,3),true,(332627/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[19, 229, 237, 34, 25],⟨areaIndex (3,5,8),true,(30617/200000)⟩⟩, .regular ⟨.polynomial 7,[12, 255, 20, 24, 41, 259, 222],⟨areaIndex (0,2,8),true,(153927/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 242, 254, 21, 14, 243, 228],⟨areaIndex (5,7,9),true,(145047/1000000)⟩⟩, .regular ⟨.polynomial 32,[234, 4, 255, 22, 8, 12, 219],⟨areaIndex (0,3,7),true,(67199/500000)⟩⟩,
   .regular ⟨.polynomial 33,[262, 22, 32, 5, 9, 241, 204],⟨areaIndex (0,8,9),true,(20591/200000)⟩⟩, .regular ⟨.polynomial 41,[9, 242, 27, 45, 250, 24, 43],⟨areaIndex (1,3,8),true,(215651/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[253, 243, 39, 46, 0, 15, 206],⟨areaIndex (1,7,8),true,(131253/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 237, 26, 252, 47, 29, 228],⟨areaIndex (2,4,8),true,(9273/62500)⟩⟩,
   .regular ⟨.polynomial 39,[16, 4, 249],⟨areaIndex (0,2,3),true,(371509/1000000)⟩⟩, .regular ⟨.polynomial 10,[267, 263, 8],⟨areaIndex (0,3,5),true,(67817/200000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 257, 251],⟨areaIndex (1,2,3),true,(333279/1000000)⟩⟩, .regular ⟨.polynomial 36,[211, 252, 20],⟨areaIndex (3,5,7),false,(505097/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(505097/1000000)⟩, ⟨areaIndex (1,2,3),true,(333279/1000000)⟩, ⟨areaIndex (0,3,5),true,(67817/200000)⟩,
   ⟨areaIndex (0,2,3),true,(371509/1000000)⟩, ⟨areaIndex (2,4,8),true,(9273/62500)⟩, ⟨areaIndex (1,7,8),true,(131253/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(215651/1000000)⟩, ⟨areaIndex (0,8,9),true,(20591/200000)⟩, ⟨areaIndex (0,3,7),true,(67199/500000)⟩,
   ⟨areaIndex (5,7,9),true,(145047/1000000)⟩, ⟨areaIndex (0,2,8),true,(153927/1000000)⟩, ⟨areaIndex (3,5,8),true,(30617/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[4, 249, 242],⟨areaIndex (2,4,5),true,(10449/31250)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(333279/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[33],⟨areaIndex (3,4,5),false,(67023/250000)⟩⟩, .regular ⟨.polynomial 16,[25],⟨areaIndex (2,4,5),false,(651793/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(20801/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[242, 23, 269, 25, 280, 239, 236],⟨areaIndex (1,5,7),false,(781501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[243, 24, 270, 26, 33, 28, 251],⟨areaIndex (3,4,7),true,(162537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[244, 25, 271, 27, 9, 38, 21],⟨areaIndex (3,5,7),true,(231013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[245, 26, 272, 28, 278, 50, 48],⟨areaIndex (3,7,8),true,(132889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[245, 20, 275, 279, 273, 252, 18],⟨areaIndex (7,8,9),true,(98543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[245, 263, 269, 29, 45, 20, 280],⟨areaIndex (0,7,8),true,(105829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[243, 253, 23, 268, 12, 33, 42],⟨areaIndex (2,3,8),true,(379929/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(379929/1000000)⟩, ⟨areaIndex (0,7,8),true,(105829/1000000)⟩, ⟨areaIndex (7,8,9),true,(98543/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(132889/1000000)⟩, ⟨areaIndex (3,5,7),true,(231013/1000000)⟩, ⟨areaIndex (3,4,7),true,(162537/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(781501/1000000)⟩, ⟨areaIndex (2,3,4),false,(20801/31250)⟩, ⟨areaIndex (2,4,5),false,(651793/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(67023/250000)⟩, ⟨areaIndex (1,2,5),true,(333279/1000000)⟩, ⟨areaIndex (2,4,5),true,(10449/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[244, 254, 24, 269, 31, 263, 33],⟨areaIndex (2,7,8),true,(123183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 254, 18, 25, 28, 27, 256],⟨areaIndex (3,8,9),true,(6337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[226, 6, 35, 267, 17, 27],⟨areaIndex (0,2,7),true,(145207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[227, 7, 36, 268, 16, 13],⟨areaIndex (1,2,7),true,(923/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[228, 8, 37, 269, 228],⟨areaIndex (2,5,7),false,(582987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[229, 9, 38, 270, 12, 14],⟨areaIndex (3,4,7),false,(99543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 260, 267, 22, 296, 47, 293],⟨areaIndex (0,1,8),true,(61969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 260, 6, 268, 41, 266, 12],⟨areaIndex (3,4,8),true,(36201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 261, 7, 269, 51, 12],⟨areaIndex (3,5,8),true,(19201/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 262, 8, 270, 51, 30],⟨areaIndex (5,8,9),true,(67269/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 263],⟨areaIndex (2,3,5),true,(732739/1000000)⟩⟩, .regular ⟨.polynomial 18,[264, 13],⟨areaIndex (2,5,9),true,(698393/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(698393/1000000)⟩, ⟨areaIndex (2,3,5),true,(732739/1000000)⟩, ⟨areaIndex (5,8,9),true,(67269/500000)⟩,
   ⟨areaIndex (3,5,8),true,(19201/125000)⟩, ⟨areaIndex (3,4,8),true,(36201/250000)⟩, ⟨areaIndex (0,1,8),true,(61969/500000)⟩,
   ⟨areaIndex (3,4,7),false,(99543/250000)⟩, ⟨areaIndex (2,5,7),false,(582987/1000000)⟩, ⟨areaIndex (1,2,7),true,(923/6250)⟩,
   ⟨areaIndex (0,2,7),true,(145207/1000000)⟩, ⟨areaIndex (3,8,9),true,(6337/62500)⟩, ⟨areaIndex (2,7,8),true,(123183/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[5, 292, 281],⟨areaIndex (0,1,4),true,(154969/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 278],⟨areaIndex (0,2,3),true,(74521/200000)⟩⟩,
   .regular ⟨.polynomial 20,[296, 294, 6],⟨areaIndex (0,3,4),true,(82701/250000)⟩⟩, .regular ⟨.polynomial 21,[297, 293, 6],⟨areaIndex (0,3,5),true,(42451/125000)⟩⟩,
   .regular ⟨.polynomial 22,[294, 17, 269],⟨areaIndex (0,5,7),true,(291829/1000000)⟩⟩, .regular ⟨.polynomial 23,[295, 36, 7],⟨areaIndex (0,5,9),true,(330493/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 289, 283],⟨areaIndex (1,2,3),true,(4171/12500)⟩⟩, .regular ⟨.polynomial 25,[284, 282, 24],⟨areaIndex (2,3,4),true,(348537/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[281, 19, 273],⟨areaIndex (2,5,7),true,(309183/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 46, 286, 245],⟨areaIndex (0,2,7),true,(4553/31250)⟩⟩,
   .regular ⟨.polynomial 28,[3, 1, 32, 287, 246],⟨areaIndex (1,2,7),true,(147919/1000000)⟩⟩, .regular ⟨.polynomial 3,[288, 11, 287, 2, 247],⟨areaIndex (2,7,9),true,(6457/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(6457/62500)⟩, ⟨areaIndex (1,2,7),true,(147919/1000000)⟩, ⟨areaIndex (0,2,7),true,(4553/31250)⟩,
   ⟨areaIndex (2,5,7),true,(309183/1000000)⟩, ⟨areaIndex (2,3,4),true,(348537/1000000)⟩, ⟨areaIndex (1,2,3),true,(4171/12500)⟩,
   ⟨areaIndex (0,5,9),true,(330493/1000000)⟩, ⟨areaIndex (0,5,7),true,(291829/1000000)⟩, ⟨areaIndex (0,3,5),true,(42451/125000)⟩,
   ⟨areaIndex (0,3,4),true,(82701/250000)⟩, ⟨areaIndex (0,2,3),true,(74521/200000)⟩, ⟨areaIndex (0,1,4),true,(154969/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[9, 279, 44, 281, 18],⟨areaIndex (0,3,9),true,(6791/62500)⟩⟩, .regular ⟨.polynomial 40,[6, 284, 297, 5, 249],⟨areaIndex (1,3,4),true,(133657/500000)⟩⟩,
   .regular ⟨.polynomial 5,[298, 281, 297, 52, 38],⟨areaIndex (1,3,9),true,(66431/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 284, 291, 286, 34],⟨areaIndex (3,5,9),true,(115369/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[315, 17, 12, 38, 273],⟨areaIndex (0,2,5),true,(91571/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 20, 301, 290, 253],⟨areaIndex (1,5,8),true,(118641/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 283, 291, 34, 25],⟨areaIndex (3,5,8),true,(7687/50000)⟩⟩, .regular ⟨.polynomial 7,[12, 309, 20, 24, 41, 313, 276],⟨areaIndex (0,2,8),true,(15437/100000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 296, 308, 21, 14, 297, 282],⟨areaIndex (5,7,9),true,(72637/500000)⟩⟩, .regular ⟨.polynomial 32,[288, 4, 309, 22, 8, 12, 273],⟨areaIndex (0,3,7),true,(33727/250000)⟩⟩,
   .regular ⟨.polynomial 33,[316, 22, 32, 5, 9, 295, 258],⟨areaIndex (0,8,9),true,(12903/125000)⟩⟩, .regular ⟨.polynomial 41,[9, 296, 27, 45, 304, 24, 43],⟨areaIndex (1,3,8),true,(216733/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(216733/1000000)⟩, ⟨areaIndex (0,8,9),true,(12903/125000)⟩, ⟨areaIndex (0,3,7),true,(33727/250000)⟩,
   ⟨areaIndex (5,7,9),true,(72637/500000)⟩, ⟨areaIndex (0,2,8),true,(15437/100000)⟩, ⟨areaIndex (3,5,8),true,(7687/50000)⟩,
   ⟨areaIndex (1,5,8),true,(118641/1000000)⟩, ⟨areaIndex (0,2,5),true,(91571/500000)⟩, ⟨areaIndex (3,5,9),true,(115369/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(66431/500000)⟩, ⟨areaIndex (1,3,4),true,(133657/500000)⟩, ⟨areaIndex (0,3,9),true,(6791/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[307, 297, 39, 46, 0, 15, 260],⟨areaIndex (1,7,8),true,(132247/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 291, 26, 306, 47, 29, 282],⟨areaIndex (2,4,8),true,(148911/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 4, 303],⟨areaIndex (0,2,3),true,(93401/250000)⟩⟩, .regular ⟨.polynomial 10,[321, 317, 8],⟨areaIndex (0,3,5),true,(16987/50000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 311, 305],⟨areaIndex (1,2,3),true,(333919/1000000)⟩⟩, .regular ⟨.polynomial 36,[265, 306, 20],⟨areaIndex (3,5,7),false,(504817/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 303, 296],⟨areaIndex (2,4,5),true,(334911/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(333919/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[33],⟨areaIndex (3,4,5),false,(267261/1000000)⟩⟩, .regular ⟨.polynomial 16,[25],⟨areaIndex (2,4,5),false,(651463/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(665089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[296, 23, 323, 25, 334, 293, 290],⟨areaIndex (1,5,7),false,(781447/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(781447/1000000)⟩, ⟨areaIndex (2,3,4),false,(665089/1000000)⟩, ⟨areaIndex (2,4,5),false,(651463/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(267261/1000000)⟩, ⟨areaIndex (1,2,5),true,(333919/1000000)⟩, ⟨areaIndex (2,4,5),true,(334911/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(504817/1000000)⟩, ⟨areaIndex (1,2,3),true,(333919/1000000)⟩, ⟨areaIndex (0,3,5),true,(16987/50000)⟩,
   ⟨areaIndex (0,2,3),true,(93401/250000)⟩, ⟨areaIndex (2,4,8),true,(148911/1000000)⟩, ⟨areaIndex (1,7,8),true,(132247/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[297, 24, 324, 26, 33, 28, 305],⟨areaIndex (3,4,7),true,(40661/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[298, 25, 325, 27, 9, 38, 21],⟨areaIndex (3,5,7),true,(231501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[299, 26, 326, 28, 332, 50, 48],⟨areaIndex (3,7,8),true,(133211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[299, 20, 329, 333, 327, 306, 18],⟨areaIndex (7,8,9),true,(98567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[299, 317, 323, 29, 45, 20, 334],⟨areaIndex (0,7,8),true,(21181/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[297, 307, 23, 322, 12, 33, 42],⟨areaIndex (2,3,8),true,(380557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[298, 308, 24, 323, 31, 317, 33],⟨areaIndex (2,7,8),true,(61643/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 308, 18, 25, 28, 27, 310],⟨areaIndex (3,8,9),true,(101529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[280, 6, 35, 321, 17, 27],⟨areaIndex (0,2,7),true,(73067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[281, 7, 36, 322, 16, 13],⟨areaIndex (1,2,7),true,(74033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[282, 8, 37, 323, 282],⟨areaIndex (2,5,7),false,(582499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[283, 9, 38, 324, 12, 14],⟨areaIndex (3,4,7),false,(397579/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(397579/1000000)⟩, ⟨areaIndex (2,5,7),false,(582499/1000000)⟩, ⟨areaIndex (1,2,7),true,(74033/500000)⟩,
   ⟨areaIndex (0,2,7),true,(73067/500000)⟩, ⟨areaIndex (3,8,9),true,(101529/1000000)⟩, ⟨areaIndex (2,7,8),true,(61643/500000)⟩,
   ⟨areaIndex (2,3,8),true,(380557/1000000)⟩, ⟨areaIndex (0,7,8),true,(21181/200000)⟩, ⟨areaIndex (7,8,9),true,(98567/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(133211/1000000)⟩, ⟨areaIndex (3,5,7),true,(231501/1000000)⟩, ⟨areaIndex (3,4,7),true,(40661/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 314, 321, 22, 350, 47, 347],⟨areaIndex (0,1,8),true,(123969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 314, 6, 322, 41, 320, 12],⟨areaIndex (3,4,8),true,(144917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 315, 7, 323, 51, 12],⟨areaIndex (3,5,8),true,(153947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 316, 8, 324, 51, 30],⟨areaIndex (5,8,9),true,(134697/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 317],⟨areaIndex (2,3,5),true,(733061/1000000)⟩⟩, .regular ⟨.polynomial 18,[318, 13],⟨areaIndex (2,5,9),true,(698417/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 346, 335],⟨areaIndex (0,1,4),true,(309969/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 332],⟨areaIndex (0,2,3),true,(187021/500000)⟩⟩,
   .regular ⟨.polynomial 20,[350, 348, 6],⟨areaIndex (0,3,4),true,(330917/1000000)⟩⟩, .regular ⟨.polynomial 21,[351, 347, 6],⟨areaIndex (0,3,5),true,(339947/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[348, 17, 323],⟨areaIndex (0,5,7),true,(58381/200000)⟩⟩, .regular ⟨.polynomial 23,[349, 36, 7],⟨areaIndex (0,5,9),true,(330921/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(330921/1000000)⟩, ⟨areaIndex (0,5,7),true,(58381/200000)⟩, ⟨areaIndex (0,3,5),true,(339947/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(330917/1000000)⟩, ⟨areaIndex (0,2,3),true,(187021/500000)⟩, ⟨areaIndex (0,1,4),true,(309969/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(698417/1000000)⟩, ⟨areaIndex (2,3,5),true,(733061/1000000)⟩, ⟨areaIndex (5,8,9),true,(134697/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(153947/1000000)⟩, ⟨areaIndex (3,4,8),true,(144917/1000000)⟩, ⟨areaIndex (0,1,8),true,(123969/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[14, 343, 337],⟨areaIndex (1,2,3),true,(167033/500000)⟩⟩, .regular ⟨.polynomial 25,[338, 336, 24],⟨areaIndex (2,3,4),true,(87161/250000)⟩⟩,
   .regular ⟨.polynomial 27,[335, 19, 327],⟨areaIndex (2,5,7),true,(154643/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 46, 340, 299],⟨areaIndex (0,2,7),true,(73163/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 1, 32, 341, 300],⟨areaIndex (1,2,7),true,(74077/500000)⟩⟩, .regular ⟨.polynomial 3,[342, 11, 341, 2, 301],⟨areaIndex (2,7,9),true,(4133/40000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 333, 44, 335, 18],⟨areaIndex (0,3,9),true,(108963/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 338, 351, 5, 303],⟨areaIndex (1,3,4),true,(10697/40000)⟩⟩,
   .regular ⟨.polynomial 5,[352, 335, 351, 52, 38],⟨areaIndex (1,3,9),true,(33251/250000)⟩⟩, .regular ⟨.polynomial 29,[16, 338, 345, 340, 34],⟨areaIndex (3,5,9),true,(28877/250000)⟩⟩,
   .regular ⟨.polynomial 30,[369, 17, 12, 38, 327],⟨areaIndex (0,2,5),true,(91753/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 20, 355, 344, 307],⟨areaIndex (1,5,8),true,(59437/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(59437/500000)⟩, ⟨areaIndex (0,2,5),true,(91753/500000)⟩, ⟨areaIndex (3,5,9),true,(28877/250000)⟩,
   ⟨areaIndex (1,3,9),true,(33251/250000)⟩, ⟨areaIndex (1,3,4),true,(10697/40000)⟩, ⟨areaIndex (0,3,9),true,(108963/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(4133/40000)⟩, ⟨areaIndex (1,2,7),true,(74077/500000)⟩, ⟨areaIndex (0,2,7),true,(73163/500000)⟩,
   ⟨areaIndex (2,5,7),true,(154643/500000)⟩, ⟨areaIndex (2,3,4),true,(87161/250000)⟩, ⟨areaIndex (1,2,3),true,(167033/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[19, 337, 345, 34, 25],⟨areaIndex (3,5,8),true,(153999/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 363, 20, 24, 41, 367, 330],⟨areaIndex (0,2,8),true,(154529/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 350, 362, 21, 14, 351, 336],⟨areaIndex (5,7,9),true,(72681/500000)⟩⟩, .regular ⟨.polynomial 32,[342, 4, 363, 22, 8, 12, 327],⟨areaIndex (0,3,7),true,(135101/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[370, 22, 32, 5, 9, 349, 312],⟨areaIndex (0,8,9),true,(51663/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 350, 27, 45, 358, 24, 43],⟨areaIndex (1,3,8),true,(13569/62500)⟩⟩,
   .regular ⟨.polynomial 42,[361, 351, 39, 46, 0, 15, 314],⟨areaIndex (1,7,8),true,(13261/100000)⟩⟩, .regular ⟨.polynomial 9,[18, 345, 26, 360, 47, 29, 336],⟨areaIndex (2,4,8),true,(14911/100000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 4, 357],⟨areaIndex (0,2,3),true,(374427/1000000)⟩⟩, .regular ⟨.polynomial 10,[375, 371, 8],⟨areaIndex (0,3,5),true,(339999/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 365, 359],⟨areaIndex (1,2,3),true,(167077/500000)⟩⟩, .regular ⟨.polynomial 36,[319, 360, 20],⟨areaIndex (3,5,7),false,(252357/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(252357/500000)⟩, ⟨areaIndex (1,2,3),true,(167077/500000)⟩, ⟨areaIndex (0,3,5),true,(339999/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(374427/1000000)⟩, ⟨areaIndex (2,4,8),true,(14911/100000)⟩, ⟨areaIndex (1,7,8),true,(13261/100000)⟩,
   ⟨areaIndex (1,3,8),true,(13569/62500)⟩, ⟨areaIndex (0,8,9),true,(51663/500000)⟩, ⟨areaIndex (0,3,7),true,(135101/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(72681/500000)⟩, ⟨areaIndex (0,2,8),true,(154529/1000000)⟩, ⟨areaIndex (3,5,8),true,(153999/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[4, 357, 350],⟨areaIndex (2,4,5),true,(33511/100000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (1,2,5),true,(167077/500000)⟩⟩,
   .regular ⟨.polynomial 15,[33],⟨areaIndex (3,4,5),false,(266939/1000000)⟩⟩, .regular ⟨.polynomial 16,[25],⟨areaIndex (2,4,5),false,(162839/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(66489/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[350, 23, 377, 25, 388, 347, 344],⟨areaIndex (1,5,7),false,(781427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[351, 24, 378, 26, 33, 28, 359],⟨areaIndex (3,4,7),true,(162679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[352, 25, 379, 27, 9, 38, 21],⟨areaIndex (3,5,7),true,(115843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[353, 26, 380, 28, 386, 50, 48],⟨areaIndex (3,7,8),true,(33333/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[353, 20, 383, 387, 381, 360, 18],⟨areaIndex (7,8,9),true,(6161/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[353, 371, 377, 29, 45, 20, 388],⟨areaIndex (0,7,8),true,(26483/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[351, 361, 23, 376, 12, 33, 42],⟨areaIndex (2,3,8),true,(380787/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(380787/1000000)⟩, ⟨areaIndex (0,7,8),true,(26483/250000)⟩, ⟨areaIndex (7,8,9),true,(6161/62500)⟩,
   ⟨areaIndex (3,7,8),true,(33333/250000)⟩, ⟨areaIndex (3,5,7),true,(115843/500000)⟩, ⟨areaIndex (3,4,7),true,(162679/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(781427/1000000)⟩, ⟨areaIndex (2,3,4),false,(66489/100000)⟩, ⟨areaIndex (2,4,5),false,(162839/250000)⟩,
   ⟨areaIndex (3,4,5),false,(266939/1000000)⟩, ⟨areaIndex (1,2,5),true,(167077/500000)⟩, ⟨areaIndex (2,4,5),true,(33511/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[352, 362, 24, 377, 31, 371, 33],⟨areaIndex (2,7,8),true,(30831/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 362, 18, 25, 28, 27, 364],⟨areaIndex (3,8,9),true,(5079/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[334, 6, 35, 375, 17, 27],⟨areaIndex (0,2,7),true,(29299/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[335, 7, 36, 376, 16, 13],⟨areaIndex (1,2,7),true,(9263/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[336, 8, 37, 377, 336],⟨areaIndex (2,5,7),false,(291157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[337, 9, 38, 378, 12, 14],⟨areaIndex (3,4,7),false,(4967/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 368, 375, 22, 404, 47, 401],⟨areaIndex (0,1,8),true,(61989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 368, 6, 376, 41, 374, 12],⟨areaIndex (3,4,8),true,(36239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 369, 7, 377, 51, 12],⟨areaIndex (3,5,8),true,(154077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 370, 8, 378, 51, 30],⟨areaIndex (5,8,9),true,(134757/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 371],⟨areaIndex (2,3,5),true,(366591/500000)⟩⟩, .regular ⟨.polynomial 18,[372, 13],⟨areaIndex (2,5,9),true,(349213/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(349213/500000)⟩, ⟨areaIndex (2,3,5),true,(366591/500000)⟩, ⟨areaIndex (5,8,9),true,(134757/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(154077/1000000)⟩, ⟨areaIndex (3,4,8),true,(36239/250000)⟩, ⟨areaIndex (0,1,8),true,(61989/500000)⟩,
   ⟨areaIndex (3,4,7),false,(4967/12500)⟩, ⟨areaIndex (2,5,7),false,(291157/500000)⟩, ⟨areaIndex (1,2,7),true,(9263/62500)⟩,
   ⟨areaIndex (0,2,7),true,(29299/200000)⟩, ⟨areaIndex (3,8,9),true,(5079/50000)⟩, ⟨areaIndex (2,7,8),true,(30831/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 19,[5, 400, 389],⟨areaIndex (0,1,4),true,(154989/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 386],⟨areaIndex (0,2,3),true,(93649/250000)⟩⟩,
   .regular ⟨.polynomial 20,[404, 402, 6],⟨areaIndex (0,3,4),true,(82739/250000)⟩⟩, .regular ⟨.polynomial 21,[405, 401, 6],⟨areaIndex (0,3,5),true,(340077/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[402, 17, 377],⟨areaIndex (0,5,7),true,(72983/250000)⟩⟩, .regular ⟨.polynomial 23,[403, 36, 7],⟨areaIndex (0,5,9),true,(331083/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 397, 391],⟨areaIndex (1,2,3),true,(5222/15625)⟩⟩, .regular ⟨.polynomial 25,[392, 390, 24],⟨areaIndex (2,3,4),true,(348679/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[389, 19, 381],⟨areaIndex (2,5,7),true,(77331/250000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 46, 394, 353],⟨areaIndex (0,2,7),true,(18321/125000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 1, 32, 395, 354],⟨areaIndex (1,2,7),true,(148241/1000000)⟩⟩, .regular ⟨.polynomial 3,[396, 11, 395, 2, 355],⟨areaIndex (2,7,9),true,(10333/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(10333/100000)⟩, ⟨areaIndex (1,2,7),true,(148241/1000000)⟩, ⟨areaIndex (0,2,7),true,(18321/125000)⟩,
   ⟨areaIndex (2,5,7),true,(77331/250000)⟩, ⟨areaIndex (2,3,4),true,(348679/1000000)⟩, ⟨areaIndex (1,2,3),true,(5222/15625)⟩,
   ⟨areaIndex (0,5,9),true,(331083/1000000)⟩, ⟨areaIndex (0,5,7),true,(72983/250000)⟩, ⟨areaIndex (0,3,5),true,(340077/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(82739/250000)⟩, ⟨areaIndex (0,2,3),true,(93649/250000)⟩, ⟨areaIndex (0,1,4),true,(154989/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[9, 387, 44, 389, 18],⟨areaIndex (0,3,9),true,(54539/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 392, 405, 5, 357],⟨areaIndex (1,3,4),true,(267463/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[406, 389, 405, 52, 38],⟨areaIndex (1,3,9),true,(133057/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 392, 399, 394, 34],⟨areaIndex (3,5,9),true,(2889/25000)⟩⟩,
   .regular ⟨.polynomial 30,[423, 17, 12, 38, 381],⟨areaIndex (0,2,5),true,(91821/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 20, 409, 398, 361],⟨areaIndex (1,5,8),true,(59481/500000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 391, 399, 34, 25],⟨areaIndex (3,5,8),true,(9631/62500)⟩⟩, .regular ⟨.polynomial 7,[12, 417, 20, 24, 41, 421, 384],⟨areaIndex (0,2,8),true,(154587/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 404, 416, 21, 14, 405, 390],⟨areaIndex (5,7,9),true,(29079/200000)⟩⟩, .regular ⟨.polynomial 32,[396, 4, 417, 22, 8, 12, 381],⟨areaIndex (0,3,7),true,(135173/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[424, 22, 32, 5, 9, 403, 366],⟨areaIndex (0,8,9),true,(20673/200000)⟩⟩, .regular ⟨.polynomial 41,[9, 404, 27, 45, 412, 24, 43],⟨areaIndex (1,3,8),true,(43447/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(43447/200000)⟩, ⟨areaIndex (0,8,9),true,(20673/200000)⟩, ⟨areaIndex (0,3,7),true,(135173/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29079/200000)⟩, ⟨areaIndex (0,2,8),true,(154587/1000000)⟩, ⟨areaIndex (3,5,8),true,(9631/62500)⟩,
   ⟨areaIndex (1,5,8),true,(59481/500000)⟩, ⟨areaIndex (0,2,5),true,(91821/500000)⟩, ⟨areaIndex (3,5,9),true,(2889/25000)⟩,
   ⟨areaIndex (1,3,9),true,(133057/1000000)⟩, ⟨areaIndex (1,3,4),true,(267463/1000000)⟩, ⟨areaIndex (0,3,9),true,(54539/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 42,[415, 405, 39, 46, 0, 15, 368],⟨areaIndex (1,7,8),true,(132743/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 399, 26, 414, 47, 29, 390],⟨areaIndex (2,4,8),true,(74591/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 4, 411],⟨areaIndex (0,2,3),true,(374741/1000000)⟩⟩, .regular ⟨.polynomial 10,[429, 425, 8],⟨areaIndex (0,3,5),true,(5314/15625)⟩⟩,
   .regular ⟨.polynomial 34,[17, 419, 413],⟨areaIndex (1,2,3),true,(334241/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 410, 403],⟨areaIndex (2,4,5),true,(167591/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(334241/1000000)⟩⟩, .regular ⟨.polynomial 15,[32],⟨areaIndex (3,4,5),false,(133409/500000)⟩⟩,
   .regular ⟨.polynomial 16,[24],⟨areaIndex (2,4,5),false,(651321/1000000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(332409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[403, 22, 430, 24, 441, 400, 397],⟨areaIndex (1,5,7),false,(781419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[404, 23, 431, 25, 32, 27, 412],⟨areaIndex (3,4,7),true,(162691/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(162691/1000000)⟩, ⟨areaIndex (1,5,7),false,(781419/1000000)⟩, ⟨areaIndex (2,3,4),false,(332409/500000)⟩,
   ⟨areaIndex (2,4,5),false,(651321/1000000)⟩, ⟨areaIndex (3,4,5),false,(133409/500000)⟩, ⟨areaIndex (1,2,5),true,(334241/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(167591/500000)⟩, ⟨areaIndex (1,2,3),true,(334241/1000000)⟩, ⟨areaIndex (0,3,5),true,(5314/15625)⟩,
   ⟨areaIndex (0,2,3),true,(374741/1000000)⟩, ⟨areaIndex (2,4,8),true,(74591/500000)⟩, ⟨areaIndex (1,7,8),true,(132743/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[405, 24, 432, 26, 8, 37, 20],⟨areaIndex (3,5,7),true,(57939/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[406, 25, 433, 27, 439, 49, 47],⟨areaIndex (3,7,8),true,(133377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[406, 19, 436, 440, 434, 413, 17],⟨areaIndex (7,8,9),true,(4929/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[406, 424, 430, 28, 44, 19, 441],⟨areaIndex (0,7,8),true,(105941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[404, 414, 22, 429, 11, 32, 41],⟨areaIndex (2,3,8),true,(47609/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[405, 415, 23, 430, 30, 424, 32],⟨areaIndex (2,7,8),true,(61669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 415, 17, 24, 27, 26, 417],⟨areaIndex (3,8,9),true,(101599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[387, 6, 34, 428, 16, 26],⟨areaIndex (0,2,7),true,(146631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[388, 7, 35, 429, 15, 13],⟨areaIndex (1,2,7),true,(148261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[389, 8, 36, 430, 389],⟨areaIndex (2,5,7),false,(145561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[390, 9, 37, 431, 12, 14],⟨areaIndex (3,4,7),false,(397279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 421, 428, 21, 457, 46, 454],⟨areaIndex (0,1,8),true,(123981/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(123981/1000000)⟩, ⟨areaIndex (3,4,7),false,(397279/1000000)⟩, ⟨areaIndex (2,5,7),false,(145561/250000)⟩,
   ⟨areaIndex (1,2,7),true,(148261/1000000)⟩, ⟨areaIndex (0,2,7),true,(146631/1000000)⟩, ⟨areaIndex (3,8,9),true,(101599/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(61669/500000)⟩, ⟨areaIndex (2,3,8),true,(47609/125000)⟩, ⟨areaIndex (0,7,8),true,(105941/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(4929/50000)⟩, ⟨areaIndex (3,7,8),true,(133377/1000000)⟩, ⟨areaIndex (3,5,7),true,(57939/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 421, 6, 429, 40, 427, 12],⟨areaIndex (3,4,8),true,(14497/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 422, 7, 430, 50, 12],⟨areaIndex (3,5,8),true,(77063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 423, 8, 431, 50, 29],⟨areaIndex (5,8,9),true,(6739/50000)⟩⟩, .regular ⟨.polynomial 17,[13, 424],⟨areaIndex (2,3,5),true,(733227/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[425, 13],⟨areaIndex (2,5,9),true,(69843/100000)⟩⟩, .regular ⟨.polynomial 37,[9, 31, 438],⟨areaIndex (0,2,3),true,(93701/250000)⟩⟩,
   .regular ⟨.polynomial 20,[456, 454, 5],⟨areaIndex (0,3,4),true,(33097/100000)⟩⟩, .regular ⟨.polynomial 21,[457, 453, 5],⟨areaIndex (0,3,5),true,(170063/500000)⟩⟩,
   .regular ⟨.polynomial 22,[454, 16, 429],⟨areaIndex (0,5,7),true,(291941/1000000)⟩⟩, .regular ⟨.polynomial 23,[455, 34, 6],⟨areaIndex (0,5,9),true,(66229/200000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 449, 443],⟨areaIndex (1,2,3),true,(334261/1000000)⟩⟩, .regular ⟨.polynomial 25,[444, 442, 23],⟨areaIndex (2,3,4),true,(348691/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(348691/1000000)⟩, ⟨areaIndex (1,2,3),true,(334261/1000000)⟩, ⟨areaIndex (0,5,9),true,(66229/200000)⟩,
   ⟨areaIndex (0,5,7),true,(291941/1000000)⟩, ⟨areaIndex (0,3,5),true,(170063/500000)⟩, ⟨areaIndex (0,3,4),true,(33097/100000)⟩,
   ⟨areaIndex (0,2,3),true,(93701/250000)⟩, ⟨areaIndex (2,5,9),true,(69843/100000)⟩, ⟨areaIndex (2,3,5),true,(733227/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(6739/50000)⟩, ⟨areaIndex (3,5,8),true,(77063/500000)⟩, ⟨areaIndex (3,4,8),true,(14497/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 27,[441, 18, 433],⟨areaIndex (2,5,7),true,(154669/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 44, 446, 405],⟨areaIndex (0,2,7),true,(146659/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 1, 31, 447, 406],⟨areaIndex (1,2,7),true,(148273/1000000)⟩⟩, .regular ⟨.polynomial 3,[448, 10, 447, 2, 407],⟨areaIndex (2,7,9),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 439, 42, 441, 17],⟨areaIndex (0,3,9),true,(341/3125)⟩⟩, .regular ⟨.polynomial 29,[13, 442, 449, 444, 31],⟨areaIndex (3,5,9),true,(115579/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[473, 14, 10, 35, 431],⟨areaIndex (0,2,5),true,(183693/1000000)⟩⟩, .regular ⟨.polynomial 31,[36, 17, 459, 448, 411],⟨areaIndex (1,5,8),true,(23799/200000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 441, 449, 31, 22],⟨areaIndex (3,5,8),true,(154133/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 467, 17, 21, 38, 471, 434],⟨areaIndex (0,2,8),true,(9663/62500)⟩⟩,
   .regular ⟨.polynomial 8,[13, 454, 466, 18, 12, 455, 440],⟨areaIndex (5,7,9),true,(2272/15625)⟩⟩, .regular ⟨.polynomial 32,[446, 4, 467, 19, 6, 10, 431],⟨areaIndex (0,3,7),true,(169/1250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(169/1250)⟩, ⟨areaIndex (5,7,9),true,(2272/15625)⟩, ⟨areaIndex (0,2,8),true,(9663/62500)⟩,
   ⟨areaIndex (3,5,8),true,(154133/1000000)⟩, ⟨areaIndex (1,5,8),true,(23799/200000)⟩, ⟨areaIndex (0,2,5),true,(183693/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(115579/1000000)⟩, ⟨areaIndex (0,3,9),true,(341/3125)⟩, ⟨areaIndex (2,7,9),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,7),true,(148273/1000000)⟩, ⟨areaIndex (0,2,7),true,(146659/1000000)⟩, ⟨areaIndex (2,5,7),true,(154669/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 33,[474, 19, 29, 5, 7, 453, 416],⟨areaIndex (0,8,9),true,(103379/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 447, 21, 462, 42, 24, 438],⟨areaIndex (2,4,8),true,(149209/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 2, 459],⟨areaIndex (0,2,3),true,(374859/1000000)⟩⟩, .regular ⟨.polynomial 10,[477, 473, 6],⟨areaIndex (0,3,5),true,(340133/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 467, 461],⟨areaIndex (1,2,3),true,(334273/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 458, 451],⟨areaIndex (2,4,5),true,(335209/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(334273/1000000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (2,3,4),false,(664791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[449, 16, 476, 18, 25, 20, 457],⟨areaIndex (3,4,7),true,(20337/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[450, 17, 477, 19, 5, 29, 15],⟨areaIndex (3,5,7),true,(231781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[451, 18, 478, 20, 484, 41, 39],⟨areaIndex (3,7,8),true,(133393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[451, 14, 481, 485, 479, 458, 12],⟨areaIndex (7,8,9),true,(98581/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(98581/1000000)⟩, ⟨areaIndex (3,7,8),true,(133393/1000000)⟩, ⟨areaIndex (3,5,7),true,(231781/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20337/125000)⟩, ⟨areaIndex (2,3,4),false,(664791/1000000)⟩, ⟨areaIndex (1,2,5),true,(334273/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(335209/1000000)⟩, ⟨areaIndex (1,2,3),true,(334273/1000000)⟩, ⟨areaIndex (0,3,5),true,(340133/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(374859/1000000)⟩, ⟨areaIndex (2,4,8),true,(149209/1000000)⟩, ⟨areaIndex (0,8,9),true,(103379/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[451, 469, 475, 21, 36, 14, 486],⟨areaIndex (0,7,8),true,(21189/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[449, 459, 17, 474, 22, 468, 24],⟨areaIndex (2,7,8),true,(123343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[430, 4, 25, 471, 11, 19],⟨areaIndex (0,2,7),true,(146683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[431, 5, 26, 472, 10, 8],⟨areaIndex (1,2,7),true,(3707/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[432, 6, 27, 473, 432],⟨areaIndex (2,5,7),false,(582219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 462, 3, 470, 37, 7],⟨areaIndex (3,5,8),true,(4817/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[1, 463, 4, 471, 37, 19],⟨areaIndex (5,8,9),true,(134789/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 464],⟨areaIndex (2,3,5),true,(733243/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[465, 8],⟨areaIndex (2,5,9),true,(698431/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 21, 478],⟨areaIndex (0,2,3),true,(374883/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[492, 9, 467],⟨areaIndex (0,5,7),true,(58389/200000)⟩⟩, .regular ⟨.polynomial 23,[493, 22, 4],⟨areaIndex (0,5,9),true,(10349/31250)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(10349/31250)⟩, ⟨areaIndex (0,5,7),true,(58389/200000)⟩, ⟨areaIndex (0,2,3),true,(374883/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(698431/1000000)⟩, ⟨areaIndex (2,3,5),true,(733243/1000000)⟩, ⟨areaIndex (5,8,9),true,(134789/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(4817/31250)⟩, ⟨areaIndex (2,5,7),false,(582219/1000000)⟩, ⟨areaIndex (1,2,7),true,(3707/25000)⟩,
   ⟨areaIndex (0,2,7),true,(146683/1000000)⟩, ⟨areaIndex (2,7,8),true,(123343/1000000)⟩, ⟨areaIndex (0,7,8),true,(21189/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 24,[8, 487, 481],⟨areaIndex (1,2,3),true,(8357/25000)⟩⟩, .regular ⟨.polynomial 25,[482, 480, 16],⟨areaIndex (2,3,4),true,(43587/125000)⟩⟩,
   .regular ⟨.polynomial 27,[479, 12, 471],⟨areaIndex (2,5,7),true,(309343/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 0, 32, 484, 443],⟨areaIndex (0,2,7),true,(146693/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 1, 21, 485, 444],⟨areaIndex (1,2,7),true,(29657/200000)⟩⟩, .regular ⟨.polynomial 29,[9, 478, 485, 480, 21],⟨areaIndex (3,5,9),true,(57793/500000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 12, 494, 483, 446],⟨areaIndex (1,5,8),true,(119007/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 476, 484, 21, 14],⟨areaIndex (3,5,8),true,(77073/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 488, 500, 12, 8, 489, 474],⟨areaIndex (5,7,9),true,(36353/250000)⟩⟩, .regular ⟨.polynomial 10,[507, 503, 1],⟨areaIndex (0,3,5),true,(170073/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 497, 491],⟨areaIndex (1,2,3),true,(66857/200000)⟩⟩, .regular ⟨.polynomial 35,[496, 4, 481],⟨areaIndex (1,4,5),true,(305007/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(305007/1000000)⟩, ⟨areaIndex (1,2,3),true,(66857/200000)⟩, ⟨areaIndex (0,3,5),true,(170073/500000)⟩,
   ⟨areaIndex (5,7,9),true,(36353/250000)⟩, ⟨areaIndex (3,5,8),true,(77073/500000)⟩, ⟨areaIndex (1,5,8),true,(119007/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(57793/500000)⟩, ⟨areaIndex (1,2,7),true,(29657/200000)⟩, ⟨areaIndex (0,2,7),true,(146693/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(309343/1000000)⟩, ⟨areaIndex (2,3,4),true,(43587/125000)⟩, ⟨areaIndex (1,2,3),true,(8357/25000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(66857/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[478, 45, 505, 9, 3, 17, 7],⟨areaIndex (3,5,7),true,(231791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[474, 484, 7, 499, 3, 12, 18],⟨areaIndex (2,3,8),true,(76183/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[475, 485, 8, 500, 10, 494, 12],⟨areaIndex (2,7,8),true,(24669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[456, 2, 13, 497, 5, 3],⟨areaIndex (1,2,7),true,(2317/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[457, 3, 14, 498, 457],⟨areaIndex (2,5,7),false,(582209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 487, 2, 495, 22, 4],⟨areaIndex (3,5,8),true,(154151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[1, 488, 3, 496, 22, 10],⟨areaIndex (5,8,9),true,(16849/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16849/125000)⟩, ⟨areaIndex (3,5,8),true,(154151/1000000)⟩, ⟨areaIndex (2,5,7),false,(582209/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2317/15625)⟩, ⟨areaIndex (2,7,8),true,(24669/200000)⟩, ⟨areaIndex (2,3,8),true,(76183/200000)⟩,
   ⟨areaIndex (3,5,7),true,(231791/1000000)⟩, ⟨areaIndex (1,2,5),true,(66857/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(170073/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(58389/200000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(66857/200000)⟩, ⟨areaIndex (1,2,7),true,(2317/15625)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(305007/1000000)⟩, ⟨areaIndex (2,3,4),true,(43587/125000)⟩,
   ⟨areaIndex (2,3,8),true,(76183/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(309343/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(698431/1000000)⟩, ⟨areaIndex (3,5,8),true,(154151/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(16849/125000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppStage0
