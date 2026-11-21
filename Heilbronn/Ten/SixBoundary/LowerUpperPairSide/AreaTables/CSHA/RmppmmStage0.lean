module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(76669298353/100000000000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(105327750317/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (76669298353/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (105327750317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 2 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 5 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 0 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,7,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,5,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 3 0 4 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 3 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 4 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 2 3 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,5,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,8,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,5,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 24, 16],⟨areaIndex (2,3,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 22, 11],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 25, 49, 39, 10],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[33, 26, 32, 28, 5],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 34, 39, 35, 9],⟨areaIndex (3,5,7),true,(74729/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 28, 45, 2, 8],⟨areaIndex (0,2,5),true,(48213/500000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 21, 29, 26, 8],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 18, 31, 2, 5],⟨areaIndex (3,5,8),true,(108297/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 18, 31, 19, 6],⟨areaIndex (5,8,9),true,(12631/125000)⟩⟩, .regular ⟨.polynomial 9,[48, 50, 40, 58, 6, 53, 13],⟨areaIndex (0,2,8),true,(101293/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 0, 33, 52, 36, 51, 11],⟨areaIndex (0,8,9),true,(11459/100000)⟩⟩, .regular ⟨.polynomial 11,[43, 45, 31, 49, 39, 46, 13],⟨areaIndex (1,4,7),true,(58233/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(58233/500000)⟩, ⟨areaIndex (0,8,9),true,(11459/100000)⟩, ⟨areaIndex (0,2,8),true,(101293/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(12631/125000)⟩, ⟨areaIndex (3,5,8),true,(108297/1000000)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48213/500000)⟩, ⟨areaIndex (3,5,7),true,(74729/500000)⟩, ⟨areaIndex (2,7,9),true,(93731/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩, ⟨areaIndex (2,3,8),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[23, 41, 21, 43, 3, 42, 11],⟨areaIndex (5,7,9),true,(105963/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 26, 44, 55, 7, 31, 20],⟨areaIndex (2,4,8),true,(22637/200000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 38, 27],⟨areaIndex (2,4,5),true,(59837/200000)⟩⟩, .regular ⟨.polynomial 15,[42, 11, 27],⟨areaIndex (2,4,9),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 12, 25],⟨areaIndex (2,8,9),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 17,[56],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[61],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[52],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,3,4),false,(140163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[28, 35, 63, 64, 72, 10, 56],⟨areaIndex (1,7,8),true,(14801/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[29, 36, 64, 65, 71, 55, 54],⟨areaIndex (2,3,8),true,(329339/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(329339/1000000)⟩, ⟨areaIndex (1,7,8),true,(14801/125000)⟩, ⟨areaIndex (2,3,4),false,(140163/200000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279731/1000000)⟩, ⟨areaIndex (2,4,9),true,(279731/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(59837/200000)⟩, ⟨areaIndex (2,4,8),true,(22637/200000)⟩, ⟨areaIndex (5,7,9),true,(105963/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[30, 37, 65, 66, 70, 51, 49],⟨areaIndex (2,7,8),true,(115561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[31, 38, 66, 67, 70, 44, 20],⟨areaIndex (3,7,8),true,(12481/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[31, 56, 61, 64, 8, 6],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 22, 52, 57, 80, 79, 78],⟨areaIndex (0,1,7),true,(1113/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[8, 23, 53, 58, 76, 9],⟨areaIndex (0,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[9, 24, 54, 59, 68, 11],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[10, 25, 55, 60, 59, 53],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 23, 55, 7, 84, 83, 82],⟨areaIndex (0,1,8),true,(991/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 43, 7, 56, 64, 52, 51],⟨areaIndex (3,4,8),true,(120609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 44, 8, 57, 64, 28],⟨areaIndex (3,5,8),true,(313/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[7, 45, 9, 58, 18, 27, 46],⟨areaIndex (4,8,9),true,(30213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 46, 10, 59, 58, 22],⟨areaIndex (5,8,9),true,(14843/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(14843/125000)⟩, ⟨areaIndex (4,8,9),true,(30213/250000)⟩, ⟨areaIndex (3,5,8),true,(313/2500)⟩,
   ⟨areaIndex (3,4,8),true,(120609/1000000)⟩, ⟨areaIndex (0,1,8),true,(991/10000)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (0,2,7),true,(114429/1000000)⟩, ⟨areaIndex (0,1,7),true,(1113/10000)⟩,
   ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (3,7,8),true,(12481/125000)⟩, ⟨areaIndex (2,7,8),true,(115561/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[36, 0, 19, 60, 16, 65],⟨areaIndex (2,3,8),false,(343263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[37, 1, 20, 61, 37],⟨areaIndex (2,8,9),false,(698571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 47, 7, 13, 70, 5, 55],⟨areaIndex (3,4,7),true,(15213/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 48, 8, 14, 70, 5, 54],⟨areaIndex (3,5,7),true,(177609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 49, 9, 15, 63, 4],⟨areaIndex (5,7,9),true,(109349/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 52],⟨areaIndex (2,3,5),true,(349849/500000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 87, 72],⟨areaIndex (0,2,3),true,(300429/1000000)⟩⟩, .regular ⟨.polynomial 23,[84, 32, 7],⟨areaIndex (0,5,9),true,(163167/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 79, 74],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩, .regular ⟨.polynomial 25,[78, 22, 56],⟨areaIndex (1,5,7),true,(38051/125000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 73, 7],⟨areaIndex (2,3,4),true,(38463/125000)⟩⟩, .regular ⟨.polynomial 27,[71, 22, 58],⟨areaIndex (2,5,7),true,(301561/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(301561/1000000)⟩, ⟨areaIndex (2,3,4),true,(38463/125000)⟩, ⟨areaIndex (1,5,7),true,(38051/125000)⟩,
   ⟨areaIndex (1,2,3),true,(300429/1000000)⟩, ⟨areaIndex (0,5,9),true,(163167/500000)⟩, ⟨areaIndex (0,2,3),true,(300429/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(349849/500000)⟩, ⟨areaIndex (5,7,9),true,(109349/1000000)⟩, ⟨areaIndex (3,5,7),true,(177609/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(15213/125000)⟩, ⟨areaIndex (2,8,9),false,(698571/1000000)⟩, ⟨areaIndex (2,3,8),false,(343263/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[5, 33, 29, 1, 28],⟨areaIndex (0,2,4),true,(24219/125000)⟩⟩, .regular ⟨.polynomial 29,[6, 1, 30, 79, 29],⟨areaIndex (0,2,7),true,(64247/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 2, 32, 80, 30],⟨areaIndex (1,2,7),true,(64247/500000)⟩⟩, .regular ⟨.polynomial 3,[81, 74, 80, 3, 31],⟨areaIndex (2,7,9),true,(319/3125)⟩⟩,
   .regular ⟨.polynomial 31,[10, 69, 81, 72, 30],⟨areaIndex (3,5,9),true,(105193/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 73, 96, 6, 32],⟨areaIndex (0,3,4),true,(144061/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 1, 77, 74, 34],⟨areaIndex (4,5,9),true,(105859/1000000)⟩⟩, .regular ⟨.polynomial 8,[79, 14, 78, 66, 28],⟨areaIndex (5,8,9),true,(119247/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 10, 76, 5, 41, 91, 36],⟨areaIndex (1,4,7),true,(36781/250000)⟩⟩, .regular ⟨.polynomial 33,[100, 86, 2, 14, 13, 10, 37],⟨areaIndex (0,4,9),true,(174381/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[69, 87, 67, 16, 2, 88, 21],⟨areaIndex (5,7,9),true,(7721/62500)⟩⟩, .regular ⟨.polynomial 34,[5, 83, 26, 40, 101, 17, 38],⟨areaIndex (0,3,8),true,(31101/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(31101/200000)⟩, ⟨areaIndex (5,7,9),true,(7721/62500)⟩, ⟨areaIndex (0,4,9),true,(174381/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(36781/250000)⟩, ⟨areaIndex (5,8,9),true,(119247/1000000)⟩, ⟨areaIndex (4,5,9),true,(105859/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(144061/1000000)⟩, ⟨areaIndex (3,5,9),true,(105193/1000000)⟩, ⟨areaIndex (2,7,9),true,(319/3125)⟩,
   ⟨areaIndex (1,2,7),true,(64247/500000)⟩, ⟨areaIndex (0,2,7),true,(64247/500000)⟩, ⟨areaIndex (0,2,4),true,(24219/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[102, 83, 25, 41, 2, 84, 39],⟨areaIndex (0,8,9),true,(6351/40000)⟩⟩, .regular ⟨.polynomial 13,[18, 74, 19, 103, 42, 28, 68],⟨areaIndex (2,4,8),true,(72073/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 107, 92],⟨areaIndex (0,2,3),true,(157247/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 98, 93],⟨areaIndex (1,2,3),true,(157247/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 88, 77],⟨areaIndex (2,4,5),true,(165073/500000)⟩⟩, .regular ⟨.polynomial 15,[92, 13, 77],⟨areaIndex (2,4,9),true,(3601/12500)⟩⟩,
   .regular ⟨.polynomial 16,[41, 14, 75],⟨areaIndex (2,8,9),true,(310641/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(157247/500000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,4,5),false,(86537/125000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(334927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[76, 83, 111, 112, 42, 13, 24],⟨areaIndex (1,7,8),true,(139069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[77, 84, 112, 113, 21, 98, 23],⟨areaIndex (2,7,8),true,(122603/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(122603/1000000)⟩, ⟨areaIndex (1,7,8),true,(139069/1000000)⟩, ⟨areaIndex (2,3,4),false,(334927/500000)⟩,
   ⟨areaIndex (2,4,5),false,(86537/125000)⟩, ⟨areaIndex (1,2,5),true,(157247/500000)⟩, ⟨areaIndex (2,8,9),true,(310641/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3601/12500)⟩, ⟨areaIndex (2,4,5),true,(165073/500000)⟩, ⟨areaIndex (1,2,3),true,(157247/500000)⟩,
   ⟨areaIndex (0,2,3),true,(157247/500000)⟩, ⟨areaIndex (2,4,8),true,(72073/500000)⟩, ⟨areaIndex (0,8,9),true,(6351/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[78, 85, 113, 114, 117, 33, 32],⟨areaIndex (3,7,8),true,(13343/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[78, 103, 108, 22, 5, 53],⟨areaIndex (2,5,7),false,(62177/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[54, 34, 26, 104, 127, 126, 125],⟨areaIndex (0,1,7),true,(112779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[55, 35, 27, 105, 12, 56],⟨areaIndex (0,2,7),true,(133171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[56, 36, 28, 106, 12, 8],⟨areaIndex (1,2,7),true,(13681/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 88, 5, 101, 30, 97, 38],⟨areaIndex (3,4,8),true,(129407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 89, 6, 102, 36, 38],⟨areaIndex (3,5,8),true,(131221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[5, 90, 7, 103, 13, 24, 91],⟨areaIndex (4,8,9),true,(62357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 91, 8, 104, 103, 21],⟨areaIndex (5,8,9),true,(122281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[81, 0, 14, 105, 81],⟨areaIndex (2,8,9),false,(347517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 91, 30, 10, 35, 4, 99],⟨areaIndex (3,4,7),true,(5083/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 92, 31, 11, 41, 4, 30],⟨areaIndex (3,5,7),true,(47141/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(47141/250000)⟩, ⟨areaIndex (3,4,7),true,(5083/40000)⟩, ⟨areaIndex (2,8,9),false,(347517/500000)⟩,
   ⟨areaIndex (5,8,9),true,(122281/1000000)⟩, ⟨areaIndex (4,8,9),true,(62357/500000)⟩, ⟨areaIndex (3,5,8),true,(131221/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(129407/1000000)⟩, ⟨areaIndex (1,2,7),true,(13681/100000)⟩, ⟨areaIndex (0,2,7),true,(133171/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(112779/1000000)⟩, ⟨areaIndex (2,5,7),false,(62177/100000)⟩, ⟨areaIndex (3,7,8),true,(13343/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[11, 95],⟨areaIndex (2,3,5),true,(353297/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 130, 115],⟨areaIndex (0,2,3),true,(319171/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 127, 7],⟨areaIndex (0,3,5),true,(189863/500000)⟩⟩, .regular ⟨.polynomial 23,[128, 26, 6],⟨areaIndex (0,5,9),true,(46757/125000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 123, 118],⟨areaIndex (1,2,3),true,(32281/100000)⟩⟩, .regular ⟨.polynomial 25,[122, 18, 100],⟨areaIndex (1,5,7),true,(325069/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[120, 117, 7],⟨areaIndex (2,3,4),true,(12523/40000)⟩⟩, .regular ⟨.polynomial 0,[71, 115, 12],⟨areaIndex (2,3,8),false,(682779/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 20, 103],⟨areaIndex (2,5,7),true,(308603/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 0, 74, 123, 73],⟨areaIndex (0,2,7),true,(34301/250000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 1, 26, 124, 74],⟨areaIndex (1,2,7),true,(142081/1000000)⟩⟩, .regular ⟨.polynomial 3,[125, 118, 124, 2, 75],⟨areaIndex (2,7,9),true,(51401/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(51401/500000)⟩, ⟨areaIndex (1,2,7),true,(142081/1000000)⟩, ⟨areaIndex (0,2,7),true,(34301/250000)⟩,
   ⟨areaIndex (2,5,7),true,(308603/1000000)⟩, ⟨areaIndex (2,3,8),false,(682779/1000000)⟩, ⟨areaIndex (2,3,4),true,(12523/40000)⟩,
   ⟨areaIndex (1,5,7),true,(325069/1000000)⟩, ⟨areaIndex (1,2,3),true,(32281/100000)⟩, ⟨areaIndex (0,5,9),true,(46757/125000)⟩,
   ⟨areaIndex (0,3,5),true,(189863/500000)⟩, ⟨areaIndex (0,2,3),true,(319171/1000000)⟩, ⟨areaIndex (2,3,5),true,(353297/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[10, 116, 9, 5, 76],⟨areaIndex (0,3,4),true,(81899/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 114, 126, 117, 27],⟨areaIndex (3,5,9),true,(27753/250000)⟩⟩,
   .regular ⟨.polynomial 40,[30, 109, 8, 122, 24],⟨areaIndex (1,5,8),true,(95661/1000000)⟩⟩, .regular ⟨.polynomial 6,[34, 1, 122, 119, 79],⟨areaIndex (4,5,9),true,(111567/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 10, 120, 5, 35, 135, 80],⟨areaIndex (1,4,7),true,(80313/500000)⟩⟩, .regular ⟨.polynomial 33,[144, 130, 1, 15, 13, 10, 81],⟨areaIndex (0,4,9),true,(98491/500000)⟩⟩,
   .regular ⟨.polynomial 12,[113, 131, 111, 17, 21, 132, 10],⟨areaIndex (5,7,9),true,(62783/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 127, 25, 84, 145, 18, 34],⟨areaIndex (0,3,8),true,(42269/250000)⟩⟩,
   .regular ⟨.polynomial 35,[146, 127, 24, 85, 2, 128, 35],⟨areaIndex (0,8,9),true,(169951/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 118, 20, 147, 86, 27, 112],⟨areaIndex (2,4,8),true,(149653/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 0, 129, 28, 135, 119, 86],⟨areaIndex (4,8,9),true,(126869/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 152, 137],⟨areaIndex (0,2,3),true,(80801/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(80801/250000)⟩, ⟨areaIndex (4,8,9),true,(126869/1000000)⟩, ⟨areaIndex (2,4,8),true,(149653/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(169951/1000000)⟩, ⟨areaIndex (0,3,8),true,(42269/250000)⟩, ⟨areaIndex (5,7,9),true,(62783/500000)⟩,
   ⟨areaIndex (0,4,9),true,(98491/500000)⟩, ⟨areaIndex (1,4,7),true,(80313/500000)⟩, ⟨areaIndex (4,5,9),true,(111567/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(95661/1000000)⟩, ⟨areaIndex (3,5,9),true,(27753/250000)⟩, ⟨areaIndex (0,3,4),true,(81899/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[13, 143, 138],⟨areaIndex (1,2,3),true,(328081/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 38, 120],⟨areaIndex (1,5,7),true,(32773/100000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 134, 123],⟨areaIndex (2,4,5),true,(335653/1000000)⟩⟩, .regular ⟨.polynomial 16,[39, 15, 120],⟨areaIndex (2,8,9),true,(63681/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(328081/1000000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (2,4,5),false,(27477/40000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(664347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[121, 128, 156, 157, 40, 14, 5],⟨areaIndex (1,7,8),true,(9041/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[122, 129, 157, 158, 22, 143, 23],⟨areaIndex (2,7,8),true,(62257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[123, 130, 158, 159, 162, 34, 33],⟨areaIndex (3,7,8),true,(4349/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[123, 148, 153, 23, 5, 98],⟨areaIndex (2,5,7),false,(619949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[99, 35, 26, 149, 172, 171, 170],⟨areaIndex (0,1,7),true,(113241/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(113241/1000000)⟩, ⟨areaIndex (2,5,7),false,(619949/1000000)⟩, ⟨areaIndex (3,7,8),true,(4349/40000)⟩,
   ⟨areaIndex (2,7,8),true,(62257/500000)⟩, ⟨areaIndex (1,7,8),true,(9041/62500)⟩, ⟨areaIndex (2,3,4),false,(664347/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(27477/40000)⟩, ⟨areaIndex (1,2,5),true,(328081/1000000)⟩, ⟨areaIndex (2,8,9),true,(63681/200000)⟩,
   ⟨areaIndex (2,4,5),true,(335653/1000000)⟩, ⟨areaIndex (1,5,7),true,(32773/100000)⟩, ⟨areaIndex (1,2,3),true,(328081/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[100, 36, 27, 150, 12, 101],⟨areaIndex (0,2,7),true,(8661/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[101, 37, 28, 151, 12, 8],⟨areaIndex (1,2,7),true,(36317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 133, 5, 146, 9, 12],⟨areaIndex (1,5,8),true,(98379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 134, 6, 147, 32, 143, 40],⟨areaIndex (3,4,8),true,(1049/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 135, 7, 148, 39, 40],⟨areaIndex (3,5,8),true,(33571/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 136, 8, 149, 148, 22],⟨areaIndex (5,8,9),true,(24589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[126, 0, 14, 150, 126],⟨areaIndex (2,8,9),false,(69437/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 136, 31, 10, 36, 3, 144],⟨areaIndex (3,4,7),true,(3203/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 137, 32, 11, 43, 3, 30],⟨areaIndex (3,5,7),true,(97113/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 140],⟨areaIndex (2,3,5),true,(28343/40000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 175, 160],⟨areaIndex (0,2,3),true,(10143/31250)⟩⟩, .regular ⟨.polynomial 38,[27, 172, 6],⟨areaIndex (0,3,5),true,(9909/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(9909/25000)⟩, ⟨areaIndex (0,2,3),true,(10143/31250)⟩, ⟨areaIndex (2,3,5),true,(28343/40000)⟩,
   ⟨areaIndex (3,5,7),true,(97113/500000)⟩, ⟨areaIndex (3,4,7),true,(3203/25000)⟩, ⟨areaIndex (2,8,9),false,(69437/100000)⟩,
   ⟨areaIndex (5,8,9),true,(24589/200000)⟩, ⟨areaIndex (3,5,8),true,(33571/250000)⟩, ⟨areaIndex (3,4,8),true,(1049/8000)⟩,
   ⟨areaIndex (1,5,8),true,(98379/1000000)⟩, ⟨areaIndex (1,2,7),true,(36317/250000)⟩, ⟨areaIndex (0,2,7),true,(8661/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[173, 27, 6],⟨areaIndex (0,5,9),true,(48237/125000)⟩⟩, .regular ⟨.polynomial 24,[11, 168, 163],⟨areaIndex (1,2,3),true,(82817/250000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 18, 145],⟨areaIndex (1,5,7),true,(67207/200000)⟩⟩, .regular ⟨.polynomial 26,[165, 162, 7],⟨areaIndex (2,3,4),true,(7853/25000)⟩⟩,
   .regular ⟨.polynomial 43,[116, 166, 7],⟨areaIndex (2,5,7),false,(309887/500000)⟩⟩, .regular ⟨.polynomial 0,[117, 161, 12],⟨areaIndex (2,3,8),false,(169929/250000)⟩⟩,
   .regular ⟨.polynomial 27,[162, 21, 149],⟨areaIndex (2,5,7),true,(155257/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 0, 120, 169, 119],⟨areaIndex (0,2,7),true,(139727/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 1, 27, 170, 120],⟨areaIndex (1,2,7),true,(2941/20000)⟩⟩, .regular ⟨.polynomial 3,[171, 164, 170, 2, 121],⟨areaIndex (2,7,9),true,(51499/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 162, 10, 6, 122],⟨areaIndex (0,3,4),true,(170551/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 160, 172, 163, 28],⟨areaIndex (3,5,9),true,(11221/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(11221/100000)⟩, ⟨areaIndex (0,3,4),true,(170551/1000000)⟩, ⟨areaIndex (2,7,9),true,(51499/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2941/20000)⟩, ⟨areaIndex (0,2,7),true,(139727/1000000)⟩, ⟨areaIndex (2,5,7),true,(155257/500000)⟩,
   ⟨areaIndex (2,3,8),false,(169929/250000)⟩, ⟨areaIndex (2,5,7),false,(309887/500000)⟩, ⟨areaIndex (2,3,4),true,(7853/25000)⟩,
   ⟨areaIndex (1,5,7),true,(67207/200000)⟩, ⟨areaIndex (1,2,3),true,(82817/250000)⟩, ⟨areaIndex (0,5,9),true,(48237/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[31, 155, 9, 168, 7],⟨areaIndex (1,5,8),true,(99653/1000000)⟩⟩, .regular ⟨.polynomial 6,[34, 1, 168, 165, 125],⟨areaIndex (4,5,9),true,(22537/200000)⟩⟩,
   .regular ⟨.polynomial 8,[170, 43, 169, 157, 9],⟨areaIndex (5,8,9),true,(122979/1000000)⟩⟩, .regular ⟨.polynomial 11,[11, 12, 167, 6, 36, 182, 127],⟨areaIndex (1,4,7),true,(10367/62500)⟩⟩,
   .regular ⟨.polynomial 33,[191, 177, 2, 17, 15, 12, 128],⟨areaIndex (0,4,9),true,(202579/1000000)⟩⟩, .regular ⟨.polynomial 12,[160, 178, 158, 19, 2, 179, 11],⟨areaIndex (5,7,9),true,(126499/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 174, 26, 131, 192, 20, 36],⟨areaIndex (0,3,8),true,(86139/500000)⟩⟩, .regular ⟨.polynomial 35,[193, 174, 44, 132, 2, 175, 37],⟨areaIndex (0,8,9),true,(172913/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 165, 22, 194, 133, 28, 159],⟨areaIndex (2,4,8),true,(7549/50000)⟩⟩, .regular ⟨.polynomial 41,[9, 0, 176, 29, 182, 166, 133],⟨areaIndex (4,8,9),true,(25709/200000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 199, 184],⟨areaIndex (0,2,3),true,(325727/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 190, 185],⟨areaIndex (1,2,3),true,(6661/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6661/20000)⟩, ⟨areaIndex (0,2,3),true,(325727/1000000)⟩, ⟨areaIndex (4,8,9),true,(25709/200000)⟩,
   ⟨areaIndex (2,4,8),true,(7549/50000)⟩, ⟨areaIndex (0,8,9),true,(172913/1000000)⟩, ⟨areaIndex (0,3,8),true,(86139/500000)⟩,
   ⟨areaIndex (5,7,9),true,(126499/1000000)⟩, ⟨areaIndex (0,4,9),true,(202579/1000000)⟩, ⟨areaIndex (1,4,7),true,(10367/62500)⟩,
   ⟨areaIndex (5,8,9),true,(122979/1000000)⟩, ⟨areaIndex (4,5,9),true,(22537/200000)⟩, ⟨areaIndex (1,5,8),true,(99653/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[11, 40, 167],⟨areaIndex (1,5,7),true,(337309/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 181, 170],⟨areaIndex (2,4,5),true,(16849/50000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 16, 167],⟨areaIndex (2,8,9),true,(5008/15625)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(6661/20000)⟩⟩,
   .regular ⟨.polynomial 20,[24],⟨areaIndex (2,4,5),false,(17147/25000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(33151/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[168, 175, 203, 204, 42, 14, 5],⟨areaIndex (1,7,8),true,(36701/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[169, 176, 204, 205, 23, 190, 24],⟨areaIndex (2,7,8),true,(31263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[170, 177, 205, 206, 209, 36, 35],⟨areaIndex (3,7,8),true,(54769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[170, 195, 200, 24, 5, 145],⟨areaIndex (2,5,7),false,(619283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[146, 37, 27, 196, 219, 218, 217],⟨areaIndex (0,1,7),true,(113367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[147, 38, 28, 197, 12, 148],⟨areaIndex (0,2,7),true,(140121/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(140121/1000000)⟩, ⟨areaIndex (0,1,7),true,(113367/1000000)⟩, ⟨areaIndex (2,5,7),false,(619283/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(54769/500000)⟩, ⟨areaIndex (2,7,8),true,(31263/250000)⟩, ⟨areaIndex (1,7,8),true,(36701/250000)⟩,
   ⟨areaIndex (2,3,4),false,(33151/50000)⟩, ⟨areaIndex (2,4,5),false,(17147/25000)⟩, ⟨areaIndex (1,2,5),true,(6661/20000)⟩,
   ⟨areaIndex (2,8,9),true,(5008/15625)⟩, ⟨areaIndex (2,4,5),true,(16849/50000)⟩, ⟨areaIndex (1,5,7),true,(337309/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[148, 39, 29, 198, 12, 8],⟨areaIndex (1,2,7),true,(14817/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 180, 5, 193, 9, 12],⟨areaIndex (1,5,8),true,(10067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 181, 6, 194, 34, 190, 42],⟨areaIndex (3,4,8),true,(3287/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 182, 7, 195, 41, 42],⟨areaIndex (3,5,8),true,(16947/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 183, 8, 196, 195, 22],⟨areaIndex (5,8,9),true,(123217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[173, 0, 14, 197, 173],⟨areaIndex (2,8,9),false,(347049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 183, 32, 10, 38, 3, 191],⟨areaIndex (3,4,7),true,(128337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 184, 33, 11, 45, 3, 31],⟨areaIndex (3,5,7),true,(97791/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 187],⟨areaIndex (2,3,5),true,(177347/250000)⟩⟩, .regular ⟨.polynomial 22,[9, 222, 207],⟨areaIndex (0,2,3),true,(326121/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 219, 6],⟨areaIndex (0,3,5),true,(200427/500000)⟩⟩, .regular ⟨.polynomial 23,[220, 27, 6],⟨areaIndex (0,5,9),true,(38913/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(38913/100000)⟩, ⟨areaIndex (0,3,5),true,(200427/500000)⟩, ⟨areaIndex (0,2,3),true,(326121/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(177347/250000)⟩, ⟨areaIndex (3,5,7),true,(97791/500000)⟩, ⟨areaIndex (3,4,7),true,(128337/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(347049/500000)⟩, ⟨areaIndex (5,8,9),true,(123217/1000000)⟩, ⟨areaIndex (3,5,8),true,(16947/125000)⟩,
   ⟨areaIndex (3,4,8),true,(3287/25000)⟩, ⟨areaIndex (1,5,8),true,(10067/100000)⟩, ⟨areaIndex (1,2,7),true,(14817/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[11, 215, 210],⟨areaIndex (1,2,3),true,(33417/100000)⟩⟩, .regular ⟨.polynomial 25,[11, 18, 192],⟨areaIndex (1,5,7),true,(170237/500000)⟩⟩,
   .regular ⟨.polynomial 26,[212, 209, 7],⟨areaIndex (2,3,4),true,(314337/1000000)⟩⟩, .regular ⟨.polynomial 43,[163, 213, 7],⟨areaIndex (2,5,7),false,(309209/500000)⟩⟩,
   .regular ⟨.polynomial 0,[164, 208, 12],⟨areaIndex (2,3,8),false,(84803/125000)⟩⟩, .regular ⟨.polynomial 27,[209, 21, 196],⟨areaIndex (2,5,7),true,(77763/250000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 0, 167, 216, 166],⟨areaIndex (0,2,7),true,(140449/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 1, 27, 217, 167],⟨areaIndex (1,2,7),true,(148751/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[218, 211, 217, 2, 168],⟨areaIndex (2,7,9),true,(103053/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 209, 10, 6, 169],⟨areaIndex (0,3,4),true,(86181/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 207, 219, 210, 28],⟨areaIndex (3,5,9),true,(28137/250000)⟩⟩, .regular ⟨.polynomial 40,[31, 202, 9, 215, 7],⟨areaIndex (1,5,8),true,(101287/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(101287/1000000)⟩, ⟨areaIndex (3,5,9),true,(28137/250000)⟩, ⟨areaIndex (0,3,4),true,(86181/500000)⟩,
   ⟨areaIndex (2,7,9),true,(103053/1000000)⟩, ⟨areaIndex (1,2,7),true,(148751/1000000)⟩, ⟨areaIndex (0,2,7),true,(140449/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(77763/250000)⟩, ⟨areaIndex (2,3,8),false,(84803/125000)⟩, ⟨areaIndex (2,5,7),false,(309209/500000)⟩,
   ⟨areaIndex (2,3,4),true,(314337/1000000)⟩, ⟨areaIndex (1,5,7),true,(170237/500000)⟩, ⟨areaIndex (1,2,3),true,(33417/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[34, 1, 215, 212, 172],⟨areaIndex (4,5,9),true,(4519/40000)⟩⟩, .regular ⟨.polynomial 7,[16, 204, 217, 17, 9],⟨areaIndex (3,5,8),true,(34023/250000)⟩⟩,
   .regular ⟨.polynomial 8,[218, 44, 217, 205, 10],⟨areaIndex (5,8,9),true,(123389/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 13, 215, 7, 37, 230, 175],⟨areaIndex (1,4,7),true,(83901/500000)⟩⟩,
   .regular ⟨.polynomial 33,[239, 225, 3, 18, 16, 13, 176],⟨areaIndex (0,4,9),true,(25511/125000)⟩⟩, .regular ⟨.polynomial 12,[208, 226, 206, 20, 2, 227, 12],⟨areaIndex (5,7,9),true,(126907/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 222, 27, 179, 240, 21, 37],⟨areaIndex (0,3,8),true,(173041/1000000)⟩⟩, .regular ⟨.polynomial 35,[241, 222, 45, 180, 2, 223, 38],⟨areaIndex (0,8,9),true,(87031/500000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 213, 23, 242, 181, 29, 207],⟨areaIndex (2,4,8),true,(151343/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 0, 224, 30, 230, 214, 181],⟨areaIndex (4,8,9),true,(64459/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 247, 232],⟨areaIndex (0,2,3),true,(326449/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 244, 9],⟨areaIndex (0,3,5),true,(402133/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(402133/1000000)⟩, ⟨areaIndex (0,2,3),true,(326449/1000000)⟩, ⟨areaIndex (4,8,9),true,(64459/500000)⟩,
   ⟨areaIndex (2,4,8),true,(151343/1000000)⟩, ⟨areaIndex (0,8,9),true,(87031/500000)⟩, ⟨areaIndex (0,3,8),true,(173041/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(126907/1000000)⟩, ⟨areaIndex (0,4,9),true,(25511/125000)⟩, ⟨areaIndex (1,4,7),true,(83901/500000)⟩,
   ⟨areaIndex (5,8,9),true,(123389/1000000)⟩, ⟨areaIndex (3,5,8),true,(34023/250000)⟩, ⟨areaIndex (4,5,9),true,(4519/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[16, 239, 234],⟨areaIndex (1,2,3),true,(334751/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 42, 216],⟨areaIndex (1,5,7),true,(341091/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[186, 230, 12],⟨areaIndex (2,3,8),false,(169477/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 231, 220],⟨areaIndex (2,4,5),true,(337343/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 19, 217],⟨areaIndex (2,8,9),true,(64221/200000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(334751/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (2,4,5),false,(685663/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(662657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[218, 225, 253, 254, 45, 16, 6],⟨areaIndex (1,7,8),true,(18449/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[219, 226, 254, 255, 26, 240, 27],⟨areaIndex (2,7,8),true,(25041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[220, 227, 255, 256, 259, 39, 38],⟨areaIndex (3,7,8),true,(109729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[195, 39, 29, 245, 268, 267, 266],⟨areaIndex (0,1,7),true,(56701/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(56701/500000)⟩, ⟨areaIndex (3,7,8),true,(109729/1000000)⟩, ⟨areaIndex (2,7,8),true,(25041/200000)⟩,
   ⟨areaIndex (1,7,8),true,(18449/125000)⟩, ⟨areaIndex (2,3,4),false,(662657/1000000)⟩, ⟨areaIndex (2,4,5),false,(685663/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(334751/1000000)⟩, ⟨areaIndex (2,8,9),true,(64221/200000)⟩, ⟨areaIndex (2,4,5),true,(337343/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(169477/250000)⟩, ⟨areaIndex (1,5,7),true,(341091/1000000)⟩, ⟨areaIndex (1,2,3),true,(334751/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[196, 40, 30, 246, 13, 197],⟨areaIndex (0,2,7),true,(140561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[197, 41, 31, 247, 12, 7],⟨areaIndex (1,2,7),true,(1193/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[34, 229, 4, 242, 8, 12],⟨areaIndex (1,5,8),true,(20327/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[35, 230, 5, 243, 36, 239, 44],⟨areaIndex (3,4,8),true,(131599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[36, 231, 6, 244, 243, 22],⟨areaIndex (5,8,9),true,(123451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[221, 0, 12, 245, 221],⟨areaIndex (2,8,9),false,(86733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 231, 33, 8, 39, 2, 239],⟨areaIndex (3,4,7),true,(64199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 232, 34, 9, 46, 29, 32],⟨areaIndex (3,5,7),true,(4901/25000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 235],⟨areaIndex (2,3,5),true,(709579/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 270, 255],⟨areaIndex (0,2,3),true,(326561/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[267, 26, 5],⟨areaIndex (0,5,9),true,(390513/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 262, 257],⟨areaIndex (1,2,3),true,(2681/8000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(2681/8000)⟩, ⟨areaIndex (0,5,9),true,(390513/1000000)⟩, ⟨areaIndex (0,2,3),true,(326561/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(709579/1000000)⟩, ⟨areaIndex (3,5,7),true,(4901/25000)⟩, ⟨areaIndex (3,4,7),true,(64199/500000)⟩,
   ⟨areaIndex (2,8,9),false,(86733/125000)⟩, ⟨areaIndex (5,8,9),true,(123451/1000000)⟩, ⟨areaIndex (3,4,8),true,(131599/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(20327/200000)⟩, ⟨areaIndex (1,2,7),true,(1193/8000)⟩, ⟨areaIndex (0,2,7),true,(140561/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[9, 15, 239],⟨areaIndex (1,5,7),true,(342227/1000000)⟩⟩, .regular ⟨.polynomial 26,[259, 256, 6],⟨areaIndex (2,3,4),true,(157199/500000)⟩⟩,
   .regular ⟨.polynomial 43,[210, 260, 6],⟨areaIndex (2,5,7),false,(15449/25000)⟩⟩, .regular ⟨.polynomial 27,[255, 17, 242],⟨areaIndex (2,5,7),true,(62241/200000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 0, 213, 262, 212],⟨areaIndex (0,2,7),true,(28131/200000)⟩⟩, .regular ⟨.polynomial 30,[5, 1, 23, 263, 213],⟨areaIndex (1,2,7),true,(14931/100000)⟩⟩,
   .regular ⟨.polynomial 3,[264, 257, 263, 2, 214],⟨areaIndex (2,7,9),true,(103069/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 255, 31, 5, 215],⟨areaIndex (0,3,4),true,(172877/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 253, 265, 256, 24],⟨areaIndex (3,5,9),true,(112637/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 248, 8, 261, 6],⟨areaIndex (1,5,8),true,(101881/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 1, 261, 258, 218],⟨areaIndex (4,5,9),true,(113053/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 250, 263, 15, 8],⟨areaIndex (3,5,8),true,(136291/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(136291/1000000)⟩, ⟨areaIndex (4,5,9),true,(113053/1000000)⟩, ⟨areaIndex (1,5,8),true,(101881/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(112637/1000000)⟩, ⟨areaIndex (0,3,4),true,(172877/1000000)⟩, ⟨areaIndex (2,7,9),true,(103069/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(14931/100000)⟩, ⟨areaIndex (0,2,7),true,(28131/200000)⟩, ⟨areaIndex (2,5,7),true,(62241/200000)⟩,
   ⟨areaIndex (2,5,7),false,(15449/25000)⟩, ⟨areaIndex (2,3,4),true,(157199/500000)⟩, ⟨areaIndex (1,5,7),true,(342227/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 8,[264, 42, 263, 251, 9],⟨areaIndex (5,8,9),true,(61771/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 12, 261, 7, 33, 276, 221],⟨areaIndex (1,4,7),true,(168527/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[285, 271, 3, 16, 15, 12, 222],⟨areaIndex (0,4,9),true,(204677/1000000)⟩⟩, .regular ⟨.polynomial 12,[254, 272, 252, 18, 2, 273, 36],⟨areaIndex (5,7,9),true,(127051/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 268, 24, 225, 286, 19, 33],⟨areaIndex (0,3,8),true,(4331/25000)⟩⟩, .regular ⟨.polynomial 35,[287, 268, 43, 226, 2, 269, 34],⟨areaIndex (0,8,9),true,(174349/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 259, 21, 288, 227, 26, 253],⟨areaIndex (2,4,8),true,(151447/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 0, 270, 27, 276, 260, 227],⟨areaIndex (4,8,9),true,(129037/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 293, 278],⟨areaIndex (0,2,3),true,(65331/200000)⟩⟩, .regular ⟨.polynomial 44,[4, 290, 9],⟨areaIndex (0,3,5),true,(402531/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 285, 280],⟨areaIndex (1,2,3),true,(33531/100000)⟩⟩, .regular ⟨.polynomial 42,[13, 38, 262],⟨areaIndex (1,5,7),true,(342473/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(342473/1000000)⟩, ⟨areaIndex (1,2,3),true,(33531/100000)⟩, ⟨areaIndex (0,3,5),true,(402531/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(65331/200000)⟩, ⟨areaIndex (4,8,9),true,(129037/1000000)⟩, ⟨areaIndex (2,4,8),true,(151447/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(174349/1000000)⟩, ⟨areaIndex (0,3,8),true,(4331/25000)⟩, ⟨areaIndex (5,7,9),true,(127051/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(204677/1000000)⟩, ⟨areaIndex (1,4,7),true,(168527/1000000)⟩, ⟨areaIndex (5,8,9),true,(61771/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[232, 276, 12],⟨areaIndex (2,3,8),false,(677709/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 277, 266],⟨areaIndex (2,4,5),true,(337447/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 19, 263],⟨areaIndex (2,8,9),true,(160637/500000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(33531/100000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,4,5),false,(342801/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(662553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[264, 271, 299, 300, 42, 16, 6],⟨areaIndex (1,7,8),true,(1183/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[265, 272, 300, 301, 26, 286, 27],⟨areaIndex (2,7,8),true,(1957/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[266, 273, 301, 302, 305, 37, 36],⟨areaIndex (3,7,8),true,(3431/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[241, 37, 29, 291, 314, 313, 312],⟨areaIndex (0,1,7),true,(28353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[242, 38, 30, 292, 13, 243],⟨areaIndex (0,2,7),true,(140687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[243, 39, 31, 293, 12, 7],⟨areaIndex (1,2,7),true,(149431/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(149431/1000000)⟩, ⟨areaIndex (0,2,7),true,(140687/1000000)⟩, ⟨areaIndex (0,1,7),true,(28353/250000)⟩,
   ⟨areaIndex (3,7,8),true,(3431/31250)⟩, ⟨areaIndex (2,7,8),true,(1957/15625)⟩, ⟨areaIndex (1,7,8),true,(1183/8000)⟩,
   ⟨areaIndex (2,3,4),false,(662553/1000000)⟩, ⟨areaIndex (2,4,5),false,(342801/500000)⟩, ⟨areaIndex (1,2,5),true,(33531/100000)⟩,
   ⟨areaIndex (2,8,9),true,(160637/500000)⟩, ⟨areaIndex (2,4,5),true,(337447/1000000)⟩, ⟨areaIndex (2,3,8),false,(677709/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[33, 275, 4, 288, 8, 12],⟨areaIndex (1,5,8),true,(102003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[34, 276, 5, 289, 35, 285, 42],⟨areaIndex (3,4,8),true,(65823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[35, 277, 6, 290, 289, 22],⟨areaIndex (5,8,9),true,(30891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[267, 0, 12, 291, 267],⟨areaIndex (2,8,9),false,(693751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 277, 33, 8, 38, 2, 285],⟨areaIndex (3,4,7),true,(6421/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 278, 34, 9, 44, 29, 32],⟨areaIndex (3,5,7),true,(196173/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 281],⟨areaIndex (2,3,5),true,(354821/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 316, 301],⟨areaIndex (0,2,3),true,(326687/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[313, 26, 5],⟨areaIndex (0,5,9),true,(390913/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 308, 303],⟨areaIndex (1,2,3),true,(335431/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 15, 285],⟨areaIndex (1,5,7),true,(171439/500000)⟩⟩, .regular ⟨.polynomial 26,[305, 302, 6],⟨areaIndex (2,3,4),true,(15721/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15721/50000)⟩, ⟨areaIndex (1,5,7),true,(171439/500000)⟩, ⟨areaIndex (1,2,3),true,(335431/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(390913/1000000)⟩, ⟨areaIndex (0,2,3),true,(326687/1000000)⟩, ⟨areaIndex (2,3,5),true,(354821/500000)⟩,
   ⟨areaIndex (3,5,7),true,(196173/1000000)⟩, ⟨areaIndex (3,4,7),true,(6421/50000)⟩, ⟨areaIndex (2,8,9),false,(693751/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(30891/250000)⟩, ⟨areaIndex (3,4,8),true,(65823/500000)⟩, ⟨areaIndex (1,5,8),true,(102003/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[256, 306, 6],⟨areaIndex (2,5,7),false,(617827/1000000)⟩⟩, .regular ⟨.polynomial 27,[301, 17, 288],⟨areaIndex (2,5,7),true,(19453/62500)⟩⟩,
   .regular ⟨.polynomial 29,[6, 0, 259, 308, 258],⟨areaIndex (0,2,7),true,(70357/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 1, 23, 309, 259],⟨areaIndex (1,2,7),true,(9343/62500)⟩⟩,
   .regular ⟨.polynomial 3,[310, 303, 309, 2, 260],⟨areaIndex (2,7,9),true,(103073/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 301, 31, 5, 261],⟨areaIndex (0,3,4),true,(86519/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 299, 311, 302, 24],⟨areaIndex (3,5,9),true,(112663/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 294, 8, 307, 6],⟨areaIndex (1,5,8),true,(20417/200000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 1, 307, 304, 264],⟨areaIndex (4,5,9),true,(4523/40000)⟩⟩, .regular ⟨.polynomial 7,[14, 296, 309, 15, 8],⟨areaIndex (3,5,8),true,(2727/20000)⟩⟩,
   .regular ⟨.polynomial 8,[310, 42, 309, 297, 9],⟨areaIndex (5,8,9),true,(12359/100000)⟩⟩, .regular ⟨.polynomial 11,[11, 12, 307, 7, 33, 322, 267],⟨areaIndex (1,4,7),true,(16879/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(16879/100000)⟩, ⟨areaIndex (5,8,9),true,(12359/100000)⟩, ⟨areaIndex (3,5,8),true,(2727/20000)⟩,
   ⟨areaIndex (4,5,9),true,(4523/40000)⟩, ⟨areaIndex (1,5,8),true,(20417/200000)⟩, ⟨areaIndex (3,5,9),true,(112663/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(86519/500000)⟩, ⟨areaIndex (2,7,9),true,(103073/1000000)⟩, ⟨areaIndex (1,2,7),true,(9343/62500)⟩,
   ⟨areaIndex (0,2,7),true,(70357/500000)⟩, ⟨areaIndex (2,5,7),true,(19453/62500)⟩, ⟨areaIndex (2,5,7),false,(617827/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[331, 317, 3, 16, 15, 12, 268],⟨areaIndex (0,4,9),true,(12803/62500)⟩⟩, .regular ⟨.polynomial 12,[300, 318, 298, 18, 2, 319, 36],⟨areaIndex (5,7,9),true,(1986/15625)⟩⟩,
   .regular ⟨.polynomial 34,[8, 314, 24, 271, 332, 19, 33],⟨areaIndex (0,3,8),true,(34661/200000)⟩⟩, .regular ⟨.polynomial 35,[333, 314, 43, 272, 2, 315, 34],⟨areaIndex (0,8,9),true,(43609/250000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 305, 21, 334, 273, 26, 299],⟨areaIndex (2,4,8),true,(75741/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 0, 316, 27, 322, 306, 273],⟨areaIndex (4,8,9),true,(64541/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 339, 324],⟨areaIndex (0,2,3),true,(163357/500000)⟩⟩, .regular ⟨.polynomial 44,[4, 336, 9],⟨areaIndex (0,3,5),true,(80531/200000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 331, 326],⟨areaIndex (1,2,3),true,(5242/15625)⟩⟩, .regular ⟨.polynomial 42,[13, 38, 308],⟨areaIndex (1,5,7),true,(4287/12500)⟩⟩,
   .regular ⟨.polynomial 45,[278, 322, 12],⟨areaIndex (2,3,8),false,(13553/20000)⟩⟩, .regular ⟨.polynomial 14,[6, 323, 312],⟨areaIndex (2,4,5),true,(168741/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(168741/500000)⟩, ⟨areaIndex (2,3,8),false,(13553/20000)⟩, ⟨areaIndex (1,5,7),true,(4287/12500)⟩,
   ⟨areaIndex (1,2,3),true,(5242/15625)⟩, ⟨areaIndex (0,3,5),true,(80531/200000)⟩, ⟨areaIndex (0,2,3),true,(163357/500000)⟩,
   ⟨areaIndex (4,8,9),true,(64541/500000)⟩, ⟨areaIndex (2,4,8),true,(75741/500000)⟩, ⟨areaIndex (0,8,9),true,(43609/250000)⟩,
   ⟨areaIndex (0,3,8),true,(34661/200000)⟩, ⟨areaIndex (5,7,9),true,(1986/15625)⟩, ⟨areaIndex (0,4,9),true,(12803/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[40, 19, 309],⟨areaIndex (2,8,9),true,(321321/1000000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(5242/15625)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,4,5),false,(34279/50000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(331259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[310, 317, 345, 346, 42, 16, 6],⟨areaIndex (1,7,8),true,(147973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[311, 318, 346, 347, 26, 332, 27],⟨areaIndex (2,7,8),true,(125261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[312, 319, 347, 348, 351, 37, 36],⟨areaIndex (3,7,8),true,(109811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[287, 37, 29, 337, 360, 359, 358],⟨areaIndex (0,1,7),true,(22683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[288, 38, 30, 338, 13, 289],⟨areaIndex (0,2,7),true,(140723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[289, 39, 31, 339, 12, 7],⟨areaIndex (1,2,7),true,(74763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[33, 321, 4, 334, 8, 12],⟨areaIndex (1,5,8),true,(817/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[34, 322, 5, 335, 35, 331, 42],⟨areaIndex (3,4,8),true,(131661/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(131661/1000000)⟩, ⟨areaIndex (1,5,8),true,(817/8000)⟩, ⟨areaIndex (1,2,7),true,(74763/500000)⟩,
   ⟨areaIndex (0,2,7),true,(140723/1000000)⟩, ⟨areaIndex (0,1,7),true,(22683/200000)⟩, ⟨areaIndex (3,7,8),true,(109811/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(125261/1000000)⟩, ⟨areaIndex (1,7,8),true,(147973/1000000)⟩, ⟨areaIndex (2,3,4),false,(331259/500000)⟩,
   ⟨areaIndex (2,4,5),false,(34279/50000)⟩, ⟨areaIndex (1,2,5),true,(5242/15625)⟩, ⟨areaIndex (2,8,9),true,(321321/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[35, 323, 6, 336, 335, 22],⟨areaIndex (5,8,9),true,(61799/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[313, 0, 12, 337, 313],⟨areaIndex (2,8,9),false,(693717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 323, 33, 8, 38, 2, 331],⟨areaIndex (3,4,7),true,(128427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 324, 34, 9, 44, 29, 32],⟨areaIndex (3,5,7),true,(196213/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 327],⟨areaIndex (2,3,5),true,(709661/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 362, 347],⟨areaIndex (0,2,3),true,(326723/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[359, 26, 5],⟨areaIndex (0,5,9),true,(195517/500000)⟩⟩, .regular ⟨.polynomial 24,[9, 354, 349],⟨areaIndex (1,2,3),true,(167763/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 15, 331],⟨areaIndex (1,5,7),true,(171549/500000)⟩⟩, .regular ⟨.polynomial 26,[351, 348, 6],⟨areaIndex (2,3,4),true,(314427/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[302, 352, 6],⟨areaIndex (2,5,7),false,(617787/1000000)⟩⟩, .regular ⟨.polynomial 27,[347, 17, 334],⟨areaIndex (2,5,7),true,(311261/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(311261/1000000)⟩, ⟨areaIndex (2,5,7),false,(617787/1000000)⟩, ⟨areaIndex (2,3,4),true,(314427/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(171549/500000)⟩, ⟨areaIndex (1,2,3),true,(167763/500000)⟩, ⟨areaIndex (0,5,9),true,(195517/500000)⟩,
   ⟨areaIndex (0,2,3),true,(326723/1000000)⟩, ⟨areaIndex (2,3,5),true,(709661/1000000)⟩, ⟨areaIndex (3,5,7),true,(196213/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128427/1000000)⟩, ⟨areaIndex (2,8,9),false,(693717/1000000)⟩, ⟨areaIndex (5,8,9),true,(61799/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[6, 0, 305, 354, 304],⟨areaIndex (0,2,7),true,(140731/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 1, 23, 355, 305],⟨areaIndex (1,2,7),true,(18693/125000)⟩⟩,
   .regular ⟨.polynomial 3,[356, 349, 355, 2, 306],⟨areaIndex (2,7,9),true,(4123/40000)⟩⟩, .regular ⟨.polynomial 39,[9, 347, 31, 5, 307],⟨areaIndex (0,3,4),true,(5409/31250)⟩⟩,
   .regular ⟨.polynomial 31,[11, 345, 357, 348, 24],⟨areaIndex (3,5,9),true,(3521/31250)⟩⟩, .regular ⟨.polynomial 40,[27, 340, 8, 353, 6],⟨areaIndex (1,5,8),true,(12769/125000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 1, 353, 350, 310],⟨areaIndex (4,5,9),true,(113083/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 342, 355, 15, 8],⟨areaIndex (3,5,8),true,(136367/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[356, 42, 355, 343, 9],⟨areaIndex (5,8,9),true,(61803/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 12, 353, 7, 33, 368, 313],⟨areaIndex (1,4,7),true,(84439/500000)⟩⟩,
   .regular ⟨.polynomial 33,[377, 363, 3, 16, 15, 12, 314],⟨areaIndex (0,4,9),true,(204901/1000000)⟩⟩, .regular ⟨.polynomial 12,[346, 364, 344, 18, 2, 365, 36],⟨areaIndex (5,7,9),true,(127119/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(127119/1000000)⟩, ⟨areaIndex (0,4,9),true,(204901/1000000)⟩, ⟨areaIndex (1,4,7),true,(84439/500000)⟩,
   ⟨areaIndex (5,8,9),true,(61803/500000)⟩, ⟨areaIndex (3,5,8),true,(136367/1000000)⟩, ⟨areaIndex (4,5,9),true,(113083/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(12769/125000)⟩, ⟨areaIndex (3,5,9),true,(3521/31250)⟩, ⟨areaIndex (0,3,4),true,(5409/31250)⟩,
   ⟨areaIndex (2,7,9),true,(4123/40000)⟩, ⟨areaIndex (1,2,7),true,(18693/125000)⟩, ⟨areaIndex (0,2,7),true,(140731/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 34,[8, 360, 24, 317, 378, 19, 33],⟨areaIndex (0,3,8),true,(86663/500000)⟩⟩, .regular ⟨.polynomial 35,[379, 360, 43, 318, 2, 361, 34],⟨areaIndex (0,8,9),true,(174467/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 351, 21, 380, 319, 26, 345],⟨areaIndex (2,4,8),true,(151493/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 0, 362, 27, 368, 352, 319],⟨areaIndex (4,8,9),true,(16137/125000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 385, 370],⟨areaIndex (0,2,3),true,(326731/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 382, 9],⟨areaIndex (0,3,5),true,(402693/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 377, 372],⟨areaIndex (1,2,3),true,(41943/125000)⟩⟩, .regular ⟨.polynomial 42,[13, 38, 354],⟨areaIndex (1,5,7),true,(549/1600)⟩⟩,
   .regular ⟨.polynomial 45,[324, 368, 12],⟨areaIndex (2,3,8),false,(677633/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 369, 358],⟨areaIndex (2,4,5),true,(337493/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 19, 355],⟨areaIndex (2,8,9),true,(40167/125000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(41943/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(41943/125000)⟩, ⟨areaIndex (2,8,9),true,(40167/125000)⟩, ⟨areaIndex (2,4,5),true,(337493/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(677633/1000000)⟩, ⟨areaIndex (1,5,7),true,(549/1600)⟩, ⟨areaIndex (1,2,3),true,(41943/125000)⟩,
   ⟨areaIndex (0,3,5),true,(402693/1000000)⟩, ⟨areaIndex (0,2,3),true,(326731/1000000)⟩, ⟨areaIndex (4,8,9),true,(16137/125000)⟩,
   ⟨areaIndex (2,4,8),true,(151493/1000000)⟩, ⟨areaIndex (0,8,9),true,(174467/1000000)⟩, ⟨areaIndex (0,3,8),true,(86663/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 20,[26],⟨areaIndex (2,4,5),false,(685573/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(662507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[356, 363, 391, 392, 42, 16, 6],⟨areaIndex (1,7,8),true,(74003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[357, 364, 392, 393, 26, 378, 27],⟨areaIndex (2,7,8),true,(7829/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[358, 365, 393, 394, 397, 37, 36],⟨areaIndex (3,7,8),true,(109817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[333, 37, 29, 383, 406, 405, 404],⟨areaIndex (0,1,7),true,(14177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[334, 38, 30, 384, 13, 335],⟨areaIndex (0,2,7),true,(140733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[335, 39, 31, 385, 12, 7],⟨areaIndex (1,2,7),true,(37389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[33, 367, 4, 380, 8, 12],⟨areaIndex (1,5,8),true,(20433/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[34, 368, 5, 381, 35, 377, 42],⟨areaIndex (3,4,8),true,(65833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[35, 369, 6, 382, 381, 22],⟨areaIndex (5,8,9),true,(123609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[359, 0, 12, 383, 359],⟨areaIndex (2,8,9),false,(346853/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(346853/500000)⟩, ⟨areaIndex (5,8,9),true,(123609/1000000)⟩, ⟨areaIndex (3,4,8),true,(65833/500000)⟩,
   ⟨areaIndex (1,5,8),true,(20433/200000)⟩, ⟨areaIndex (1,2,7),true,(37389/250000)⟩, ⟨areaIndex (0,2,7),true,(140733/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14177/125000)⟩, ⟨areaIndex (3,7,8),true,(109817/1000000)⟩, ⟨areaIndex (2,7,8),true,(7829/62500)⟩,
   ⟨areaIndex (1,7,8),true,(74003/500000)⟩, ⟨areaIndex (2,3,4),false,(662507/1000000)⟩, ⟨areaIndex (2,4,5),false,(685573/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 369, 33, 8, 38, 2, 377],⟨areaIndex (3,4,7),true,(12843/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 370, 34, 9, 44, 29, 32],⟨areaIndex (3,5,7),true,(98113/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 373],⟨areaIndex (2,3,5),true,(709667/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 408, 393],⟨areaIndex (0,2,3),true,(326733/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[405, 26, 5],⟨areaIndex (0,5,9),true,(97769/250000)⟩⟩, .regular ⟨.polynomial 24,[9, 400, 395],⟨areaIndex (1,2,3),true,(83889/250000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 15, 377],⟨areaIndex (1,5,7),true,(343171/1000000)⟩⟩, .regular ⟨.polynomial 26,[397, 394, 6],⟨areaIndex (2,3,4),true,(31443/100000)⟩⟩,
   .regular ⟨.polynomial 43,[348, 398, 6],⟨areaIndex (2,5,7),false,(308887/500000)⟩⟩, .regular ⟨.polynomial 27,[393, 17, 380],⟨areaIndex (2,5,7),true,(9727/31250)⟩⟩,
   .regular ⟨.polynomial 46,[18, 43, 379],⟨areaIndex (2,8,9),true,(321339/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 1, 352, 401, 351],⟨areaIndex (0,2,7),true,(28147/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(28147/200000)⟩, ⟨areaIndex (2,8,9),true,(321339/1000000)⟩, ⟨areaIndex (2,5,7),true,(9727/31250)⟩,
   ⟨areaIndex (2,5,7),false,(308887/500000)⟩, ⟨areaIndex (2,3,4),true,(31443/100000)⟩, ⟨areaIndex (1,5,7),true,(343171/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(83889/250000)⟩, ⟨areaIndex (0,5,9),true,(97769/250000)⟩, ⟨areaIndex (0,2,3),true,(326733/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(709667/1000000)⟩, ⟨areaIndex (3,5,7),true,(98113/500000)⟩, ⟨areaIndex (3,4,7),true,(12843/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[6, 2, 24, 402, 352],⟨areaIndex (1,2,7),true,(149561/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 393, 31, 5, 353],⟨areaIndex (0,3,4),true,(173103/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 391, 403, 394, 24],⟨areaIndex (3,5,9),true,(4507/40000)⟩⟩, .regular ⟨.polynomial 40,[27, 386, 8, 399, 6],⟨areaIndex (1,5,8),true,(51087/500000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 1, 399, 396, 356],⟨areaIndex (4,5,9),true,(56543/500000)⟩⟩, .regular ⟨.polynomial 7,[14, 388, 401, 15, 8],⟨areaIndex (3,5,8),true,(136373/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[402, 42, 401, 389, 9],⟨areaIndex (5,8,9),true,(123611/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 420, 16, 347, 31, 42, 383],⟨areaIndex (0,2,8),true,(504/3125)⟩⟩,
   .regular ⟨.polynomial 11,[12, 13, 400, 7, 34, 415, 360],⟨areaIndex (1,4,7),true,(168907/1000000)⟩⟩, .regular ⟨.polynomial 33,[424, 410, 4, 17, 16, 13, 361],⟨areaIndex (0,4,9),true,(204919/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[393, 411, 391, 19, 3, 412, 37],⟨areaIndex (5,7,9),true,(31781/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 407, 25, 364, 425, 20, 34],⟨areaIndex (0,3,8),true,(43333/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(43333/250000)⟩, ⟨areaIndex (5,7,9),true,(31781/250000)⟩, ⟨areaIndex (0,4,9),true,(204919/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(168907/1000000)⟩, ⟨areaIndex (0,2,8),true,(504/3125)⟩, ⟨areaIndex (5,8,9),true,(123611/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(136373/1000000)⟩, ⟨areaIndex (4,5,9),true,(56543/500000)⟩, ⟨areaIndex (1,5,8),true,(51087/500000)⟩,
   ⟨areaIndex (3,5,9),true,(4507/40000)⟩, ⟨areaIndex (0,3,4),true,(173103/1000000)⟩, ⟨areaIndex (1,2,7),true,(149561/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[426, 407, 44, 365, 2, 408, 35],⟨areaIndex (0,8,9),true,(174477/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 398, 22, 427, 366, 27, 392],⟨areaIndex (2,4,8),true,(18937/125000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 0, 409, 28, 415, 399, 366],⟨areaIndex (4,8,9),true,(129101/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 432, 417],⟨areaIndex (0,2,3),true,(65347/200000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 429, 10],⟨areaIndex (0,3,5),true,(80541/200000)⟩⟩, .regular ⟨.polynomial 37,[16, 424, 419],⟨areaIndex (1,2,3),true,(335561/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 39, 401],⟨areaIndex (1,5,7),true,(17159/50000)⟩⟩, .regular ⟨.polynomial 45,[371, 415, 13],⟨areaIndex (2,3,8),false,(677627/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(335561/1000000)⟩⟩, .regular ⟨.polynomial 20,[25],⟨areaIndex (2,4,5),false,(68557/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[400, 407, 435, 436, 40, 13, 3],⟨areaIndex (1,7,8),true,(148017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[401, 408, 436, 437, 23, 422, 25],⟨areaIndex (2,7,8),true,(25053/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25053/200000)⟩, ⟨areaIndex (1,7,8),true,(148017/1000000)⟩, ⟨areaIndex (2,4,5),false,(68557/100000)⟩,
   ⟨areaIndex (1,2,5),true,(335561/1000000)⟩, ⟨areaIndex (2,3,8),false,(677627/1000000)⟩, ⟨areaIndex (1,5,7),true,(17159/50000)⟩,
   ⟨areaIndex (1,2,3),true,(335561/1000000)⟩, ⟨areaIndex (0,3,5),true,(80541/200000)⟩, ⟨areaIndex (0,2,3),true,(65347/200000)⟩,
   ⟨areaIndex (4,8,9),true,(129101/1000000)⟩, ⟨areaIndex (2,4,8),true,(18937/125000)⟩, ⟨areaIndex (0,8,9),true,(174477/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[402, 409, 437, 438, 441, 35, 34],⟨areaIndex (3,7,8),true,(54909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[402, 427, 432, 24, 365, 17, 13],⟨areaIndex (0,7,8),true,(123429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[378, 36, 28, 428, 10, 379],⟨areaIndex (0,2,7),true,(2199/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[379, 37, 29, 429, 9, 6],⟨areaIndex (1,2,7),true,(37391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[31, 411, 4, 424, 7, 9],⟨areaIndex (1,5,8),true,(51089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[32, 412, 5, 425, 33, 421, 40],⟨areaIndex (3,4,8),true,(131667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[33, 413, 6, 426, 425, 19],⟨areaIndex (5,8,9),true,(30903/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[403, 0, 32, 427, 403],⟨areaIndex (2,8,9),false,(693703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 413, 77, 8, 36, 2, 421],⟨areaIndex (3,4,7),true,(128431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 414, 78, 9, 42, 27, 30],⟨areaIndex (3,5,7),true,(19623/100000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 417],⟨areaIndex (2,3,5),true,(177417/250000)⟩⟩, .regular ⟨.polynomial 22,[8, 452, 437],⟨areaIndex (0,2,3),true,(20421/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(20421/62500)⟩, ⟨areaIndex (2,3,5),true,(177417/250000)⟩, ⟨areaIndex (3,5,7),true,(19623/100000)⟩,
   ⟨areaIndex (3,4,7),true,(128431/1000000)⟩, ⟨areaIndex (2,8,9),false,(693703/1000000)⟩, ⟨areaIndex (5,8,9),true,(30903/250000)⟩,
   ⟨areaIndex (3,4,8),true,(131667/1000000)⟩, ⟨areaIndex (1,5,8),true,(51089/500000)⟩, ⟨areaIndex (1,2,7),true,(37391/250000)⟩,
   ⟨areaIndex (0,2,7),true,(2199/15625)⟩, ⟨areaIndex (0,7,8),true,(123429/1000000)⟩, ⟨areaIndex (3,7,8),true,(54909/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 47,[449, 10, 419],⟨areaIndex (0,5,7),true,(309429/1000000)⟩⟩, .regular ⟨.polynomial 23,[450, 24, 6],⟨areaIndex (0,5,9),true,(391089/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 445, 440],⟨areaIndex (1,2,3),true,(83891/250000)⟩⟩, .regular ⟨.polynomial 25,[10, 16, 422],⟨areaIndex (1,5,7),true,(68639/200000)⟩⟩,
   .regular ⟨.polynomial 26,[442, 439, 7],⟨areaIndex (2,3,4),true,(314431/1000000)⟩⟩, .regular ⟨.polynomial 43,[393, 443, 7],⟨areaIndex (2,5,7),false,(61777/100000)⟩⟩,
   .regular ⟨.polynomial 27,[438, 18, 425],⟨areaIndex (2,5,7),true,(62253/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 0, 396, 445, 395],⟨areaIndex (0,2,7),true,(140737/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 1, 23, 446, 396],⟨areaIndex (1,2,7),true,(74783/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 437, 28, 4, 397],⟨areaIndex (0,3,4),true,(43277/250000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 429, 6, 442, 4],⟨areaIndex (1,5,8),true,(5109/50000)⟩⟩, .regular ⟨.polynomial 7,[12, 430, 443, 13, 5],⟨areaIndex (3,5,8),true,(1091/8000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(1091/8000)⟩, ⟨areaIndex (1,5,8),true,(5109/50000)⟩, ⟨areaIndex (0,3,4),true,(43277/250000)⟩,
   ⟨areaIndex (1,2,7),true,(74783/500000)⟩, ⟨areaIndex (0,2,7),true,(140737/1000000)⟩, ⟨areaIndex (2,5,7),true,(62253/200000)⟩,
   ⟨areaIndex (2,5,7),false,(61777/100000)⟩, ⟨areaIndex (2,3,4),true,(314431/1000000)⟩, ⟨areaIndex (1,5,7),true,(68639/200000)⟩,
   ⟨areaIndex (1,2,3),true,(83891/250000)⟩, ⟨areaIndex (0,5,9),true,(391089/1000000)⟩, ⟨areaIndex (0,5,7),true,(309429/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 8,[444, 37, 443, 431, 6],⟨areaIndex (5,8,9),true,(123613/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 462, 14, 389, 28, 37, 425],⟨areaIndex (0,2,8),true,(80643/500000)⟩⟩,
   .regular ⟨.polynomial 33,[465, 451, 45, 14, 12, 9, 402],⟨areaIndex (0,4,9),true,(51231/250000)⟩⟩, .regular ⟨.polynomial 12,[434, 452, 432, 16, 2, 453, 31],⟨areaIndex (5,7,9),true,(63563/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 448, 22, 405, 466, 17, 30],⟨areaIndex (0,3,8),true,(86667/500000)⟩⟩, .regular ⟨.polynomial 35,[467, 448, 38, 406, 2, 449, 31],⟨areaIndex (0,8,9),true,(174481/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 471, 456],⟨areaIndex (0,2,3),true,(326737/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 468, 7],⟨areaIndex (0,3,5),true,(402709/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[469, 2, 7],⟨areaIndex (0,5,9),true,(195547/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 464, 459],⟨areaIndex (1,2,3),true,(167783/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 35, 441],⟨areaIndex (1,5,7),true,(343197/1000000)⟩⟩, .regular ⟨.polynomial 49,[455, 431, 10],⟨areaIndex (2,8,9),false,(346851/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(346851/500000)⟩, ⟨areaIndex (1,5,7),true,(343197/1000000)⟩, ⟨areaIndex (1,2,3),true,(167783/500000)⟩,
   ⟨areaIndex (0,5,9),true,(195547/500000)⟩, ⟨areaIndex (0,3,5),true,(402709/1000000)⟩, ⟨areaIndex (0,2,3),true,(326737/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(174481/1000000)⟩, ⟨areaIndex (0,3,8),true,(86667/500000)⟩, ⟨areaIndex (5,7,9),true,(63563/500000)⟩,
   ⟨areaIndex (0,4,9),true,(51231/250000)⟩, ⟨areaIndex (0,2,8),true,(80643/500000)⟩, ⟨areaIndex (5,8,9),true,(123613/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(167783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[439, 446, 474, 475, 6, 20, 26],⟨areaIndex (2,3,8),true,(181933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[440, 447, 475, 476, 18, 461, 19],⟨areaIndex (2,7,8),true,(62633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[440, 465, 470, 18, 403, 13, 10],⟨areaIndex (0,7,8),true,(123431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[416, 30, 21, 466, 6, 3],⟨areaIndex (1,2,7),true,(149567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[417, 17, 461, 3, 7, 4],⟨areaIndex (1,2,8),true,(42257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[6, 447, 111, 3, 31, 18, 63],⟨areaIndex (3,5,7),true,(196231/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(196231/1000000)⟩, ⟨areaIndex (1,2,8),true,(42257/250000)⟩, ⟨areaIndex (1,2,7),true,(149567/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(123431/1000000)⟩, ⟨areaIndex (2,7,8),true,(62633/500000)⟩, ⟨areaIndex (2,3,8),true,(181933/500000)⟩,
   ⟨areaIndex (1,2,5),true,(167783/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(402709/1000000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(86667/500000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(309429/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(195547/500000)⟩,
   ⟨areaIndex (0,7,8),true,(123431/1000000)⟩, ⟨areaIndex (1,2,3),true,(167783/500000)⟩, ⟨areaIndex (1,2,7),true,(149567/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(42257/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(343197/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(314431/1000000)⟩, ⟨areaIndex (2,3,8),true,(181933/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(62253/200000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(196231/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(63563/500000)⟩, ⟨areaIndex (5,8,9),true,(123613/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmStage0
