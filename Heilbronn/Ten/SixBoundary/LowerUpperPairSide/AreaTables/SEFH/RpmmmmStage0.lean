module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(157292265657/200000000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157292265657/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 2 4 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 5 0 2 3 4

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,3,5) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,4,7) 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (2,4,9) 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 2 4 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,3,4)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,4,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 0 3 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 8 0 1 3 4

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 0 2 3 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 40, 19],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 37, 19],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 24, 20],⟨areaIndex (2,3,8),false,(683539/1000000)⟩⟩, .regular ⟨.polynomial 3,[37, 28, 35, 29, 4],⟨areaIndex (1,2,3),true,(93063/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 18, 43, 29, 1],⟨areaIndex (0,3,9),true,(32961/250000)⟩⟩, .regular ⟨.polynomial 5,[47, 21, 45, 23, 3],⟨areaIndex (3,4,7),true,(5521/50000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 16, 42, 0, 5],⟨areaIndex (3,4,8),true,(3527/31250)⟩⟩, .regular ⟨.polynomial 7,[29, 2, 16, 52, 28, 46, 12],⟨areaIndex (2,8,9),true,(32837/250000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 37, 34, 54, 50, 41, 11],⟨areaIndex (0,2,4),true,(77459/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 32, 26, 0, 49, 33, 11],⟨areaIndex (0,5,7),true,(117393/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 46, 3],⟨areaIndex (0,3,8),false,(642977/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 1, 28],⟨areaIndex (0,3,5),true,(303393/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(303393/1000000)⟩, ⟨areaIndex (0,3,8),false,(642977/1000000)⟩, ⟨areaIndex (0,5,7),true,(117393/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(77459/500000)⟩, ⟨areaIndex (2,8,9),true,(32837/250000)⟩, ⟨areaIndex (3,4,8),true,(3527/31250)⟩,
   ⟨areaIndex (3,4,7),true,(5521/50000)⟩, ⟨areaIndex (0,3,9),true,(32961/250000)⟩, ⟨areaIndex (1,2,3),true,(93063/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(683539/1000000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 4, 21],⟨areaIndex (2,4,9),true,(79337/250000)⟩⟩, .regular ⟨.polynomial 13,[9],⟨areaIndex (1,2,5),true,(93063/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[20, 9, 52, 55, 60, 41],⟨areaIndex (2,3,7),true,(26489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[21, 10, 53, 56, 7, 18],⟨areaIndex (2,4,7),false,(641007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[22, 10, 53, 56, 60, 42, 4],⟨areaIndex (2,8,9),true,(166739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[7, 34, 53, 58, 60, 11],⟨areaIndex (3,4,7),true,(3647/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[21, 0, 42, 3, 63, 7, 57],⟨areaIndex (0,5,7),true,(80253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[22, 1, 43, 4, 6, 50, 49],⟨areaIndex (1,5,7),true,(3097/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[23, 2, 44, 5, 6, 21],⟨areaIndex (4,5,7),false,(475553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[5, 32, 42, 44, 48, 3],⟨areaIndex (3,4,8),true,(5881/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[24, 32, 5, 45, 68, 28, 18],⟨areaIndex (0,3,8),false,(302649/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(302649/500000)⟩, ⟨areaIndex (3,4,8),true,(5881/50000)⟩, ⟨areaIndex (4,5,7),false,(475553/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(3097/15625)⟩, ⟨areaIndex (0,5,7),true,(80253/500000)⟩, ⟨areaIndex (3,4,7),true,(3647/31250)⟩,
   ⟨areaIndex (2,8,9),true,(166739/1000000)⟩, ⟨areaIndex (2,4,7),false,(641007/1000000)⟩, ⟨areaIndex (2,3,7),true,(26489/250000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(93063/1000000)⟩, ⟨areaIndex (2,4,9),true,(79337/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[25, 33, 6, 46, 26, 49],⟨areaIndex (2,3,8),false,(326447/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[3, 33, 35, 37, 53, 4],⟨areaIndex (1,7,8),true,(93323/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 66, 7],⟨areaIndex (0,4,7),false,(639137/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 7, 44],⟨areaIndex (0,3,5),true,(173253/500000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 2, 38],⟨areaIndex (1,4,7),true,(279323/1000000)⟩⟩, .regular ⟨.polynomial 17,[51, 11, 38],⟨areaIndex (2,4,9),true,(352739/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 44, 69, 55, 5],⟨areaIndex (0,3,9),true,(8627/62500)⟩⟩, .regular ⟨.polynomial 5,[73, 47, 71, 8, 7],⟨areaIndex (3,4,7),true,(124699/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 9, 74, 54, 34],⟨areaIndex (0,4,8),true,(4759/50000)⟩⟩, .regular ⟨.polynomial 19,[24, 46, 71, 56, 6],⟨areaIndex (2,4,5),true,(54111/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 19, 72, 57, 47],⟨areaIndex (0,2,4),false,(607989/1000000)⟩⟩, .regular ⟨.polynomial 6,[77, 45, 2, 3, 8],⟨areaIndex (3,4,8),true,(119553/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(119553/1000000)⟩, ⟨areaIndex (0,2,4),false,(607989/1000000)⟩, ⟨areaIndex (2,4,5),true,(54111/500000)⟩,
   ⟨areaIndex (0,4,8),true,(4759/50000)⟩, ⟨areaIndex (3,4,7),true,(124699/1000000)⟩, ⟨areaIndex (0,3,9),true,(8627/62500)⟩,
   ⟨areaIndex (2,4,9),true,(352739/1000000)⟩, ⟨areaIndex (1,4,7),true,(279323/1000000)⟩, ⟨areaIndex (0,3,5),true,(173253/500000)⟩,
   ⟨areaIndex (0,4,7),false,(639137/1000000)⟩, ⟨areaIndex (1,7,8),true,(93323/1000000)⟩, ⟨areaIndex (2,3,8),false,(326447/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[7, 44, 15, 46, 14],⟨areaIndex (1,7,8),true,(46693/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 77, 50, 82, 60, 9, 42],⟨areaIndex (2,5,7),true,(201349/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 67, 64, 84, 80, 24, 41],⟨areaIndex (0,2,4),true,(77481/500000)⟩⟩, .regular ⟨.polynomial 22,[0, 47, 77, 59, 83, 49, 24],⟨areaIndex (0,7,8),true,(829/8000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 82, 42],⟨areaIndex (0,2,3),false,(97941/125000)⟩⟩, .regular ⟨.polynomial 24,[81, 1, 57],⟨areaIndex (0,3,8),true,(2317/8000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 2, 52],⟨areaIndex (0,4,7),true,(58361/200000)⟩⟩, .regular ⟨.polynomial 26,[70, 6, 53],⟨areaIndex (1,4,7),true,(139693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[49, 12, 1, 84, 89, 70],⟨areaIndex (2,3,7),true,(4393/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[50, 13, 2, 85, 6, 47],⟨areaIndex (2,4,7),false,(623767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[51, 10, 13, 4, 89, 71, 16],⟨areaIndex (2,8,9),true,(181623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[23, 63, 7, 87, 89, 11],⟨areaIndex (3,4,7),true,(31249/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31249/250000)⟩, ⟨areaIndex (2,8,9),true,(181623/1000000)⟩, ⟨areaIndex (2,4,7),false,(623767/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4393/40000)⟩, ⟨areaIndex (1,4,7),true,(139693/500000)⟩, ⟨areaIndex (0,4,7),true,(58361/200000)⟩,
   ⟨areaIndex (0,3,8),true,(2317/8000)⟩, ⟨areaIndex (0,2,3),false,(97941/125000)⟩, ⟨areaIndex (0,7,8),true,(829/8000)⟩,
   ⟨areaIndex (0,2,4),true,(77481/500000)⟩, ⟨areaIndex (2,5,7),true,(201349/1000000)⟩, ⟨areaIndex (1,7,8),true,(46693/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[50, 0, 71, 3, 92, 20, 86],⟨areaIndex (0,5,7),true,(174339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[51, 1, 72, 4, 35, 79, 78],⟨areaIndex (1,5,7),true,(24783/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[52, 2, 73, 5, 35, 50],⟨areaIndex (4,5,7),false,(470303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[5, 61, 71, 73, 77, 3],⟨areaIndex (3,4,8),true,(122107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[53, 61, 5, 74, 97, 57, 21],⟨areaIndex (0,3,8),false,(302283/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[2, 61, 63, 65, 9, 3],⟨areaIndex (1,7,8),true,(23613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[3, 62, 64, 66, 77, 16],⟨areaIndex (2,7,8),true,(47493/500000)⟩⟩, .regular ⟨.polynomial 0,[60, 95, 7],⟨areaIndex (0,4,7),false,(126169/200000)⟩⟩,
   .regular ⟨.polynomial 15,[96, 7, 73],⟨areaIndex (0,3,5),true,(360339/1000000)⟩⟩, .regular ⟨.polynomial 16,[84, 3, 67],⟨areaIndex (1,4,7),true,(70113/250000)⟩⟩,
   .regular ⟨.polynomial 27,[80, 3, 68],⟨areaIndex (2,4,7),true,(140493/500000)⟩⟩, .regular ⟨.polynomial 17,[81, 12, 68],⟨areaIndex (2,4,9),true,(367623/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(367623/1000000)⟩, ⟨areaIndex (2,4,7),true,(140493/500000)⟩, ⟨areaIndex (1,4,7),true,(70113/250000)⟩,
   ⟨areaIndex (0,3,5),true,(360339/1000000)⟩, ⟨areaIndex (0,4,7),false,(126169/200000)⟩, ⟨areaIndex (2,7,8),true,(47493/500000)⟩,
   ⟨areaIndex (1,7,8),true,(23613/250000)⟩, ⟨areaIndex (0,3,8),false,(302283/500000)⟩, ⟨areaIndex (3,4,8),true,(122107/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(470303/1000000)⟩, ⟨areaIndex (1,5,7),true,(24783/125000)⟩, ⟨areaIndex (0,5,7),true,(174339/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 28,[109, 86, 21, 56, 19],⟨areaIndex (1,2,4),true,(100779/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 86, 93, 87, 62],⟨areaIndex (1,2,3),true,(93983/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[107, 76, 20, 87, 37],⟨areaIndex (0,3,9),true,(27909/200000)⟩⟩, .regular ⟨.polynomial 5,[105, 79, 103, 11, 10],⟨areaIndex (3,4,7),true,(125541/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[111, 90, 106, 3, 68],⟨areaIndex (0,2,4),true,(40057/250000)⟩⟩, .regular ⟨.polynomial 18,[0, 13, 107, 87, 67],⟨areaIndex (0,4,8),true,(3869/40000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 79, 104, 7, 10],⟨areaIndex (2,4,5),true,(56143/500000)⟩⟩, .regular ⟨.polynomial 19,[11, 52, 105, 8, 80],⟨areaIndex (0,2,4),false,(598233/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[94, 78, 90, 4, 22],⟨areaIndex (3,4,8),true,(30547/250000)⟩⟩, .regular ⟨.polynomial 20,[11, 77, 19, 79, 18],⟨areaIndex (1,7,8),true,(94663/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 78, 32, 80, 19],⟨areaIndex (2,7,8),true,(95379/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 111, 84, 116, 12, 14, 76],⟨areaIndex (2,5,7),true,(12949/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(12949/62500)⟩, ⟨areaIndex (2,7,8),true,(95379/1000000)⟩, ⟨areaIndex (1,7,8),true,(94663/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(30547/250000)⟩, ⟨areaIndex (0,2,4),false,(598233/1000000)⟩, ⟨areaIndex (2,4,5),true,(56143/500000)⟩,
   ⟨areaIndex (0,4,8),true,(3869/40000)⟩, ⟨areaIndex (0,2,4),true,(40057/250000)⟩, ⟨areaIndex (3,4,7),true,(125541/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(27909/200000)⟩, ⟨areaIndex (1,2,3),true,(93983/1000000)⟩, ⟨areaIndex (1,2,4),true,(100779/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[7, 80, 110, 1, 116, 82, 57],⟨areaIndex (0,7,8),true,(105949/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 115, 75],⟨areaIndex (0,2,3),false,(193443/250000)⟩⟩,
   .regular ⟨.polynomial 24,[114, 1, 90],⟨areaIndex (0,3,8),true,(291949/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 2, 85],⟨areaIndex (0,4,7),true,(147837/500000)⟩⟩,
   .regular ⟨.polynomial 26,[103, 6, 86],⟨areaIndex (1,4,7),true,(280663/1000000)⟩⟩, .regular ⟨.polynomial 32,[99, 6, 87],⟨areaIndex (2,4,7),true,(281379/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16],⟨areaIndex (1,2,5),true,(93983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[84, 15, 3, 119, 124, 105],⟨areaIndex (2,3,7),true,(110053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[85, 16, 4, 120, 15, 82],⟨areaIndex (2,4,7),false,(155493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[86, 12, 15, 6, 124, 106, 21],⟨areaIndex (2,8,9),true,(187453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[29, 98, 9, 122, 124, 13],⟨areaIndex (3,4,7),true,(125553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[85, 0, 5, 3, 127, 26, 121],⟨areaIndex (0,5,7),true,(179509/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(179509/1000000)⟩, ⟨areaIndex (3,4,7),true,(125553/1000000)⟩, ⟨areaIndex (2,8,9),true,(187453/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(155493/250000)⟩, ⟨areaIndex (2,3,7),true,(110053/1000000)⟩, ⟨areaIndex (1,2,5),true,(93983/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(281379/1000000)⟩, ⟨areaIndex (1,4,7),true,(280663/1000000)⟩, ⟨areaIndex (0,4,7),true,(147837/500000)⟩,
   ⟨areaIndex (0,3,8),true,(291949/1000000)⟩, ⟨areaIndex (0,2,3),false,(193443/250000)⟩, ⟨areaIndex (0,7,8),true,(105949/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[86, 1, 6, 4, 5, 114, 113],⟨areaIndex (1,5,7),true,(199657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[87, 2, 7, 5, 70, 85],⟨areaIndex (4,5,7),false,(117493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[5, 96, 15, 108, 112, 3],⟨areaIndex (3,4,8),true,(122543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[88, 96, 5, 109, 132, 92, 24],⟨areaIndex (0,3,8),false,(151097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[2, 96, 98, 100, 11, 3],⟨areaIndex (1,7,8),true,(95047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[3, 97, 99, 101, 11, 17],⟨areaIndex (2,7,8),true,(48339/500000)⟩⟩,
   .regular ⟨.polynomial 0,[95, 130, 7],⟨areaIndex (0,4,7),false,(39393/62500)⟩⟩, .regular ⟨.polynomial 15,[131, 7, 108],⟨areaIndex (0,3,5),true,(365509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[119, 3, 102],⟨areaIndex (1,4,7),true,(281047/1000000)⟩⟩, .regular ⟨.polynomial 27,[115, 3, 103],⟨areaIndex (2,4,7),true,(141339/500000)⟩⟩,
   .regular ⟨.polynomial 17,[116, 12, 103],⟨areaIndex (2,4,9),true,(373453/1000000)⟩⟩, .regular ⟨.polynomial 28,[144, 121, 30, 33, 21],⟨areaIndex (1,2,4),true,(102873/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(102873/1000000)⟩, ⟨areaIndex (2,4,9),true,(373453/1000000)⟩, ⟨areaIndex (2,4,7),true,(141339/500000)⟩,
   ⟨areaIndex (1,4,7),true,(281047/1000000)⟩, ⟨areaIndex (0,3,5),true,(365509/1000000)⟩, ⟨areaIndex (0,4,7),false,(39393/62500)⟩,
   ⟨areaIndex (2,7,8),true,(48339/500000)⟩, ⟨areaIndex (1,7,8),true,(95047/1000000)⟩, ⟨areaIndex (0,3,8),false,(151097/250000)⟩,
   ⟨areaIndex (3,4,8),true,(122543/1000000)⟩, ⟨areaIndex (4,5,7),false,(117493/250000)⟩, ⟨areaIndex (1,5,7),true,(199657/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[0, 121, 128, 122, 97],⟨areaIndex (1,2,3),true,(94231/1000000)⟩⟩, .regular ⟨.polynomial 4,[142, 111, 22, 122, 72],⟨areaIndex (0,3,9),true,(139877/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[140, 114, 138, 11, 10],⟨areaIndex (3,4,7),true,(25129/200000)⟩⟩, .regular ⟨.polynomial 29,[146, 125, 141, 3, 103],⟨areaIndex (0,2,4),true,(161853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 13, 142, 122, 102],⟨areaIndex (0,4,8),true,(19407/200000)⟩⟩, .regular ⟨.polynomial 19,[1, 114, 139, 7, 10],⟨areaIndex (2,4,5),true,(56677/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 87, 140, 8, 115],⟨areaIndex (0,2,4),false,(298529/500000)⟩⟩, .regular ⟨.polynomial 30,[129, 113, 125, 4, 22],⟨areaIndex (3,4,8),true,(30639/250000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 112, 19, 114, 18],⟨areaIndex (1,7,8),true,(95123/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 113, 33, 115, 19],⟨areaIndex (2,7,8),true,(19387/200000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 146, 119, 151, 12, 14, 111],⟨areaIndex (2,5,7),true,(209741/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 115, 145, 1, 151, 117, 92],⟨areaIndex (0,7,8),true,(21383/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(21383/200000)⟩, ⟨areaIndex (2,5,7),true,(209741/1000000)⟩, ⟨areaIndex (2,7,8),true,(19387/200000)⟩,
   ⟨areaIndex (1,7,8),true,(95123/1000000)⟩, ⟨areaIndex (3,4,8),true,(30639/250000)⟩, ⟨areaIndex (0,2,4),false,(298529/500000)⟩,
   ⟨areaIndex (2,4,5),true,(56677/500000)⟩, ⟨areaIndex (0,4,8),true,(19407/200000)⟩, ⟨areaIndex (0,2,4),true,(161853/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25129/200000)⟩, ⟨areaIndex (0,3,9),true,(139877/1000000)⟩, ⟨areaIndex (1,2,3),true,(94231/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[5, 150, 110],⟨areaIndex (0,2,3),false,(772597/1000000)⟩⟩, .regular ⟨.polynomial 24,[149, 1, 125],⟨areaIndex (0,3,8),true,(58583/200000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 2, 120],⟨areaIndex (0,4,7),true,(5939/20000)⟩⟩, .regular ⟨.polynomial 26,[138, 6, 121],⟨areaIndex (1,4,7),true,(281123/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[134, 6, 122],⟨areaIndex (2,4,7),true,(56587/200000)⟩⟩, .regular ⟨.polynomial 13,[16],⟨areaIndex (1,2,5),true,(94231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[119, 15, 3, 154, 159, 140],⟨areaIndex (2,3,7),true,(110081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[120, 16, 4, 155, 15, 117],⟨areaIndex (2,4,7),false,(124321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[121, 12, 15, 6, 159, 141, 21],⟨areaIndex (2,8,9),true,(189777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[29, 133, 9, 157, 159, 13],⟨areaIndex (3,4,7),true,(125647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[120, 0, 5, 3, 162, 26, 156],⟨areaIndex (0,5,7),true,(18167/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[121, 1, 6, 4, 5, 149, 148],⟨areaIndex (1,5,7),true,(200369/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(200369/1000000)⟩, ⟨areaIndex (0,5,7),true,(18167/100000)⟩, ⟨areaIndex (3,4,7),true,(125647/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(189777/1000000)⟩, ⟨areaIndex (2,4,7),false,(124321/200000)⟩, ⟨areaIndex (2,3,7),true,(110081/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(94231/1000000)⟩, ⟨areaIndex (2,4,7),true,(56587/200000)⟩, ⟨areaIndex (1,4,7),true,(281123/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5939/20000)⟩, ⟨areaIndex (0,3,8),true,(58583/200000)⟩, ⟨areaIndex (0,2,3),false,(772597/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[122, 2, 7, 5, 105, 120],⟨areaIndex (4,5,7),false,(469923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[5, 131, 15, 143, 147, 3],⟨areaIndex (3,4,8),true,(122629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[123, 131, 5, 144, 167, 127, 24],⟨areaIndex (0,3,8),false,(151087/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[2, 131, 133, 135, 11, 3],⟨areaIndex (1,7,8),true,(95289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[3, 132, 134, 136, 11, 17],⟨areaIndex (2,7,8),true,(48751/500000)⟩⟩, .regular ⟨.polynomial 0,[130, 165, 7],⟨areaIndex (0,4,7),false,(315097/500000)⟩⟩,
   .regular ⟨.polynomial 15,[166, 7, 143],⟨areaIndex (0,3,5),true,(36767/100000)⟩⟩, .regular ⟨.polynomial 16,[154, 3, 137],⟨areaIndex (1,4,7),true,(281289/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[150, 3, 138],⟨areaIndex (2,4,7),true,(141751/500000)⟩⟩, .regular ⟨.polynomial 17,[151, 12, 138],⟨areaIndex (2,4,9),true,(375777/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[179, 156, 30, 33, 21],⟨areaIndex (1,2,4),true,(103279/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 156, 163, 157, 132],⟨areaIndex (1,2,3),true,(94279/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(94279/1000000)⟩, ⟨areaIndex (1,2,4),true,(103279/1000000)⟩, ⟨areaIndex (2,4,9),true,(375777/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(141751/500000)⟩, ⟨areaIndex (1,4,7),true,(281289/1000000)⟩, ⟨areaIndex (0,3,5),true,(36767/100000)⟩,
   ⟨areaIndex (0,4,7),false,(315097/500000)⟩, ⟨areaIndex (2,7,8),true,(48751/500000)⟩, ⟨areaIndex (1,7,8),true,(95289/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(151087/250000)⟩, ⟨areaIndex (3,4,8),true,(122629/1000000)⟩, ⟨areaIndex (4,5,7),false,(469923/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[177, 146, 22, 157, 107],⟨areaIndex (0,3,9),true,(70007/500000)⟩⟩, .regular ⟨.polynomial 5,[175, 149, 173, 11, 10],⟨areaIndex (3,4,7),true,(62833/500000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 160, 176, 3, 138],⟨areaIndex (0,2,4),true,(20271/125000)⟩⟩, .regular ⟨.polynomial 18,[0, 13, 177, 157, 137],⟨areaIndex (0,4,8),true,(19419/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 149, 174, 7, 10],⟨areaIndex (2,4,5),true,(3551/31250)⟩⟩, .regular ⟨.polynomial 19,[11, 122, 175, 8, 150],⟨areaIndex (0,2,4),false,(14917/25000)⟩⟩,
   .regular ⟨.polynomial 30,[164, 148, 160, 4, 22],⟨areaIndex (3,4,8),true,(15329/125000)⟩⟩, .regular ⟨.polynomial 20,[11, 147, 19, 149, 18],⟨areaIndex (1,7,8),true,(47661/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 148, 33, 150, 19],⟨areaIndex (2,7,8),true,(19523/200000)⟩⟩, .regular ⟨.polynomial 21,[4, 181, 154, 186, 12, 14, 146],⟨areaIndex (2,5,7),true,(6589/31250)⟩⟩,
   .regular ⟨.polynomial 22,[7, 150, 180, 1, 186, 152, 127],⟨areaIndex (0,7,8),true,(53609/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 185, 145],⟨areaIndex (0,2,3),false,(772219/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(772219/1000000)⟩, ⟨areaIndex (0,7,8),true,(53609/500000)⟩, ⟨areaIndex (2,5,7),true,(6589/31250)⟩,
   ⟨areaIndex (2,7,8),true,(19523/200000)⟩, ⟨areaIndex (1,7,8),true,(47661/500000)⟩, ⟨areaIndex (3,4,8),true,(15329/125000)⟩,
   ⟨areaIndex (0,2,4),false,(14917/25000)⟩, ⟨areaIndex (2,4,5),true,(3551/31250)⟩, ⟨areaIndex (0,4,8),true,(19419/200000)⟩,
   ⟨areaIndex (0,2,4),true,(20271/125000)⟩, ⟨areaIndex (3,4,7),true,(62833/500000)⟩, ⟨areaIndex (0,3,9),true,(70007/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[184, 1, 160],⟨areaIndex (0,3,8),true,(146609/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 2, 155],⟨areaIndex (0,4,7),true,(297313/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[173, 6, 156],⟨areaIndex (1,4,7),true,(140661/500000)⟩⟩, .regular ⟨.polynomial 32,[169, 6, 157],⟨areaIndex (2,4,7),true,(56723/200000)⟩⟩,
   .regular ⟨.polynomial 13,[16],⟨areaIndex (1,2,5),true,(94279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[154, 15, 3, 189, 194, 175],⟨areaIndex (2,3,7),true,(110087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[155, 16, 4, 190, 15, 152],⟨areaIndex (2,4,7),false,(621533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[156, 12, 15, 6, 194, 176, 21],⟨areaIndex (2,8,9),true,(4767/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[29, 168, 9, 192, 194, 13],⟨areaIndex (3,4,7),true,(125667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[155, 0, 5, 3, 197, 26, 191],⟨areaIndex (0,5,7),true,(45647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[156, 1, 6, 4, 5, 184, 183],⟨areaIndex (1,5,7),true,(200647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[157, 2, 7, 5, 140, 155],⟨areaIndex (4,5,7),false,(58739/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(58739/125000)⟩, ⟨areaIndex (1,5,7),true,(200647/1000000)⟩, ⟨areaIndex (0,5,7),true,(45647/250000)⟩,
   ⟨areaIndex (3,4,7),true,(125667/1000000)⟩, ⟨areaIndex (2,8,9),true,(4767/25000)⟩, ⟨areaIndex (2,4,7),false,(621533/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(110087/1000000)⟩, ⟨areaIndex (1,2,5),true,(94279/1000000)⟩, ⟨areaIndex (2,4,7),true,(56723/200000)⟩,
   ⟨areaIndex (1,4,7),true,(140661/500000)⟩, ⟨areaIndex (0,4,7),true,(297313/1000000)⟩, ⟨areaIndex (0,3,8),true,(146609/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[5, 166, 15, 178, 182, 3],⟨areaIndex (3,4,8),true,(61323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[158, 166, 5, 179, 202, 162, 24],⟨areaIndex (0,3,8),false,(151083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[2, 166, 168, 170, 11, 3],⟨areaIndex (1,7,8),true,(47693/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[3, 167, 169, 171, 11, 17],⟨areaIndex (2,7,8),true,(48929/500000)⟩⟩,
   .regular ⟨.polynomial 0,[165, 200, 7],⟨areaIndex (0,4,7),false,(315087/500000)⟩⟩, .regular ⟨.polynomial 15,[201, 7, 178],⟨areaIndex (0,3,5),true,(92147/250000)⟩⟩,
   .regular ⟨.polynomial 16,[189, 3, 172],⟨areaIndex (1,4,7),true,(140693/500000)⟩⟩, .regular ⟨.polynomial 27,[185, 3, 173],⟨areaIndex (2,4,7),true,(141929/500000)⟩⟩,
   .regular ⟨.polynomial 17,[186, 12, 173],⟨areaIndex (2,4,9),true,(9417/25000)⟩⟩, .regular ⟨.polynomial 28,[214, 191, 30, 33, 21],⟨areaIndex (1,2,4),true,(51689/500000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 191, 198, 192, 167],⟨areaIndex (1,2,3),true,(9429/100000)⟩⟩, .regular ⟨.polynomial 4,[212, 181, 22, 192, 142],⟨areaIndex (0,3,9),true,(140057/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(140057/1000000)⟩, ⟨areaIndex (1,2,3),true,(9429/100000)⟩, ⟨areaIndex (1,2,4),true,(51689/500000)⟩,
   ⟨areaIndex (2,4,9),true,(9417/25000)⟩, ⟨areaIndex (2,4,7),true,(141929/500000)⟩, ⟨areaIndex (1,4,7),true,(140693/500000)⟩,
   ⟨areaIndex (0,3,5),true,(92147/250000)⟩, ⟨areaIndex (0,4,7),false,(315087/500000)⟩, ⟨areaIndex (2,7,8),true,(48929/500000)⟩,
   ⟨areaIndex (1,7,8),true,(47693/500000)⟩, ⟨areaIndex (0,3,8),false,(151083/250000)⟩, ⟨areaIndex (3,4,8),true,(61323/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 5,[210, 184, 208, 11, 10],⟨areaIndex (3,4,7),true,(15709/125000)⟩⟩, .regular ⟨.polynomial 29,[216, 195, 211, 3, 173],⟨areaIndex (0,2,4),true,(32449/200000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 13, 212, 192, 172],⟨areaIndex (0,4,8),true,(97109/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 184, 209, 7, 10],⟨areaIndex (2,4,5),true,(56861/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 157, 210, 8, 185],⟨areaIndex (0,2,4),false,(29827/50000)⟩⟩, .regular ⟨.polynomial 30,[199, 183, 195, 4, 22],⟨areaIndex (3,4,8),true,(122647/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 182, 19, 184, 18],⟨areaIndex (1,7,8),true,(47699/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 183, 33, 185, 19],⟨areaIndex (2,7,8),true,(48953/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 216, 189, 221, 12, 14, 181],⟨areaIndex (2,5,7),true,(211319/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 185, 215, 1, 221, 187, 162],⟨areaIndex (0,7,8),true,(10733/100000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 220, 180],⟨areaIndex (0,2,3),false,(772079/1000000)⟩⟩, .regular ⟨.polynomial 33,[184, 219, 10],⟨areaIndex (0,4,7),false,(630169/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(630169/1000000)⟩, ⟨areaIndex (0,2,3),false,(772079/1000000)⟩, ⟨areaIndex (0,7,8),true,(10733/100000)⟩,
   ⟨areaIndex (2,5,7),true,(211319/1000000)⟩, ⟨areaIndex (2,7,8),true,(48953/500000)⟩, ⟨areaIndex (1,7,8),true,(47699/500000)⟩,
   ⟨areaIndex (3,4,8),true,(122647/1000000)⟩, ⟨areaIndex (0,2,4),false,(29827/50000)⟩, ⟨areaIndex (2,4,5),true,(56861/500000)⟩,
   ⟨areaIndex (0,4,8),true,(97109/1000000)⟩, ⟨areaIndex (0,2,4),true,(32449/200000)⟩, ⟨areaIndex (3,4,7),true,(15709/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[220, 2, 196],⟨areaIndex (0,3,8),true,(29333/100000)⟩⟩, .regular ⟨.polynomial 25,[10, 3, 191],⟨areaIndex (0,4,7),true,(297439/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[209, 7, 192],⟨areaIndex (1,4,7),true,(140699/500000)⟩⟩, .regular ⟨.polynomial 32,[205, 7, 193],⟨areaIndex (2,4,7),true,(141953/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17],⟨areaIndex (1,2,5),true,(9429/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[190, 16, 3, 225, 230, 211],⟨areaIndex (2,3,7),true,(110089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[191, 17, 4, 226, 16, 188],⟨areaIndex (2,4,7),false,(310757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[192, 13, 16, 6, 230, 212, 22],⟨areaIndex (2,8,9),true,(19103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[190, 19, 4, 2, 232, 26, 226],⟨areaIndex (0,5,7),true,(9149/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[191, 20, 5, 3, 4, 219, 218],⟨areaIndex (1,5,7),true,(200761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[192, 21, 6, 4, 175, 190],⟨areaIndex (4,5,7),false,(469909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[4, 201, 15, 213, 217, 22],⟨areaIndex (3,4,8),true,(122651/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(122651/1000000)⟩, ⟨areaIndex (4,5,7),false,(469909/1000000)⟩, ⟨areaIndex (1,5,7),true,(200761/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(9149/50000)⟩, ⟨areaIndex (2,8,9),true,(19103/100000)⟩, ⟨areaIndex (2,4,7),false,(310757/500000)⟩,
   ⟨areaIndex (2,3,7),true,(110089/1000000)⟩, ⟨areaIndex (1,2,5),true,(9429/100000)⟩, ⟨areaIndex (2,4,7),true,(141953/500000)⟩,
   ⟨areaIndex (1,4,7),true,(140699/500000)⟩, ⟨areaIndex (0,4,7),true,(297439/1000000)⟩, ⟨areaIndex (0,3,8),true,(29333/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[193, 201, 4, 214, 237, 197, 24],⟨areaIndex (0,3,8),false,(604327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[2, 201, 203, 205, 10, 3],⟨areaIndex (1,7,8),true,(1491/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[3, 202, 204, 206, 10, 17],⟨areaIndex (2,7,8),true,(9801/100000)⟩⟩, .regular ⟨.polynomial 15,[235, 6, 212],⟨areaIndex (0,3,5),true,(18449/50000)⟩⟩,
   .regular ⟨.polynomial 16,[223, 2, 206],⟨areaIndex (1,4,7),true,(17589/62500)⟩⟩, .regular ⟨.polynomial 27,[219, 2, 207],⟨areaIndex (2,4,7),true,(28401/100000)⟩⟩,
   .regular ⟨.polynomial 17,[220, 10, 207],⟨areaIndex (2,4,9),true,(37703/100000)⟩⟩, .regular ⟨.polynomial 28,[248, 225, 29, 32, 20],⟨areaIndex (1,2,4),true,(103409/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 225, 232, 226, 201],⟨areaIndex (1,2,3),true,(47147/500000)⟩⟩, .regular ⟨.polynomial 4,[246, 215, 20, 226, 176],⟨areaIndex (0,3,9),true,(140073/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[244, 218, 242, 10, 9],⟨areaIndex (3,4,7),true,(62837/500000)⟩⟩, .regular ⟨.polynomial 29,[250, 229, 245, 3, 207],⟨areaIndex (0,2,4),true,(162269/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(162269/1000000)⟩, ⟨areaIndex (3,4,7),true,(62837/500000)⟩, ⟨areaIndex (0,3,9),true,(140073/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(47147/500000)⟩, ⟨areaIndex (1,2,4),true,(103409/1000000)⟩, ⟨areaIndex (2,4,9),true,(37703/100000)⟩,
   ⟨areaIndex (2,4,7),true,(28401/100000)⟩, ⟨areaIndex (1,4,7),true,(17589/62500)⟩, ⟨areaIndex (0,3,5),true,(18449/50000)⟩,
   ⟨areaIndex (2,7,8),true,(9801/100000)⟩, ⟨areaIndex (1,7,8),true,(1491/15625)⟩, ⟨areaIndex (0,3,8),false,(604327/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[0, 12, 246, 226, 206],⟨areaIndex (0,4,8),true,(48557/500000)⟩⟩, .regular ⟨.polynomial 19,[1, 218, 243, 7, 25],⟨areaIndex (2,4,5),true,(28439/250000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 191, 244, 8, 219],⟨areaIndex (0,2,4),false,(149121/250000)⟩⟩, .regular ⟨.polynomial 20,[10, 215, 17, 217, 16],⟨areaIndex (1,7,8),true,(95429/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 216, 31, 218, 17],⟨areaIndex (2,7,8),true,(9803/100000)⟩⟩, .regular ⟨.polynomial 21,[3, 249, 222, 254, 11, 13, 214],⟨areaIndex (2,5,7),true,(661/3125)⟩⟩,
   .regular ⟨.polynomial 22,[6, 218, 248, 1, 254, 220, 195],⟨areaIndex (0,7,8),true,(859/8000)⟩⟩, .regular ⟨.polynomial 23,[4, 253, 213],⟨areaIndex (0,2,3),false,(772023/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[217, 252, 9],⟨areaIndex (0,4,7),false,(630167/1000000)⟩⟩, .regular ⟨.polynomial 24,[253, 2, 229],⟨areaIndex (0,3,8),true,(2347/8000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 3, 224],⟨areaIndex (0,4,7),true,(297489/1000000)⟩⟩, .regular ⟨.polynomial 26,[242, 7, 225],⟨areaIndex (1,4,7),true,(281429/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(281429/1000000)⟩, ⟨areaIndex (0,4,7),true,(297489/1000000)⟩, ⟨areaIndex (0,3,8),true,(2347/8000)⟩,
   ⟨areaIndex (0,4,7),false,(630167/1000000)⟩, ⟨areaIndex (0,2,3),false,(772023/1000000)⟩, ⟨areaIndex (0,7,8),true,(859/8000)⟩,
   ⟨areaIndex (2,5,7),true,(661/3125)⟩, ⟨areaIndex (2,7,8),true,(9803/100000)⟩, ⟨areaIndex (1,7,8),true,(95429/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(149121/250000)⟩, ⟨areaIndex (2,4,5),true,(28439/250000)⟩, ⟨areaIndex (0,4,8),true,(48557/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[238, 7, 226],⟨areaIndex (2,4,7),true,(28403/100000)⟩⟩, .regular ⟨.polynomial 13,[16],⟨areaIndex (1,2,5),true,(47147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[223, 15, 3, 258, 266, 249],⟨areaIndex (1,3,7),true,(19683/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[224, 16, 4, 259, 15, 221],⟨areaIndex (2,4,7),false,(155377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[225, 28, 15, 6, 263, 245, 21],⟨areaIndex (2,8,9),true,(95583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[223, 18, 4, 35, 265, 25, 259],⟨areaIndex (0,5,7),true,(183147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[224, 19, 5, 36, 4, 252, 251],⟨areaIndex (1,5,7),true,(200809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[3, 233, 14, 245, 249, 20],⟨areaIndex (3,4,8),true,(30663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[225, 233, 3, 246, 269, 229, 22],⟨areaIndex (0,3,8),false,(24173/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[34, 233, 235, 237, 9, 2],⟨areaIndex (1,7,8),true,(1193/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[35, 234, 236, 238, 9, 16],⟨areaIndex (2,7,8),true,(49037/500000)⟩⟩, .regular ⟨.polynomial 15,[267, 5, 244],⟨areaIndex (0,3,5),true,(369147/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(369147/1000000)⟩, ⟨areaIndex (2,7,8),true,(49037/500000)⟩, ⟨areaIndex (1,7,8),true,(1193/12500)⟩,
   ⟨areaIndex (0,3,8),false,(24173/40000)⟩, ⟨areaIndex (3,4,8),true,(30663/250000)⟩, ⟨areaIndex (1,5,7),true,(200809/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(183147/1000000)⟩, ⟨areaIndex (2,8,9),true,(95583/500000)⟩, ⟨areaIndex (2,4,7),false,(155377/250000)⟩,
   ⟨areaIndex (1,3,7),true,(19683/200000)⟩, ⟨areaIndex (1,2,5),true,(47147/500000)⟩, ⟨areaIndex (2,4,7),true,(28403/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[255, 2, 238],⟨areaIndex (1,4,7),true,(1759/6250)⟩⟩, .regular ⟨.polynomial 27,[251, 2, 239],⟨areaIndex (2,4,7),true,(142037/500000)⟩⟩,
   .regular ⟨.polynomial 17,[252, 9, 239],⟨areaIndex (2,4,9),true,(188583/500000)⟩⟩, .regular ⟨.polynomial 28,[280, 257, 27, 30, 19],⟨areaIndex (1,2,4),true,(5171/50000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 257, 264, 258, 233],⟨areaIndex (1,2,3),true,(18859/200000)⟩⟩, .regular ⟨.polynomial 5,[275, 249, 273, 9, 8],⟨areaIndex (3,4,7),true,(5027/40000)⟩⟩,
   .regular ⟨.polynomial 29,[281, 260, 276, 2, 238],⟨areaIndex (0,2,4),true,(162277/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 11, 277, 257, 237],⟨areaIndex (0,4,8),true,(19423/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 249, 274, 6, 23],⟨areaIndex (2,4,5),true,(11377/100000)⟩⟩, .regular ⟨.polynomial 19,[24, 222, 275, 7, 250],⟨areaIndex (0,2,4),false,(29823/50000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 246, 15, 248, 47],⟨areaIndex (1,7,8),true,(47721/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 247, 29, 249, 48],⟨areaIndex (2,7,8),true,(98083/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(98083/1000000)⟩, ⟨areaIndex (1,7,8),true,(47721/500000)⟩, ⟨areaIndex (0,2,4),false,(29823/50000)⟩,
   ⟨areaIndex (2,4,5),true,(11377/100000)⟩, ⟨areaIndex (0,4,8),true,(19423/200000)⟩, ⟨areaIndex (0,2,4),true,(162277/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5027/40000)⟩, ⟨areaIndex (1,2,3),true,(18859/200000)⟩, ⟨areaIndex (1,2,4),true,(5171/50000)⟩,
   ⟨areaIndex (2,4,9),true,(188583/500000)⟩, ⟨areaIndex (2,4,7),true,(142037/500000)⟩, ⟨areaIndex (1,4,7),true,(1759/6250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[3, 280, 253, 285, 10, 12, 245],⟨areaIndex (2,5,7),true,(42321/200000)⟩⟩, .regular ⟨.polynomial 22,[6, 249, 279, 1, 285, 251, 226],⟨areaIndex (0,7,8),true,(107393/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 284, 244],⟨areaIndex (0,2,3),false,(771999/1000000)⟩⟩, .regular ⟨.polynomial 33,[248, 283, 9],⟨areaIndex (0,4,7),false,(315083/500000)⟩⟩,
   .regular ⟨.polynomial 24,[284, 2, 260],⟨areaIndex (0,3,8),true,(293393/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 3, 255],⟨areaIndex (0,4,7),true,(74377/250000)⟩⟩,
   .regular ⟨.polynomial 26,[273, 7, 256],⟨areaIndex (1,4,7),true,(140721/500000)⟩⟩, .regular ⟨.polynomial 32,[269, 7, 257],⟨areaIndex (2,4,7),true,(284083/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15],⟨areaIndex (1,2,5),true,(18859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[254, 15, 3, 289, 294, 275],⟨areaIndex (2,3,7),true,(11009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[255, 16, 4, 290, 15, 252],⟨areaIndex (2,4,7),false,(310753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[256, 27, 15, 6, 294, 276, 20],⟨areaIndex (2,8,9),true,(191219/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(191219/1000000)⟩, ⟨areaIndex (2,4,7),false,(310753/500000)⟩, ⟨areaIndex (2,3,7),true,(11009/100000)⟩,
   ⟨areaIndex (1,2,5),true,(18859/200000)⟩, ⟨areaIndex (2,4,7),true,(284083/1000000)⟩, ⟨areaIndex (1,4,7),true,(140721/500000)⟩,
   ⟨areaIndex (0,4,7),true,(74377/250000)⟩, ⟨areaIndex (0,3,8),true,(293393/1000000)⟩, ⟨areaIndex (0,4,7),false,(315083/500000)⟩,
   ⟨areaIndex (0,2,3),false,(771999/1000000)⟩, ⟨areaIndex (0,7,8),true,(107393/1000000)⟩, ⟨areaIndex (2,5,7),true,(42321/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[254, 18, 4, 2, 296, 24, 290],⟨areaIndex (0,5,7),true,(91609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[255, 19, 5, 3, 4, 283, 282],⟨areaIndex (1,5,7),true,(200829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[256, 20, 6, 4, 239, 254],⟨areaIndex (4,5,7),false,(117477/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[4, 265, 15, 277, 281, 21],⟨areaIndex (3,4,8),true,(122653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[1, 264, 266, 268, 9, 2],⟨areaIndex (1,7,8),true,(47723/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[2, 265, 267, 269, 9, 16],⟨areaIndex (2,7,8),true,(49051/500000)⟩⟩,
   .regular ⟨.polynomial 15,[298, 5, 275],⟨areaIndex (0,3,5),true,(184609/500000)⟩⟩, .regular ⟨.polynomial 16,[286, 2, 269],⟨areaIndex (1,4,7),true,(140723/500000)⟩⟩,
   .regular ⟨.polynomial 27,[282, 2, 270],⟨areaIndex (2,4,7),true,(142051/500000)⟩⟩, .regular ⟨.polynomial 17,[283, 9, 270],⟨areaIndex (2,4,9),true,(377219/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[311, 288, 27, 29, 19],⟨areaIndex (1,2,4),true,(1616/15625)⟩⟩, .regular ⟨.polynomial 3,[0, 288, 295, 289, 264],⟨areaIndex (1,2,3),true,(11787/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(11787/125000)⟩, ⟨areaIndex (1,2,4),true,(1616/15625)⟩, ⟨areaIndex (2,4,9),true,(377219/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(142051/500000)⟩, ⟨areaIndex (1,4,7),true,(140723/500000)⟩, ⟨areaIndex (0,3,5),true,(184609/500000)⟩,
   ⟨areaIndex (2,7,8),true,(49051/500000)⟩, ⟨areaIndex (1,7,8),true,(47723/500000)⟩, ⟨areaIndex (3,4,8),true,(122653/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(117477/250000)⟩, ⟨areaIndex (1,5,7),true,(200829/1000000)⟩, ⟨areaIndex (0,5,7),true,(91609/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[311, 290, 306, 1, 268],⟨areaIndex (0,2,4),true,(4057/25000)⟩⟩, .regular ⟨.polynomial 18,[0, 9, 307, 287, 267],⟨areaIndex (0,4,8),true,(24279/250000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 279, 304, 5, 22],⟨areaIndex (2,4,5),true,(4551/40000)⟩⟩, .regular ⟨.polynomial 19,[23, 252, 305, 6, 280],⟨areaIndex (0,2,4),false,(11929/20000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 276, 14, 278, 13],⟨areaIndex (1,7,8),true,(95447/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 277, 28, 279, 14],⟨areaIndex (2,7,8),true,(19621/200000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 310, 283, 315, 9, 11, 275],⟨areaIndex (2,5,7),true,(211641/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 279, 309, 1, 315, 281, 256],⟨areaIndex (0,7,8),true,(107401/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 314, 274],⟨areaIndex (0,2,3),false,(771989/1000000)⟩⟩, .regular ⟨.polynomial 24,[313, 1, 289],⟨areaIndex (0,3,8),true,(293401/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 2, 284],⟨areaIndex (0,4,7),true,(297517/1000000)⟩⟩, .regular ⟨.polynomial 26,[302, 6, 285],⟨areaIndex (1,4,7),true,(281447/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(281447/1000000)⟩, ⟨areaIndex (0,4,7),true,(297517/1000000)⟩, ⟨areaIndex (0,3,8),true,(293401/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(771989/1000000)⟩, ⟨areaIndex (0,7,8),true,(107401/1000000)⟩, ⟨areaIndex (2,5,7),true,(211641/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(19621/200000)⟩, ⟨areaIndex (1,7,8),true,(95447/1000000)⟩, ⟨areaIndex (0,2,4),false,(11929/20000)⟩,
   ⟨areaIndex (2,4,5),true,(4551/40000)⟩, ⟨areaIndex (0,4,8),true,(24279/250000)⟩, ⟨areaIndex (0,2,4),true,(4057/25000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[298, 6, 286],⟨areaIndex (2,4,7),true,(56821/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[282, 43, 2, 317, 326, 13, 14],⟨areaIndex (1,2,7),true,(23649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[283, 22, 12, 4, 327, 14, 15],⟨areaIndex (1,2,8),true,(96751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[284, 23, 13, 5, 322, 304, 17],⟨areaIndex (2,8,9),true,(4781/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[284, 46, 4, 61, 312, 305, 18],⟨areaIndex (2,7,9),true,(124277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[283, 47, 4, 31, 325, 22, 319],⟨areaIndex (0,5,7),true,(11453/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[27, 290, 292, 294, 5, 11],⟨areaIndex (2,7,8),true,(98113/1000000)⟩⟩, .regular ⟨.polynomial 15,[323, 1, 300],⟨areaIndex (0,3,5),true,(11539/31250)⟩⟩,
   .regular ⟨.polynomial 34,[34, 1, 300],⟨areaIndex (2,3,8),true,(301203/1000000)⟩⟩, .regular ⟨.polynomial 27,[307, 2, 295],⟨areaIndex (2,4,7),true,(284113/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[308, 6, 295],⟨areaIndex (2,4,9),true,(9431/25000)⟩⟩, .regular ⟨.polynomial 28,[336, 313, 22, 23, 14],⟨areaIndex (1,2,4),true,(51713/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(51713/500000)⟩, ⟨areaIndex (2,4,9),true,(9431/25000)⟩, ⟨areaIndex (2,4,7),true,(284113/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(301203/1000000)⟩, ⟨areaIndex (0,3,5),true,(11539/31250)⟩, ⟨areaIndex (2,7,8),true,(98113/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(11453/62500)⟩, ⟨areaIndex (2,7,9),true,(124277/1000000)⟩, ⟨areaIndex (2,8,9),true,(4781/25000)⟩,
   ⟨areaIndex (1,2,8),true,(96751/1000000)⟩, ⟨areaIndex (1,2,7),true,(23649/250000)⟩, ⟨areaIndex (2,4,7),true,(56821/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[333, 302, 14, 313, 263],⟨areaIndex (0,3,9),true,(140083/1000000)⟩⟩, .regular ⟨.polynomial 29,[336, 315, 331, 1, 293],⟨areaIndex (0,2,4),true,(81141/500000)⟩⟩,
   .regular ⟨.polynomial 19,[46, 275, 328, 4, 303],⟨areaIndex (0,2,4),false,(298223/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 299, 20, 301, 36],⟨areaIndex (2,7,8),true,(19623/200000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 5, 306, 2, 3, 314, 294],⟨areaIndex (0,8,9),true,(9717/50000)⟩⟩, .regular ⟨.polynomial 36,[341, 315, 335, 14, 340, 8, 297],⟨areaIndex (0,2,8),true,(63199/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 302, 332, 2, 338, 304, 279],⟨areaIndex (0,7,8),true,(26851/250000)⟩⟩, .regular ⟨.polynomial 37,[340, 301, 21, 14, 1, 310, 270],⟨areaIndex (0,7,9),true,(13327/125000)⟩⟩,
   .regular ⟨.polynomial 24,[336, 1, 312],⟨areaIndex (0,3,8),true,(73351/250000)⟩⟩, .regular ⟨.polynomial 25,[31, 2, 307],⟨areaIndex (0,4,7),true,(3719/12500)⟩⟩,
   .regular ⟨.polynomial 38,[48, 6, 314],⟨areaIndex (2,3,8),true,(60241/200000)⟩⟩, .regular ⟨.polynomial 32,[321, 7, 309],⟨areaIndex (2,4,7),true,(56823/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(56823/200000)⟩, ⟨areaIndex (2,3,8),true,(60241/200000)⟩, ⟨areaIndex (0,4,7),true,(3719/12500)⟩,
   ⟨areaIndex (0,3,8),true,(73351/250000)⟩, ⟨areaIndex (0,7,9),true,(13327/125000)⟩, ⟨areaIndex (0,7,8),true,(26851/250000)⟩,
   ⟨areaIndex (0,2,8),true,(63199/500000)⟩, ⟨areaIndex (0,8,9),true,(9717/50000)⟩, ⟨areaIndex (2,7,8),true,(19623/200000)⟩,
   ⟨areaIndex (0,2,4),false,(298223/500000)⟩, ⟨areaIndex (0,2,4),true,(81141/500000)⟩, ⟨areaIndex (0,3,9),true,(140083/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[302, 44, 322, 1, 344, 16, 338],⟨areaIndex (0,5,8),true,(24509/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24509/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),false,(298223/500000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(11539/31250)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(73351/250000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(3719/12500)⟩,
   ⟨areaIndex (0,5,8),true,(24509/200000)⟩, ⟨areaIndex (0,7,9),true,(13327/125000)⟩, ⟨areaIndex (0,8,9),true,(9717/50000)⟩,
   ⟨areaIndex (1,2,7),true,(23649/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(56823/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(5027/40000)⟩, ⟨areaIndex (3,4,8),true,(122653/1000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmmStage0
