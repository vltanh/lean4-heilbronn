module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73253/250000)), ((21139/200000),(70523/125000)), ((26443/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((420449/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((242433/1000000),(140959/200000)), ((284647/1000000),(771243/1000000)), ((76939/200000),(907/1000)), ((32047/62500),(907/1000)), ((71/100),(1)), ((119863/1000000),(582253/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(189016630367/250000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(72773021899/125000000000)⟩,
   ⟨areaIndex (2,3,4),false,(864787451/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,4),false,(71367387331/125000000000)⟩, ⟨areaIndex (0,1,3),false,(19981693931/31250000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(7660631343/31250000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (189016630367/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72773021899/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864787451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (71367387331/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (19981693931/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7660631343/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,5,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 7 2 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .six 0 7 1 3 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 42, 19],⟨areaIndex (0,4,8),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 20],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 37, 39, 38, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 22, 45, 39, 9],⟨areaIndex (1,3,8),true,(244667/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 23, 46, 34, 10],⟨areaIndex (2,3,8),true,(741/6250)⟩⟩, .regular ⟨.polynomial 5,[50, 23, 49, 34, 8],⟨areaIndex (0,3,9),true,(153721/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 24, 42, 35, 9],⟨areaIndex (1,3,9),true,(107277/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 28, 48, 43, 13],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 27, 52, 41, 13],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 20, 48, 28, 8],⟨areaIndex (3,8,9),true,(27207/250000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 26, 42, 29, 8],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[17, 2, 30],⟨areaIndex (0,3,8),false,(26417/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(26417/50000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (3,8,9),true,(27207/250000)⟩,
   ⟨areaIndex (0,4,8),true,(227501/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (1,3,9),true,(107277/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(153721/1000000)⟩, ⟨areaIndex (2,3,8),true,(741/6250)⟩, ⟨areaIndex (1,3,8),true,(244667/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (0,4,8),false,(476841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 8, 31],⟨areaIndex (1,4,8),false,(278319/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 39, 32],⟨areaIndex (2,3,4),true,(3807/12500)⟩⟩,
   .regular ⟨.polynomial 14,[33, 30, 3],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 15,[34, 5, 26],⟨areaIndex (3,4,9),true,(73707/250000)⟩⟩,
   .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [62, 3] ⟨areaIndex (0,1,4),true,(127189/1000000)⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(8693/12500)⟩⟩,
   .regular ⟨.polynomial 19,[48],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[27, 40, 12, 63, 29, 28],⟨areaIndex (0,1,8),false,(546853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[28, 41, 13, 64, 5, 27],⟨areaIndex (1,4,8),false,(244223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[29, 42, 14, 65, 68, 9],⟨areaIndex (2,3,8),true,(126961/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(126961/1000000)⟩, ⟨areaIndex (1,4,8),false,(244223/500000)⟩, ⟨areaIndex (0,1,8),false,(546853/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(8693/12500)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (0,1,4),true,(127189/1000000)⟩, ⟨areaIndex (3,4,9),true,(73707/250000)⟩,
   ⟨areaIndex (3,4,5),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(3807/12500)⟩, ⟨areaIndex (1,4,8),false,(278319/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[30, 43, 15, 66, 18, 8],⟨areaIndex (3,8,9),true,(113747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[13, 39, 65, 68, 66, 10, 14],⟨areaIndex (4,5,7),true,(127977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[31, 45, 59, 22, 75, 32],⟨areaIndex (0,3,8),false,(480033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[32, 46, 60, 23, 10, 71],⟨areaIndex (0,4,8),true,(28717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[33, 47, 61, 24, 20, 13],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 42, 60, 63, 26, 15, 5],⟨areaIndex (2,3,7),true,(72407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[9, 49, 56, 6, 11, 10],⟨areaIndex (2,5,8),false,(619083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 5, 56, 58, 60, 15, 46],⟨areaIndex (3,7,9),true,(144863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 42, 55, 57, 82, 79, 78],⟨areaIndex (0,1,7),true,(120941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[35, 4, 49, 52, 14, 13],⟨areaIndex (2,5,8),false,(298709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 45, 9, 53, 4, 61, 56],⟨areaIndex (2,7,8),true,(99943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[35, 44, 47, 9, 73, 17, 72],⟨areaIndex (1,2,7),true,(23377/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23377/200000)⟩, ⟨areaIndex (2,7,8),true,(99943/1000000)⟩, ⟨areaIndex (2,5,8),false,(298709/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120941/1000000)⟩, ⟨areaIndex (3,7,9),true,(144863/1000000)⟩, ⟨areaIndex (2,5,8),false,(619083/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(72407/500000)⟩, ⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (0,4,8),true,(28717/125000)⟩,
   ⟨areaIndex (0,3,8),false,(480033/1000000)⟩, ⟨areaIndex (4,5,7),true,(127977/1000000)⟩, ⟨areaIndex (3,8,9),true,(113747/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[3, 76, 67],⟨areaIndex (0,1,8),true,(306941/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 71, 64],⟨areaIndex (1,2,4),true,(60577/200000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 64, 57],⟨areaIndex (2,3,4),true,(312961/1000000)⟩⟩, .regular ⟨.polynomial 23,[66, 64, 13],⟨areaIndex (2,4,5),true,(313977/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[59, 56, 11],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩, .regular ⟨.polynomial 25,[60, 16, 52],⟨areaIndex (3,4,9),true,(299747/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[59, 10, 51],⟨areaIndex (3,5,9),true,(330863/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 36, 80, 79, 47],⟨areaIndex (1,2,3),true,(54251/500000)⟩⟩,
   .regular ⟨.polynomial 4,[89, 63, 86, 5, 50],⟨areaIndex (2,3,8),true,(129723/1000000)⟩⟩, .regular ⟨.polynomial 5,[90, 3, 89, 74, 24],⟨areaIndex (0,3,9),true,(191431/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[88, 4, 0, 65, 52],⟨areaIndex (3,8,9),true,(23899/200000)⟩⟩, .regular ⟨.polynomial 6,[3, 5, 83, 76, 26],⟨areaIndex (1,3,9),true,(1077/8000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(1077/8000)⟩, ⟨areaIndex (3,8,9),true,(23899/200000)⟩, ⟨areaIndex (0,3,9),true,(191431/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(129723/1000000)⟩, ⟨areaIndex (1,2,3),true,(54251/500000)⟩, ⟨areaIndex (3,5,9),true,(330863/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(299747/1000000)⟩, ⟨areaIndex (3,4,5),true,(286543/1000000)⟩, ⟨areaIndex (2,4,5),true,(313977/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(312961/1000000)⟩, ⟨areaIndex (1,2,4),true,(60577/200000)⟩, ⟨areaIndex (0,1,8),true,(306941/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[31, 7, 89, 84, 54],⟨areaIndex (1,4,5),true,(11897/100000)⟩⟩, .regular ⟨.polynomial 28,[0, 68, 82, 8, 54],⟨areaIndex (4,5,8),true,(20353/200000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 77, 74, 70, 79, 24, 31],⟨areaIndex (4,7,9),true,(48009/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 77, 70],⟨areaIndex (2,3,4),true,(315723/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 68, 2],⟨areaIndex (3,4,5),true,(57553/200000)⟩⟩, .regular ⟨.polynomial 15,[72, 6, 64],⟨areaIndex (3,4,9),true,(61099/200000)⟩⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [17, 27] ⟨areaIndex (0,1,3),true,(162911/1000000)⟩, .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 32] ⟨areaIndex (0,1,4),true,(160387/1000000)⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (1,2,5),true,(54251/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(142447/200000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(684277/1000000)⟩⟩, .regular ⟨.polynomial 19,[19],⟨areaIndex (2,3,4),false,(686023/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(686023/1000000)⟩, ⟨areaIndex (2,4,5),false,(684277/1000000)⟩, ⟨areaIndex (2,3,5),false,(142447/200000)⟩,
   ⟨areaIndex (1,2,5),true,(54251/500000)⟩, ⟨areaIndex (0,1,4),true,(160387/1000000)⟩, ⟨areaIndex (0,1,3),true,(162911/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(61099/200000)⟩, ⟨areaIndex (3,4,5),true,(57553/200000)⟩, ⟨areaIndex (2,3,4),true,(315723/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(48009/500000)⟩, ⟨areaIndex (4,5,8),true,(20353/200000)⟩, ⟨areaIndex (1,4,5),true,(11897/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[38, 91, 100, 27, 104, 96, 79],⟨areaIndex (3,4,7),true,(37177/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[67, 80, 33, 103, 6, 97],⟨areaIndex (1,3,8),true,(49191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[68, 81, 34, 104, 6, 67],⟨areaIndex (1,4,8),false,(484809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[69, 82, 35, 105, 108, 11],⟨areaIndex (2,3,8),true,(13063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[70, 83, 36, 106, 18, 10],⟨areaIndex (3,8,9),true,(15173/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[38, 79, 105, 108, 106, 12, 15],⟨areaIndex (4,5,7),true,(132431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[71, 85, 99, 4, 11, 72],⟨areaIndex (0,3,8),false,(478811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[72, 86, 100, 5, 11, 111],⟨areaIndex (0,4,8),true,(58297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[73, 87, 101, 6, 19, 15],⟨areaIndex (4,5,8),true,(102147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 82, 100, 103, 25, 17, 5],⟨areaIndex (2,3,7),true,(152497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[7, 83, 101, 104, 22, 16, 5],⟨areaIndex (3,7,9),true,(159241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[37, 81, 36, 96, 121, 118, 34],⟨areaIndex (0,1,7),true,(3947/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(3947/31250)⟩, ⟨areaIndex (3,7,9),true,(159241/1000000)⟩, ⟨areaIndex (2,3,7),true,(152497/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102147/1000000)⟩, ⟨areaIndex (0,4,8),true,(58297/250000)⟩, ⟨areaIndex (0,3,8),false,(478811/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(132431/1000000)⟩, ⟨areaIndex (3,8,9),true,(15173/125000)⟩, ⟨areaIndex (2,3,8),true,(13063/100000)⟩,
   ⟨areaIndex (1,4,8),false,(484809/1000000)⟩, ⟨areaIndex (1,3,8),true,(49191/200000)⟩, ⟨areaIndex (3,4,7),true,(37177/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[74, 3, 88, 91, 14, 13],⟨areaIndex (2,5,8),false,(118799/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[74, 84, 8, 92, 3, 100, 95],⟨areaIndex (2,7,8),true,(25243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[74, 83, 23, 8, 36, 17, 111],⟨areaIndex (1,2,7),true,(24157/200000)⟩⟩, .regular ⟨.polynomial 20,[3, 115, 106],⟨areaIndex (0,1,8),true,(19519/62500)⟩⟩,
   .regular ⟨.polynomial 21,[1, 110, 103],⟨areaIndex (1,2,4),true,(61357/200000)⟩⟩, .regular ⟨.polynomial 22,[13, 103, 96],⟨areaIndex (2,3,4),true,(31663/100000)⟩⟩,
   .regular ⟨.polynomial 23,[105, 103, 12],⟨areaIndex (2,4,5),true,(318431/1000000)⟩⟩, .regular ⟨.polynomial 24,[98, 95, 10],⟨areaIndex (3,4,5),true,(288147/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[99, 15, 91],⟨areaIndex (3,4,9),true,(38423/125000)⟩⟩, .regular ⟨.polynomial 26,[98, 10, 90],⟨areaIndex (3,5,9),true,(345241/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 34, 119, 118, 86],⟨areaIndex (1,2,3),true,(7397/62500)⟩⟩, .regular ⟨.polynomial 4,[128, 102, 125, 5, 89],⟨areaIndex (2,3,8),true,(8183/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(8183/62500)⟩, ⟨areaIndex (1,2,3),true,(7397/62500)⟩, ⟨areaIndex (3,5,9),true,(345241/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(38423/125000)⟩, ⟨areaIndex (3,4,5),true,(288147/1000000)⟩, ⟨areaIndex (2,4,5),true,(318431/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(31663/100000)⟩, ⟨areaIndex (1,2,4),true,(61357/200000)⟩, ⟨areaIndex (0,1,8),true,(19519/62500)⟩,
   ⟨areaIndex (1,2,7),true,(24157/200000)⟩, ⟨areaIndex (2,7,8),true,(25243/250000)⟩, ⟨areaIndex (2,5,8),false,(118799/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[129, 3, 128, 113, 24],⟨areaIndex (0,3,9),true,(2549/12500)⟩⟩, .regular ⟨.polynomial 27,[127, 4, 0, 104, 91],⟨areaIndex (3,8,9),true,(123373/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 122, 115, 26],⟨areaIndex (1,3,9),true,(14711/100000)⟩⟩, .regular ⟨.polynomial 7,[31, 7, 128, 123, 93],⟨areaIndex (1,4,5),true,(1631/12500)⟩⟩,
   .regular ⟨.polynomial 28,[0, 107, 121, 8, 93],⟨areaIndex (4,5,8),true,(103463/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 116, 113, 28, 118, 23, 31],⟨areaIndex (4,7,9),true,(101207/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 116, 109],⟨areaIndex (2,3,4),true,(4952/15625)⟩⟩, .regular ⟨.polynomial 14,[110, 107, 2],⟨areaIndex (3,4,5),true,(289463/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[111, 6, 103],⟨areaIndex (3,4,9),true,(309373/1000000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [17, 26] ⟨areaIndex (0,1,3),true,(166131/1000000)⟩,
   .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 31] ⟨areaIndex (0,1,4),true,(1643/10000)⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (1,2,5),true,(7397/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(7397/62500)⟩, ⟨areaIndex (0,1,4),true,(1643/10000)⟩, ⟨areaIndex (0,1,3),true,(166131/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(309373/1000000)⟩, ⟨areaIndex (3,4,5),true,(289463/1000000)⟩, ⟨areaIndex (2,3,4),true,(4952/15625)⟩,
   ⟨areaIndex (4,7,9),true,(101207/1000000)⟩, ⟨areaIndex (4,5,8),true,(103463/1000000)⟩, ⟨areaIndex (1,4,5),true,(1631/12500)⟩,
   ⟨areaIndex (1,3,9),true,(14711/100000)⟩, ⟨areaIndex (3,8,9),true,(123373/1000000)⟩, ⟨areaIndex (0,3,9),true,(2549/12500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(710537/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(10673/15625)⟩⟩,
   .regular ⟨.polynomial 19,[19],⟨areaIndex (2,3,4),false,(681569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[105, 118, 31, 141, 5, 135],⟨areaIndex (1,3,8),true,(246307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[106, 119, 32, 142, 5, 105],⟨areaIndex (1,4,8),false,(24219/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[107, 120, 33, 143, 146, 10],⟨areaIndex (2,3,8),true,(65513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[108, 121, 34, 144, 17, 9],⟨areaIndex (3,8,9),true,(124027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[36, 117, 143, 146, 144, 11, 14],⟨areaIndex (4,5,7),true,(133191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[109, 123, 137, 4, 10, 110],⟨areaIndex (0,3,8),false,(119619/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[110, 124, 138, 5, 10, 149],⟨areaIndex (0,4,8),true,(46719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[111, 125, 139, 6, 18, 14],⟨areaIndex (4,5,8),true,(103873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 120, 138, 141, 24, 16, 5],⟨areaIndex (2,3,7),true,(158911/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(158911/1000000)⟩, ⟨areaIndex (4,5,8),true,(103873/1000000)⟩, ⟨areaIndex (0,4,8),true,(46719/200000)⟩,
   ⟨areaIndex (0,3,8),false,(119619/250000)⟩, ⟨areaIndex (4,5,7),true,(133191/1000000)⟩, ⟨areaIndex (3,8,9),true,(124027/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(65513/500000)⟩, ⟨areaIndex (1,4,8),false,(24219/50000)⟩, ⟨areaIndex (1,3,8),true,(246307/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(681569/1000000)⟩, ⟨areaIndex (2,4,5),false,(10673/15625)⟩, ⟨areaIndex (2,3,5),false,(710537/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[7, 121, 139, 142, 21, 15, 5],⟨areaIndex (3,7,9),true,(41011/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[36, 119, 35, 134, 159, 156, 33],⟨areaIndex (0,1,7),true,(25467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[112, 3, 126, 129, 13, 12],⟨areaIndex (2,5,8),false,(592647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[112, 122, 8, 130, 3, 138, 133],⟨areaIndex (2,7,8),true,(12729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[112, 121, 22, 8, 35, 16, 149],⟨areaIndex (1,2,7),true,(12269/100000)⟩⟩, .regular ⟨.polynomial 20,[3, 153, 144],⟨areaIndex (0,1,8),true,(62667/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 148, 141],⟨areaIndex (1,2,4),true,(30869/100000)⟩⟩, .regular ⟨.polynomial 22,[13, 141, 134],⟨areaIndex (2,3,4),true,(158513/500000)⟩⟩,
   .regular ⟨.polynomial 23,[143, 141, 12],⟨areaIndex (2,4,5),true,(319191/1000000)⟩⟩, .regular ⟨.polynomial 24,[136, 133, 10],⟨areaIndex (3,4,5),true,(289873/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 15, 129],⟨areaIndex (3,4,9),true,(310027/1000000)⟩⟩, .regular ⟨.polynomial 26,[136, 10, 128],⟨areaIndex (3,5,9),true,(87511/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(87511/250000)⟩, ⟨areaIndex (3,4,9),true,(310027/1000000)⟩, ⟨areaIndex (3,4,5),true,(289873/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(319191/1000000)⟩, ⟨areaIndex (2,3,4),true,(158513/500000)⟩, ⟨areaIndex (1,2,4),true,(30869/100000)⟩,
   ⟨areaIndex (0,1,8),true,(62667/200000)⟩, ⟨areaIndex (1,2,7),true,(12269/100000)⟩, ⟨areaIndex (2,7,8),true,(12729/125000)⟩,
   ⟨areaIndex (2,5,8),false,(592647/1000000)⟩, ⟨areaIndex (0,1,7),true,(25467/200000)⟩, ⟨areaIndex (3,7,9),true,(41011/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[5, 33, 157, 156, 124],⟨areaIndex (1,2,3),true,(30737/250000)⟩⟩, .regular ⟨.polynomial 4,[166, 140, 163, 5, 127],⟨areaIndex (2,3,8),true,(131059/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[167, 3, 166, 151, 23],⟨areaIndex (0,3,9),true,(206203/1000000)⟩⟩, .regular ⟨.polynomial 27,[165, 4, 0, 142, 129],⟨areaIndex (3,8,9),true,(31123/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 160, 153, 25],⟨areaIndex (1,3,9),true,(150621/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 7, 166, 161, 131],⟨areaIndex (1,4,5),true,(66071/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 145, 159, 8, 131],⟨areaIndex (4,5,8),true,(52087/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 154, 151, 66, 156, 23, 30],⟨areaIndex (4,7,9),true,(102177/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 154, 147],⟨areaIndex (2,3,4),true,(317059/1000000)⟩⟩, .regular ⟨.polynomial 14,[148, 145, 2],⟨areaIndex (3,4,5),true,(145087/500000)⟩⟩,
   .regular ⟨.polynomial 15,[149, 6, 141],⟨areaIndex (3,4,9),true,(77623/250000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [17, 26] ⟨areaIndex (0,1,3),true,(83391/500000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(83391/500000)⟩, ⟨areaIndex (3,4,9),true,(77623/250000)⟩, ⟨areaIndex (3,4,5),true,(145087/500000)⟩,
   ⟨areaIndex (2,3,4),true,(317059/1000000)⟩, ⟨areaIndex (4,7,9),true,(102177/1000000)⟩, ⟨areaIndex (4,5,8),true,(52087/500000)⟩,
   ⟨areaIndex (1,4,5),true,(66071/500000)⟩, ⟨areaIndex (1,3,9),true,(150621/1000000)⟩, ⟨areaIndex (3,8,9),true,(31123/250000)⟩,
   ⟨areaIndex (0,3,9),true,(206203/1000000)⟩, ⟨areaIndex (2,3,8),true,(131059/1000000)⟩, ⟨areaIndex (1,2,3),true,(30737/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 31] ⟨areaIndex (0,1,4),true,(82487/500000)⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (1,2,5),true,(30737/250000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(354913/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(682941/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19],⟨areaIndex (2,3,4),false,(680809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[143, 156, 31, 179, 5, 173],⟨areaIndex (1,3,8),true,(246379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[144, 157, 32, 180, 5, 143],⟨areaIndex (1,4,8),false,(242153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[145, 158, 33, 181, 184, 10],⟨areaIndex (2,3,8),true,(131069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[146, 159, 34, 182, 17, 9],⟨areaIndex (3,8,9),true,(24929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[36, 155, 181, 184, 182, 11, 14],⟨areaIndex (4,5,7),true,(26699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[147, 161, 175, 4, 10, 148],⟨areaIndex (0,3,8),false,(478409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[148, 162, 176, 5, 10, 187],⟨areaIndex (0,4,8),true,(46733/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(46733/200000)⟩, ⟨areaIndex (0,3,8),false,(478409/1000000)⟩, ⟨areaIndex (4,5,7),true,(26699/200000)⟩,
   ⟨areaIndex (3,8,9),true,(24929/200000)⟩, ⟨areaIndex (2,3,8),true,(131069/1000000)⟩, ⟨areaIndex (1,4,8),false,(242153/500000)⟩,
   ⟨areaIndex (1,3,8),true,(246379/1000000)⟩, ⟨areaIndex (2,3,4),false,(680809/1000000)⟩, ⟨areaIndex (2,4,5),false,(682941/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(354913/500000)⟩, ⟨areaIndex (1,2,5),true,(30737/250000)⟩, ⟨areaIndex (0,1,4),true,(82487/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[149, 163, 177, 6, 18, 14],⟨areaIndex (4,5,8),true,(26067/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 158, 176, 179, 24, 16, 5],⟨areaIndex (2,3,7),true,(80891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 156, 34, 171, 196, 193, 32],⟨areaIndex (0,1,7),true,(5103/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[149, 2, 163, 166, 12, 11],⟨areaIndex (2,5,8),false,(296071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[149, 159, 7, 167, 2, 175, 170],⟨areaIndex (2,7,8),true,(102217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[149, 158, 21, 7, 34, 15, 186],⟨areaIndex (1,2,7),true,(61789/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 190, 181],⟨areaIndex (0,1,8),true,(12543/40000)⟩⟩, .regular ⟨.polynomial 21,[1, 185, 178],⟨areaIndex (1,2,4),true,(154789/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 178, 171],⟨areaIndex (2,3,4),true,(317069/1000000)⟩⟩, .regular ⟨.polynomial 23,[180, 178, 11],⟨areaIndex (2,4,5),true,(63899/200000)⟩⟩,
   .regular ⟨.polynomial 24,[173, 170, 9],⟨areaIndex (3,4,5),true,(72567/250000)⟩⟩, .regular ⟨.polynomial 25,[174, 14, 166],⟨areaIndex (3,4,9),true,(62129/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(62129/200000)⟩, ⟨areaIndex (3,4,5),true,(72567/250000)⟩, ⟨areaIndex (2,4,5),true,(63899/200000)⟩,
   ⟨areaIndex (2,3,4),true,(317069/1000000)⟩, ⟨areaIndex (1,2,4),true,(154789/500000)⟩, ⟨areaIndex (0,1,8),true,(12543/40000)⟩,
   ⟨areaIndex (1,2,7),true,(61789/500000)⟩, ⟨areaIndex (2,7,8),true,(102217/1000000)⟩, ⟨areaIndex (2,5,8),false,(296071/500000)⟩,
   ⟨areaIndex (0,1,7),true,(5103/40000)⟩, ⟨areaIndex (2,3,7),true,(80891/500000)⟩, ⟨areaIndex (4,5,8),true,(26067/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[4, 31, 193, 192, 160],⟨areaIndex (1,2,3),true,(124309/1000000)⟩⟩, .regular ⟨.polynomial 4,[202, 176, 199, 4, 163],⟨areaIndex (2,3,8),true,(131073/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[203, 2, 202, 187, 21],⟨areaIndex (0,3,9),true,(3229/15625)⟩⟩, .regular ⟨.polynomial 27,[201, 3, 0, 178, 165],⟨areaIndex (3,8,9),true,(24949/200000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 4, 196, 189, 23],⟨areaIndex (1,3,9),true,(75761/500000)⟩⟩, .regular ⟨.polynomial 7,[28, 6, 202, 197, 167],⟨areaIndex (1,4,5),true,(132449/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 181, 195, 7, 167],⟨areaIndex (4,5,8),true,(104329/1000000)⟩⟩, .regular ⟨.polynomial 31,[199, 203, 182, 16, 196, 206, 161],⟨areaIndex (0,4,7),true,(48991/250000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 190, 183],⟨areaIndex (2,3,4),true,(317073/1000000)⟩⟩, .regular ⟨.polynomial 14,[184, 181, 2],⟨areaIndex (3,4,5),true,(290329/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[185, 6, 177],⟨areaIndex (3,4,9),true,(62149/200000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [16, 24] ⟨areaIndex (0,1,3),true,(16693/100000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(16693/100000)⟩, ⟨areaIndex (3,4,9),true,(62149/200000)⟩, ⟨areaIndex (3,4,5),true,(290329/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(317073/1000000)⟩, ⟨areaIndex (0,4,7),true,(48991/250000)⟩, ⟨areaIndex (4,5,8),true,(104329/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(132449/1000000)⟩, ⟨areaIndex (1,3,9),true,(75761/500000)⟩, ⟨areaIndex (3,8,9),true,(24949/200000)⟩,
   ⟨areaIndex (0,3,9),true,(3229/15625)⟩, ⟨areaIndex (2,3,8),true,(131073/1000000)⟩, ⟨areaIndex (1,2,3),true,(124309/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 29] ⟨areaIndex (0,1,4),true,(165123/1000000)⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,5),false,(709671/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(682927/1000000)⟩⟩, .regular ⟨.polynomial 19,[17],⟨areaIndex (2,3,4),false,(136101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[178, 111, 8, 215, 222, 15, 20],⟨areaIndex (1,2,7),true,(30989/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[179, 192, 29, 215, 5, 209],⟨areaIndex (1,3,8),true,(49279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[180, 193, 30, 216, 5, 179],⟨areaIndex (1,4,8),false,(48429/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[181, 194, 31, 217, 220, 10],⟨areaIndex (2,3,8),true,(65537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[182, 195, 32, 218, 17, 9],⟨areaIndex (3,8,9),true,(62389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[34, 191, 217, 220, 218, 11, 14],⟨areaIndex (4,5,7),true,(133561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[183, 197, 211, 4, 10, 184],⟨areaIndex (0,3,8),false,(478393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[184, 198, 212, 5, 10, 223],⟨areaIndex (0,4,8),true,(233681/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(233681/1000000)⟩, ⟨areaIndex (0,3,8),false,(478393/1000000)⟩, ⟨areaIndex (4,5,7),true,(133561/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(62389/500000)⟩, ⟨areaIndex (2,3,8),true,(65537/500000)⟩, ⟨areaIndex (1,4,8),false,(48429/100000)⟩,
   ⟨areaIndex (1,3,8),true,(49279/200000)⟩, ⟨areaIndex (1,2,7),true,(30989/250000)⟩, ⟨areaIndex (2,3,4),false,(136101/200000)⟩,
   ⟨areaIndex (2,4,5),false,(682927/1000000)⟩, ⟨areaIndex (2,3,5),false,(709671/1000000)⟩, ⟨areaIndex (0,1,4),true,(165123/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[185, 199, 213, 6, 18, 14],⟨areaIndex (4,5,8),true,(26087/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 194, 212, 215, 24, 16, 5],⟨areaIndex (2,3,7),true,(1301/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[34, 192, 33, 207, 232, 229, 31],⟨areaIndex (0,1,7),true,(63821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[185, 2, 199, 202, 13, 12],⟨areaIndex (2,5,8),false,(296017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[185, 195, 7, 203, 2, 211, 206],⟨areaIndex (2,7,8),true,(10233/100000)⟩⟩, .regular ⟨.polynomial 20,[2, 225, 216],⟨areaIndex (0,1,8),true,(156821/500000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 220, 213],⟨areaIndex (1,2,4),true,(77489/250000)⟩⟩, .regular ⟨.polynomial 22,[11, 213, 206],⟨areaIndex (2,3,4),true,(158537/500000)⟩⟩,
   .regular ⟨.polynomial 23,[215, 213, 10],⟨areaIndex (2,4,5),true,(319561/1000000)⟩⟩, .regular ⟨.polynomial 24,[208, 205, 8],⟨areaIndex (3,4,5),true,(72587/250000)⟩⟩,
   .regular ⟨.polynomial 25,[209, 13, 201],⟨areaIndex (3,4,9),true,(155389/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 30, 228, 227, 195],⟨areaIndex (1,2,3),true,(24937/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24937/200000)⟩, ⟨areaIndex (3,4,9),true,(155389/500000)⟩, ⟨areaIndex (3,4,5),true,(72587/250000)⟩,
   ⟨areaIndex (2,4,5),true,(319561/1000000)⟩, ⟨areaIndex (2,3,4),true,(158537/500000)⟩, ⟨areaIndex (1,2,4),true,(77489/250000)⟩,
   ⟨areaIndex (0,1,8),true,(156821/500000)⟩, ⟨areaIndex (2,7,8),true,(10233/100000)⟩, ⟨areaIndex (2,5,8),false,(296017/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63821/500000)⟩, ⟨areaIndex (2,3,7),true,(1301/8000)⟩, ⟨areaIndex (4,5,8),true,(26087/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 5,[237, 1, 236, 221, 20],⟨areaIndex (0,3,9),true,(51699/250000)⟩⟩, .regular ⟨.polynomial 27,[235, 2, 0, 212, 199],⟨areaIndex (3,8,9),true,(31201/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 3, 230, 223, 22],⟨areaIndex (1,3,9),true,(75893/500000)⟩⟩, .regular ⟨.polynomial 7,[26, 5, 236, 231, 201],⟨areaIndex (1,4,5),true,(33129/250000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 215, 229, 6, 201],⟨areaIndex (4,5,8),true,(104361/1000000)⟩⟩, .regular ⟨.polynomial 31,[233, 237, 216, 14, 230, 240, 195],⟨areaIndex (0,4,7),true,(24497/125000)⟩⟩,
   .regular ⟨.polynomial 14,[217, 214, 1],⟨areaIndex (3,4,5),true,(290361/1000000)⟩⟩, .regular ⟨.polynomial 15,[218, 5, 210],⟨areaIndex (3,4,9),true,(77701/250000)⟩⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [14, 21] ⟨areaIndex (0,1,3),true,(166971/1000000)⟩, .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [15, 26] ⟨areaIndex (0,1,4),true,(165163/1000000)⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,5),false,(709639/1000000)⟩⟩, .regular ⟨.polynomial 19,[15],⟨areaIndex (2,4,5),false,(341463/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(341463/500000)⟩, ⟨areaIndex (2,3,5),false,(709639/1000000)⟩, ⟨areaIndex (0,1,4),true,(165163/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(166971/1000000)⟩, ⟨areaIndex (3,4,9),true,(77701/250000)⟩, ⟨areaIndex (3,4,5),true,(290361/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(24497/125000)⟩, ⟨areaIndex (4,5,8),true,(104361/1000000)⟩, ⟨areaIndex (1,4,5),true,(33129/250000)⟩,
   ⟨areaIndex (1,3,9),true,(75893/500000)⟩, ⟨areaIndex (3,8,9),true,(31201/250000)⟩, ⟨areaIndex (0,3,9),true,(51699/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 19,[15],⟨areaIndex (2,3,4),false,(680439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[211, 144, 7, 248, 255, 13, 18],⟨areaIndex (1,2,7),true,(24817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[212, 225, 26, 248, 5, 242],⟨areaIndex (1,3,8),true,(154/625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[213, 226, 27, 249, 5, 212],⟨areaIndex (1,4,8),false,(96857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[214, 227, 28, 250, 15, 8],⟨areaIndex (3,8,9),true,(124813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[30, 223, 249, 252, 250, 10, 12],⟨areaIndex (4,5,7),true,(5343/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[215, 229, 243, 3, 9, 216],⟨areaIndex (0,3,8),false,(478389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[216, 230, 244, 4, 9, 255],⟨areaIndex (0,4,8),true,(46737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[217, 231, 245, 5, 16, 13],⟨areaIndex (4,5,8),true,(20873/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 226, 244, 247, 21, 25, 37],⟨areaIndex (2,3,7),true,(162857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[30, 224, 29, 239, 264, 261, 28],⟨areaIndex (0,1,7),true,(127659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[217, 2, 231, 234, 12, 11],⟨areaIndex (2,5,8),false,(148003/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(148003/250000)⟩, ⟨areaIndex (0,1,7),true,(127659/1000000)⟩, ⟨areaIndex (2,3,7),true,(162857/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20873/200000)⟩, ⟨areaIndex (0,4,8),true,(46737/200000)⟩, ⟨areaIndex (0,3,8),false,(478389/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5343/40000)⟩, ⟨areaIndex (3,8,9),true,(124813/1000000)⟩, ⟨areaIndex (1,4,8),false,(96857/200000)⟩,
   ⟨areaIndex (1,3,8),true,(154/625)⟩, ⟨areaIndex (1,2,7),true,(24817/200000)⟩, ⟨areaIndex (2,3,4),false,(680439/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[217, 227, 7, 235, 2, 243, 238],⟨areaIndex (2,7,8),true,(102361/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 257, 248],⟨areaIndex (0,1,8),true,(313659/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 252, 245],⟨areaIndex (1,2,4),true,(62017/200000)⟩⟩, .regular ⟨.polynomial 23,[246, 244, 9],⟨areaIndex (2,4,5),true,(12783/40000)⟩⟩,
   .regular ⟨.polynomial 24,[239, 236, 7],⟨areaIndex (3,4,5),true,(58073/200000)⟩⟩, .regular ⟨.polynomial 25,[240, 12, 232],⟨areaIndex (3,4,9),true,(310813/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 27, 259, 258, 226],⟨areaIndex (1,2,3),true,(124799/1000000)⟩⟩, .regular ⟨.polynomial 5,[268, 1, 267, 252, 18],⟨areaIndex (0,3,9),true,(206829/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[266, 2, 0, 243, 230],⟨areaIndex (3,8,9),true,(124819/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 3, 261, 254, 20],⟨areaIndex (1,3,9),true,(151859/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 5, 267, 262, 232],⟨areaIndex (1,4,5),true,(132533/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 246, 260, 6, 232],⟨areaIndex (4,5,8),true,(6523/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(6523/62500)⟩, ⟨areaIndex (1,4,5),true,(132533/1000000)⟩, ⟨areaIndex (1,3,9),true,(151859/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(124819/1000000)⟩, ⟨areaIndex (0,3,9),true,(206829/1000000)⟩, ⟨areaIndex (1,2,3),true,(124799/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(310813/1000000)⟩, ⟨areaIndex (3,4,5),true,(58073/200000)⟩, ⟨areaIndex (2,4,5),true,(12783/40000)⟩,
   ⟨areaIndex (1,2,4),true,(62017/200000)⟩, ⟨areaIndex (0,1,8),true,(313659/1000000)⟩, ⟨areaIndex (2,7,8),true,(102361/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[264, 268, 247, 13, 261, 271, 226],⟨areaIndex (0,4,7),true,(195979/1000000)⟩⟩, .regular ⟨.polynomial 14,[248, 245, 1],⟨areaIndex (3,4,5),true,(4537/15625)⟩⟩,
   .regular ⟨.polynomial 15,[249, 5, 241],⟨areaIndex (3,4,9),true,(310819/1000000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [13, 20] ⟨areaIndex (0,1,3),true,(166981/1000000)⟩,
   .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 24] ⟨areaIndex (0,1,4),true,(165173/1000000)⟩, .regular ⟨.polynomial 19,[13],⟨areaIndex (2,3,4),false,(27217/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[240, 173, 5, 277, 284, 11, 15],⟨areaIndex (1,2,7),true,(993/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[241, 254, 23, 277, 3, 271],⟨areaIndex (1,3,8),true,(246401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[242, 255, 24, 278, 3, 241],⟨areaIndex (1,4,8),false,(121071/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[243, 256, 25, 279, 13, 6],⟨areaIndex (3,8,9),true,(124821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[27, 252, 278, 281, 279, 8, 10],⟨areaIndex (4,5,7),true,(66789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[244, 258, 272, 3, 6, 283],⟨areaIndex (0,4,8),true,(116843/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(116843/500000)⟩, ⟨areaIndex (4,5,7),true,(66789/500000)⟩, ⟨areaIndex (3,8,9),true,(124821/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(121071/250000)⟩, ⟨areaIndex (1,3,8),true,(246401/1000000)⟩, ⟨areaIndex (1,2,7),true,(993/8000)⟩,
   ⟨areaIndex (2,3,4),false,(27217/40000)⟩, ⟨areaIndex (0,1,4),true,(165173/1000000)⟩, ⟨areaIndex (0,1,3),true,(166981/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(310819/1000000)⟩, ⟨areaIndex (3,4,5),true,(4537/15625)⟩, ⟨areaIndex (0,4,7),true,(195979/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[24, 250, 23, 265, 290, 287, 22],⟨areaIndex (0,1,7),true,(127663/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 275, 268],⟨areaIndex (1,2,4),true,(2481/8000)⟩⟩,
   .regular ⟨.polynomial 23,[269, 267, 3],⟨areaIndex (2,4,5),true,(159789/500000)⟩⟩, .regular ⟨.polynomial 25,[262, 5, 254],⟨areaIndex (3,4,9),true,(310821/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 18, 281, 280, 248],⟨areaIndex (1,2,3),true,(124831/1000000)⟩⟩, .regular ⟨.polynomial 5,[290, 1, 289, 274, 11],⟨areaIndex (0,3,9),true,(51709/250000)⟩⟩,
   .regular ⟨.polynomial 27,[288, 2, 0, 265, 252],⟨areaIndex (3,8,9),true,(62411/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 3, 283, 276, 13],⟨areaIndex (1,3,9),true,(75939/500000)⟩⟩,
   .regular ⟨.polynomial 31,[284, 288, 267, 7, 281, 291, 246],⟨areaIndex (0,4,7),true,(9799/50000)⟩⟩, .regular ⟨.polynomial 15,[268, 2, 260],⟨areaIndex (3,4,9),true,(155411/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (2,3,4),false,(340211/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[257, 190, 2, 294, 301, 6, 9],⟨areaIndex (1,2,7),true,(124137/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124137/1000000)⟩, ⟨areaIndex (2,3,4),false,(340211/500000)⟩, ⟨areaIndex (3,4,9),true,(155411/500000)⟩,
   ⟨areaIndex (0,4,7),true,(9799/50000)⟩, ⟨areaIndex (1,3,9),true,(75939/500000)⟩, ⟨areaIndex (3,8,9),true,(62411/500000)⟩,
   ⟨areaIndex (0,3,9),true,(51709/250000)⟩, ⟨areaIndex (1,2,3),true,(124831/1000000)⟩, ⟨areaIndex (3,4,9),true,(310821/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(159789/500000)⟩, ⟨areaIndex (1,2,4),true,(2481/8000)⟩, ⟨areaIndex (0,1,7),true,(127663/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[258, 271, 12, 294, 6, 2],⟨areaIndex (3,8,9),true,(124823/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 287, 280],⟨areaIndex (1,2,4),true,(310137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[273, 1, 265],⟨areaIndex (3,4,9),true,(310823/1000000)⟩⟩, .regular ⟨.polynomial 2,[1, 7, 292, 291, 259],⟨areaIndex (1,2,3),true,(124839/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 1, 292, 285, 5],⟨areaIndex (1,3,9),true,(151883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[20, 270, 288, 291, 0, 2, 4],⟨areaIndex (3,7,9),true,(82869/500000)⟩⟩,
   .regular ⟨.polynomial 26,[275, 0, 267],⟨areaIndex (3,5,9),true,(175869/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(175869/500000)⟩, ⟨areaIndex (3,7,9),true,(82869/500000)⟩, ⟨areaIndex (1,3,9),true,(151883/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(124839/1000000)⟩, ⟨areaIndex (3,4,9),true,(310823/1000000)⟩, ⟨areaIndex (1,2,4),true,(310137/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(124823/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(9799/50000)⟩, ⟨areaIndex (3,4,7),true,(37177/125000)⟩,
   ⟨areaIndex (3,5,9),true,(175869/500000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmmStage1
