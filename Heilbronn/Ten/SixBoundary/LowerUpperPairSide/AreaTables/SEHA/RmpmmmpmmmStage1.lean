module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(155111/250000)), ((21139/200000),(90393/250000)), ((6257/10000),(881577/1000000)), ((760657/1000000),(907/1000)), ((2941/25000),(83977/125000)), ((760657/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((77219/125000),(866201/1000000)), ((83121/200000),(667311/1000000)), ((203217/1000000),(304423/500000)), ((15143/40000),(40733/50000)), ((7777/10000),(1)), ((119863/1000000),(116837/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(503643314237/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(8078109/10000000)⟩, ⟨areaIndex (2,5,7),false,(6580374927/10000000000)⟩,
   ⟨areaIndex (2,3,5),false,(9418099/10000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(177043790427/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(762375549537/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(760657/1000000)⟩, ⟨areaIndex (1,5,9),true,(89967445183/250000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(760657/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(3139231439/15625000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(18759172183/100000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (503643314237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (8078109/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (6580374927/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (9418099/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (177043790427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (762375549537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (760657/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (89967445183/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (760657/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (3139231439/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (18759172183/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 2 4 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 5 9 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 1 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,2,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,8,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (5,7,9) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 2 3 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 31, 27],⟨areaIndex (1,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 1,[2, 17, 12],⟨areaIndex (3,5,7),false,(435811/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 28, 35, 30, 8],⟨areaIndex (2,5,9),true,(25771/200000)⟩⟩, .regular ⟨.polynomial 3,[35, 30, 34, 31, 1],⟨areaIndex (1,2,3),true,(324641/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[36, 31, 35, 32, 10],⟨areaIndex (3,5,7),true,(25483/125000)⟩⟩, .regular ⟨.polynomial 4,[33, 17, 28, 0, 7],⟨areaIndex (3,5,8),true,(27263/200000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 16, 3, 0, 7],⟨areaIndex (2,5,8),true,(21863/200000)⟩⟩, .regular ⟨.polynomial 6,[2, 17, 25, 19, 7],⟨areaIndex (3,5,8),true,(82897/500000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 26, 37, 34, 12],⟨areaIndex (2,5,9),true,(13923/100000)⟩⟩, .regular ⟨.polynomial 8,[22, 37, 31, 30, 33, 4, 10],⟨areaIndex (2,4,7),true,(30437/250000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 21, 37, 39, 41, 1, 11],⟨areaIndex (1,2,7),true,(169583/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 22, 43, 33, 45, 27, 14],⟨areaIndex (1,7,9),true,(95561/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(95561/500000)⟩, ⟨areaIndex (1,2,7),true,(169583/1000000)⟩, ⟨areaIndex (2,4,7),true,(30437/250000)⟩,
   ⟨areaIndex (2,5,9),true,(13923/100000)⟩, ⟨areaIndex (3,5,8),true,(82897/500000)⟩, ⟨areaIndex (2,5,8),true,(21863/200000)⟩,
   ⟨areaIndex (3,5,8),true,(27263/200000)⟩, ⟨areaIndex (3,5,7),true,(25483/125000)⟩, ⟨areaIndex (1,2,3),true,(324641/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(25771/200000)⟩, ⟨areaIndex (3,5,7),false,(435811/1000000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50, 48, 4],⟨areaIndex (0,3,5),true,(175897/500000)⟩⟩, .regular ⟨.polynomial 12,[2, 44, 40],⟨areaIndex (1,2,3),true,(355583/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 2, 30],⟨areaIndex (1,3,9),true,(188561/500000)⟩⟩, .regular ⟨.polynomial 14,[42, 5, 35],⟨areaIndex (2,3,4),true,(76937/250000)⟩⟩,
   .regular ⟨.polynomial 15,[37],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(355583/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(173063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[29, 12, 56, 58, 61, 52],⟨areaIndex (1,3,8),true,(1808/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[28, 33, 56, 57, 60, 42, 41],⟨areaIndex (3,4,8),true,(115689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[27, 0, 52, 1, 62, 9, 59],⟨areaIndex (0,5,8),true,(30047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[3, 37, 16, 48, 45, 36, 34],⟨areaIndex (7,8,9),true,(29497/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(29497/250000)⟩, ⟨areaIndex (0,5,8),true,(30047/250000)⟩, ⟨areaIndex (3,4,8),true,(115689/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(1808/15625)⟩, ⟨areaIndex (2,4,5),false,(173063/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(355583/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,3,4),true,(76937/250000)⟩,
   ⟨areaIndex (1,3,9),true,(188561/500000)⟩, ⟨areaIndex (1,2,3),true,(355583/1000000)⟩, ⟨areaIndex (0,3,5),true,(175897/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[7, 35, 40, 19, 10, 6, 57],⟨areaIndex (1,2,7),true,(27137/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[8, 36, 41, 20, 8],⟨areaIndex (5,7,9),false,(490273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[9, 36, 41, 18, 12, 8, 59],⟨areaIndex (1,2,8),true,(27137/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[1, 3, 37, 39, 48, 47, 46],⟨areaIndex (3,4,8),true,(64141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[2, 4, 38, 40, 23, 46],⟨areaIndex (3,5,8),true,(42579/250000)⟩⟩, .regular ⟨.polynomial 19,[67, 6, 0],⟨areaIndex (0,3,5),true,(23969/62500)⟩⟩,
   .regular ⟨.polynomial 0,[5, 61, 57],⟨areaIndex (1,2,3),true,(50387/125000)⟩⟩, .regular ⟨.polynomial 20,[4, 61, 56],⟨areaIndex (1,2,4),true,(50387/125000)⟩⟩,
   .regular ⟨.polynomial 21,[49, 48, 8],⟨areaIndex (3,8,9),true,(75997/250000)⟩⟩, .regular ⟨.polynomial 22,[45, 43, 9],⟨areaIndex (5,7,9),true,(75997/250000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 60, 67, 62, 40],⟨areaIndex (2,5,9),true,(74791/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 57, 68, 25, 34],⟨areaIndex (2,4,9),true,(96083/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(96083/1000000)⟩, ⟨areaIndex (2,5,9),true,(74791/500000)⟩, ⟨areaIndex (5,7,9),true,(75997/250000)⟩,
   ⟨areaIndex (3,8,9),true,(75997/250000)⟩, ⟨areaIndex (1,2,4),true,(50387/125000)⟩, ⟨areaIndex (1,2,3),true,(50387/125000)⟩,
   ⟨areaIndex (0,3,5),true,(23969/62500)⟩, ⟨areaIndex (3,5,8),true,(42579/250000)⟩, ⟨areaIndex (3,4,8),true,(64141/500000)⟩,
   ⟨areaIndex (1,2,8),true,(27137/125000)⟩, ⟨areaIndex (5,7,9),false,(490273/1000000)⟩, ⟨areaIndex (1,2,7),true,(27137/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[77, 3, 74, 21, 44],⟨areaIndex (1,3,8),true,(117003/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 47, 2, 8, 20],⟨areaIndex (2,5,8),true,(122237/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[33, 71, 4, 7, 54, 20, 21],⟨areaIndex (1,2,7),true,(221771/1000000)⟩⟩, .regular ⟨.polynomial 8,[52, 67, 61, 60, 3, 34, 22],⟨areaIndex (2,4,7),true,(7859/62500)⟩⟩,
   .regular ⟨.polynomial 10,[9, 6, 72, 62, 22, 56, 21],⟨areaIndex (1,7,9),true,(49911/200000)⟩⟩, .regular ⟨.polynomial 12,[2, 72, 68],⟨areaIndex (1,2,3),true,(407771/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 1, 58],⟨areaIndex (1,3,9),true,(87111/200000)⟩⟩, .regular ⟨.polynomial 14,[70, 3, 63],⟨areaIndex (2,3,4),true,(4871/15625)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(407771/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(10754/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[51, 18, 76, 9, 86, 16, 83],⟨areaIndex (0,5,8),true,(123519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[1, 61, 9, 72, 69, 60, 13],⟨areaIndex (7,8,9),true,(121509/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(121509/1000000)⟩, ⟨areaIndex (0,5,8),true,(123519/1000000)⟩, ⟨areaIndex (2,4,5),false,(10754/15625)⟩,
   ⟨areaIndex (1,2,5),true,(407771/1000000)⟩, ⟨areaIndex (2,3,4),true,(4871/15625)⟩, ⟨areaIndex (1,3,9),true,(87111/200000)⟩,
   ⟨areaIndex (1,2,3),true,(407771/1000000)⟩, ⟨areaIndex (1,7,9),true,(49911/200000)⟩, ⟨areaIndex (2,4,7),true,(7859/62500)⟩,
   ⟨areaIndex (1,2,7),true,(221771/1000000)⟩, ⟨areaIndex (2,5,8),true,(122237/1000000)⟩, ⟨areaIndex (1,3,8),true,(117003/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[31, 14, 64, 43, 6, 3, 81],⟨areaIndex (1,2,7),true,(31469/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[32, 59, 16, 20, 7, 4, 82],⟨areaIndex (1,2,8),true,(31469/125000)⟩⟩,
   .regular ⟨.polynomial 19,[88, 3, 21],⟨areaIndex (0,3,5),true,(77367/200000)⟩⟩, .regular ⟨.polynomial 0,[2, 82, 78],⟨areaIndex (1,2,3),true,(54719/125000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 82, 77],⟨areaIndex (1,2,4),true,(54719/125000)⟩⟩, .regular ⟨.polynomial 21,[70, 69, 5],⟨areaIndex (3,8,9),true,(307509/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[66, 64, 6],⟨areaIndex (5,7,9),true,(307509/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 81, 88, 83, 61],⟨areaIndex (2,5,9),true,(4893/31250)⟩⟩,
   .regular ⟨.polynomial 23,[3, 78, 89, 16, 55],⟨areaIndex (2,4,9),true,(103159/1000000)⟩⟩, .regular ⟨.polynomial 24,[98, 3, 95, 14, 65],⟨areaIndex (1,3,8),true,(62373/500000)⟩⟩,
   .regular ⟨.polynomial 5,[86, 68, 2, 29, 41],⟨areaIndex (2,5,8),true,(99/800)⟩⟩, .regular ⟨.polynomial 8,[72, 87, 81, 80, 2, 54, 42],⟨areaIndex (2,4,7),true,(15947/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(15947/125000)⟩, ⟨areaIndex (2,5,8),true,(99/800)⟩, ⟨areaIndex (1,3,8),true,(62373/500000)⟩,
   ⟨areaIndex (2,4,9),true,(103159/1000000)⟩, ⟨areaIndex (2,5,9),true,(4893/31250)⟩, ⟨areaIndex (5,7,9),true,(307509/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(307509/1000000)⟩, ⟨areaIndex (1,2,4),true,(54719/125000)⟩, ⟨areaIndex (1,2,3),true,(54719/125000)⟩,
   ⟨areaIndex (0,3,5),true,(77367/200000)⟩, ⟨areaIndex (1,2,8),true,(31469/125000)⟩, ⟨areaIndex (1,2,7),true,(31469/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[8, 5, 92, 82, 15, 76, 41],⟨areaIndex (1,7,9),true,(268221/1000000)⟩⟩, .regular ⟨.polynomial 13,[92, 0, 77],⟨areaIndex (1,3,9),true,(454221/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[89, 2, 82],⟨areaIndex (2,3,4),true,(39197/125000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (1,2,5),true,(54719/125000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(85803/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[70, 37, 95, 7, 105, 14, 102],⟨areaIndex (0,5,8),true,(123869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[1, 80, 7, 91, 88, 79, 11],⟨areaIndex (7,8,9),true,(61031/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[50, 12, 83, 62, 15, 3, 100],⟨areaIndex (1,2,7),true,(53683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[51, 78, 14, 39, 16, 4, 101],⟨areaIndex (1,2,8),true,(53683/200000)⟩⟩, .regular ⟨.polynomial 19,[107, 3, 40],⟨areaIndex (0,3,5),true,(77437/200000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 101, 97],⟨areaIndex (1,2,3),true,(90883/200000)⟩⟩, .regular ⟨.polynomial 20,[2, 101, 96],⟨areaIndex (1,2,4),true,(90883/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(90883/200000)⟩, ⟨areaIndex (1,2,3),true,(90883/200000)⟩, ⟨areaIndex (0,3,5),true,(77437/200000)⟩,
   ⟨areaIndex (1,2,8),true,(53683/200000)⟩, ⟨areaIndex (1,2,7),true,(53683/200000)⟩, ⟨areaIndex (7,8,9),true,(61031/500000)⟩,
   ⟨areaIndex (0,5,8),true,(123869/1000000)⟩, ⟨areaIndex (2,4,5),false,(85803/125000)⟩, ⟨areaIndex (1,2,5),true,(54719/125000)⟩,
   ⟨areaIndex (2,3,4),true,(39197/125000)⟩, ⟨areaIndex (1,3,9),true,(454221/1000000)⟩, ⟨areaIndex (1,7,9),true,(268221/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[89, 88, 5],⟨areaIndex (3,8,9),true,(154031/500000)⟩⟩, .regular ⟨.polynomial 22,[85, 83, 6],⟨areaIndex (5,7,9),true,(154031/500000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 100, 107, 102, 80],⟨areaIndex (2,5,9),true,(160593/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 97, 108, 15, 74],⟨areaIndex (2,4,9),true,(21309/200000)⟩⟩,
   .regular ⟨.polynomial 24,[117, 3, 114, 14, 84],⟨areaIndex (1,3,8),true,(127083/1000000)⟩⟩, .regular ⟨.polynomial 5,[105, 87, 2, 48, 60],⟨areaIndex (2,5,8),true,(124619/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[91, 106, 100, 99, 2, 73, 61],⟨areaIndex (2,4,7),true,(128453/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 5, 111, 101, 15, 95, 60],⟨areaIndex (1,7,9),true,(277221/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[111, 0, 96],⟨areaIndex (1,3,9),true,(463221/1000000)⟩⟩, .regular ⟨.polynomial 14,[108, 2, 101],⟨areaIndex (2,3,4),true,(314453/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11],⟨areaIndex (1,2,5),true,(90883/200000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(685547/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(685547/1000000)⟩, ⟨areaIndex (1,2,5),true,(90883/200000)⟩, ⟨areaIndex (2,3,4),true,(314453/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(463221/1000000)⟩, ⟨areaIndex (1,7,9),true,(277221/1000000)⟩, ⟨areaIndex (2,4,7),true,(128453/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(124619/1000000)⟩, ⟨areaIndex (1,3,8),true,(127083/1000000)⟩, ⟨areaIndex (2,4,9),true,(21309/200000)⟩,
   ⟨areaIndex (2,5,9),true,(160593/1000000)⟩, ⟨areaIndex (5,7,9),true,(154031/500000)⟩, ⟨areaIndex (3,8,9),true,(154031/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[89, 56, 114, 7, 124, 14, 121],⟨areaIndex (0,5,8),true,(61953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[1, 99, 7, 110, 107, 98, 11],⟨areaIndex (7,8,9),true,(61087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[69, 12, 102, 81, 15, 3, 119],⟨areaIndex (1,2,7),true,(69287/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[70, 97, 14, 58, 16, 4, 120],⟨areaIndex (1,2,8),true,(69287/250000)⟩⟩,
   .regular ⟨.polynomial 19,[126, 3, 59],⟨areaIndex (0,3,5),true,(193611/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 120, 116],⟨areaIndex (1,2,3),true,(115787/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 120, 115],⟨areaIndex (1,2,4),true,(115787/250000)⟩⟩, .regular ⟨.polynomial 21,[108, 107, 5],⟨areaIndex (3,8,9),true,(154087/500000)⟩⟩,
   .regular ⟨.polynomial 22,[104, 102, 6],⟨areaIndex (5,7,9),true,(154087/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 119, 126, 121, 99],⟨areaIndex (2,5,9),true,(81413/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 116, 127, 15, 93],⟨areaIndex (2,4,9),true,(6769/62500)⟩⟩, .regular ⟨.polynomial 24,[136, 3, 133, 14, 103],⟨areaIndex (1,3,8),true,(128173/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(128173/1000000)⟩, ⟨areaIndex (2,4,9),true,(6769/62500)⟩, ⟨areaIndex (2,5,9),true,(81413/500000)⟩,
   ⟨areaIndex (5,7,9),true,(154087/500000)⟩, ⟨areaIndex (3,8,9),true,(154087/500000)⟩, ⟨areaIndex (1,2,4),true,(115787/250000)⟩,
   ⟨areaIndex (1,2,3),true,(115787/250000)⟩, ⟨areaIndex (0,3,5),true,(193611/500000)⟩, ⟨areaIndex (1,2,8),true,(69287/250000)⟩,
   ⟨areaIndex (1,2,7),true,(69287/250000)⟩, ⟨areaIndex (7,8,9),true,(61087/500000)⟩, ⟨areaIndex (0,5,8),true,(61953/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[13, 114, 128, 2, 77],⟨areaIndex (1,5,9),true,(242127/500000)⟩⟩, .regular ⟨.polynomial 5,[125, 107, 3, 68, 80],⟨areaIndex (2,5,8),true,(62551/500000)⟩⟩,
   .regular ⟨.polynomial 8,[111, 126, 120, 119, 3, 93, 81],⟨areaIndex (2,4,7),true,(128909/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 6, 131, 121, 16, 115, 80],⟨areaIndex (1,7,9),true,(281953/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[131, 0, 116],⟨areaIndex (1,3,9),true,(467953/1000000)⟩⟩, .regular ⟨.polynomial 14,[128, 2, 121],⟨areaIndex (2,3,4),true,(314909/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(115787/250000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(685091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[110, 131, 135, 17, 7, 10, 87],⟨areaIndex (5,7,9),false,(489463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[110, 77, 135, 9, 145, 16, 142],⟨areaIndex (0,5,8),true,(12391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 120, 8, 131, 128, 119, 13],⟨areaIndex (7,8,9),true,(122209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[90, 14, 123, 102, 17, 4, 140],⟨areaIndex (1,2,7),true,(5633/20000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5633/20000)⟩, ⟨areaIndex (7,8,9),true,(122209/1000000)⟩, ⟨areaIndex (0,5,8),true,(12391/100000)⟩,
   ⟨areaIndex (5,7,9),false,(489463/1000000)⟩, ⟨areaIndex (2,4,5),false,(685091/1000000)⟩, ⟨areaIndex (1,2,5),true,(115787/250000)⟩,
   ⟨areaIndex (2,3,4),true,(314909/1000000)⟩, ⟨areaIndex (1,3,9),true,(467953/1000000)⟩, ⟨areaIndex (1,7,9),true,(281953/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(128909/1000000)⟩, ⟨areaIndex (2,5,8),true,(62551/500000)⟩, ⟨areaIndex (1,5,9),true,(242127/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[91, 118, 16, 79, 18, 5, 141],⟨areaIndex (1,2,8),true,(5633/20000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 119, 121, 130, 129, 128],⟨areaIndex (3,4,8),true,(6417/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 120, 122, 105, 128],⟨areaIndex (3,5,8),true,(170597/1000000)⟩⟩, .regular ⟨.polynomial 19,[149, 5, 0],⟨areaIndex (0,3,5),true,(387507/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 143, 139],⟨areaIndex (1,2,3),true,(9353/20000)⟩⟩, .regular ⟨.polynomial 20,[4, 143, 138],⟨areaIndex (1,2,4),true,(9353/20000)⟩⟩,
   .regular ⟨.polynomial 21,[131, 130, 7],⟨areaIndex (3,8,9),true,(308209/1000000)⟩⟩, .regular ⟨.polynomial 22,[127, 125, 8],⟨areaIndex (5,7,9),true,(308209/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 142, 149, 144, 122],⟨areaIndex (2,5,9),true,(40999/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 139, 150, 18, 116],⟨areaIndex (2,4,9),true,(27303/250000)⟩⟩,
   .regular ⟨.polynomial 24,[159, 3, 156, 17, 126],⟨areaIndex (1,3,8),true,(128741/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 137, 151, 2, 100],⟨areaIndex (1,5,9),true,(491917/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(491917/1000000)⟩, ⟨areaIndex (1,3,8),true,(128741/1000000)⟩, ⟨areaIndex (2,4,9),true,(27303/250000)⟩,
   ⟨areaIndex (2,5,9),true,(40999/250000)⟩, ⟨areaIndex (5,7,9),true,(308209/1000000)⟩, ⟨areaIndex (3,8,9),true,(308209/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(9353/20000)⟩, ⟨areaIndex (1,2,3),true,(9353/20000)⟩, ⟨areaIndex (0,3,5),true,(387507/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(170597/1000000)⟩, ⟨areaIndex (3,4,8),true,(6417/50000)⟩, ⟨areaIndex (1,2,8),true,(5633/20000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[148, 130, 3, 9, 103],⟨areaIndex (2,5,8),true,(62707/500000)⟩⟩, .regular ⟨.polynomial 8,[134, 149, 143, 142, 3, 116, 104],⟨areaIndex (2,4,7),true,(16143/125000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 6, 154, 144, 19, 138, 103],⟨areaIndex (1,7,9),true,(71099/250000)⟩⟩, .regular ⟨.polynomial 13,[154, 0, 139],⟨areaIndex (1,3,9),true,(117599/250000)⟩⟩,
   .regular ⟨.polynomial 14,[151, 2, 144],⟨areaIndex (2,3,4),true,(39393/125000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(9353/20000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(85607/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[133, 154, 158, 19, 7, 10, 110],⟨areaIndex (5,7,9),false,(12207/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[133, 18, 158, 9, 168, 16, 165],⟨areaIndex (0,5,8),true,(6197/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 143, 8, 154, 151, 142, 13],⟨areaIndex (7,8,9),true,(7639/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[113, 14, 146, 125, 17, 4, 163],⟨areaIndex (1,2,7),true,(283961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[114, 141, 16, 20, 18, 5, 164],⟨areaIndex (1,2,8),true,(283961/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(283961/1000000)⟩, ⟨areaIndex (1,2,7),true,(283961/1000000)⟩, ⟨areaIndex (7,8,9),true,(7639/62500)⟩,
   ⟨areaIndex (0,5,8),true,(6197/50000)⟩, ⟨areaIndex (5,7,9),false,(12207/25000)⟩, ⟨areaIndex (2,4,5),false,(85607/125000)⟩,
   ⟨areaIndex (1,2,5),true,(9353/20000)⟩, ⟨areaIndex (2,3,4),true,(39393/125000)⟩, ⟨areaIndex (1,3,9),true,(117599/250000)⟩,
   ⟨areaIndex (1,7,9),true,(71099/250000)⟩, ⟨areaIndex (2,4,7),true,(16143/125000)⟩, ⟨areaIndex (2,5,8),true,(62707/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 142, 144, 153, 152, 151],⟨areaIndex (3,4,8),true,(64213/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 143, 145, 128, 151],⟨areaIndex (3,5,8),true,(171011/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[172, 5, 0],⟨areaIndex (0,3,5),true,(387951/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 166, 162],⟨areaIndex (1,2,3),true,(469961/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 166, 161],⟨areaIndex (1,2,4),true,(469961/1000000)⟩⟩, .regular ⟨.polynomial 21,[154, 153, 7],⟨areaIndex (3,8,9),true,(4816/15625)⟩⟩,
   .regular ⟨.polynomial 22,[150, 148, 8],⟨areaIndex (5,7,9),true,(4816/15625)⟩⟩, .regular ⟨.polynomial 2,[13, 165, 172, 167, 145],⟨areaIndex (2,5,9),true,(823/5000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 162, 173, 18, 139],⟨areaIndex (2,4,9),true,(54839/500000)⟩⟩, .regular ⟨.polynomial 24,[182, 3, 179, 17, 149],⟨areaIndex (1,3,8),true,(129033/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 160, 174, 2, 123],⟨areaIndex (1,5,9),true,(495869/1000000)⟩⟩, .regular ⟨.polynomial 5,[171, 153, 3, 9, 126],⟨areaIndex (2,5,8),true,(125631/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(125631/1000000)⟩, ⟨areaIndex (1,5,9),true,(495869/1000000)⟩, ⟨areaIndex (1,3,8),true,(129033/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(54839/500000)⟩, ⟨areaIndex (2,5,9),true,(823/5000)⟩, ⟨areaIndex (5,7,9),true,(4816/15625)⟩,
   ⟨areaIndex (3,8,9),true,(4816/15625)⟩, ⟨areaIndex (1,2,4),true,(469961/1000000)⟩, ⟨areaIndex (1,2,3),true,(469961/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(387951/1000000)⟩, ⟨areaIndex (3,5,8),true,(171011/1000000)⟩, ⟨areaIndex (3,4,8),true,(64213/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[157, 172, 166, 165, 3, 139, 127],⟨areaIndex (2,4,7),true,(25853/200000)⟩⟩, .regular ⟨.polynomial 10,[9, 6, 177, 167, 19, 161, 126],⟨areaIndex (1,7,9),true,(285651/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[177, 0, 162],⟨areaIndex (1,3,9),true,(471651/1000000)⟩⟩, .regular ⟨.polynomial 14,[174, 2, 167],⟨areaIndex (2,3,4),true,(63053/200000)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(469961/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(136947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[156, 177, 181, 19, 7, 10, 133],⟨areaIndex (5,7,9),false,(487669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[156, 18, 181, 9, 191, 16, 188],⟨areaIndex (0,5,8),true,(123987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 166, 8, 177, 174, 165, 13],⟨areaIndex (7,8,9),true,(122231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[136, 14, 169, 148, 17, 4, 186],⟨areaIndex (1,2,7),true,(142573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[137, 164, 16, 20, 18, 5, 187],⟨areaIndex (1,2,8),true,(142573/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 165, 167, 176, 175, 174],⟨areaIndex (3,4,8),true,(12847/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(12847/100000)⟩, ⟨areaIndex (1,2,8),true,(142573/500000)⟩, ⟨areaIndex (1,2,7),true,(142573/500000)⟩,
   ⟨areaIndex (7,8,9),true,(122231/1000000)⟩, ⟨areaIndex (0,5,8),true,(123987/1000000)⟩, ⟨areaIndex (5,7,9),false,(487669/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(136947/200000)⟩, ⟨areaIndex (1,2,5),true,(469961/1000000)⟩, ⟨areaIndex (2,3,4),true,(63053/200000)⟩,
   ⟨areaIndex (1,3,9),true,(471651/1000000)⟩, ⟨areaIndex (1,7,9),true,(285651/1000000)⟩, ⟨areaIndex (2,4,7),true,(25853/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 166, 168, 151, 174],⟨areaIndex (3,5,8),true,(6849/40000)⟩⟩, .regular ⟨.polynomial 19,[195, 5, 0],⟨areaIndex (0,3,5),true,(97053/250000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 189, 185],⟨areaIndex (1,2,3),true,(235573/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 189, 184],⟨areaIndex (1,2,4),true,(235573/500000)⟩⟩,
   .regular ⟨.polynomial 21,[177, 176, 7],⟨areaIndex (3,8,9),true,(308231/1000000)⟩⟩, .regular ⟨.polynomial 22,[173, 171, 8],⟨areaIndex (5,7,9),true,(308231/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 188, 195, 190, 168],⟨areaIndex (2,5,9),true,(164909/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 185, 196, 18, 162],⟨areaIndex (2,4,9),true,(109917/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[205, 3, 202, 17, 172],⟨areaIndex (1,3,8),true,(129183/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 183, 197, 2, 146],⟨areaIndex (1,5,9),true,(62237/125000)⟩⟩,
   .regular ⟨.polynomial 5,[194, 176, 3, 9, 149],⟨areaIndex (2,5,8),true,(125743/1000000)⟩⟩, .regular ⟨.polynomial 8,[180, 195, 189, 188, 3, 162, 150],⟨areaIndex (2,4,7),true,(129327/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(129327/1000000)⟩, ⟨areaIndex (2,5,8),true,(125743/1000000)⟩, ⟨areaIndex (1,5,9),true,(62237/125000)⟩,
   ⟨areaIndex (1,3,8),true,(129183/1000000)⟩, ⟨areaIndex (2,4,9),true,(109917/1000000)⟩, ⟨areaIndex (2,5,9),true,(164909/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(308231/1000000)⟩, ⟨areaIndex (3,8,9),true,(308231/1000000)⟩, ⟨areaIndex (1,2,4),true,(235573/500000)⟩,
   ⟨areaIndex (1,2,3),true,(235573/500000)⟩, ⟨areaIndex (0,3,5),true,(97053/250000)⟩, ⟨areaIndex (3,5,8),true,(6849/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[9, 6, 200, 190, 19, 184, 149],⟨areaIndex (1,7,9),true,(143147/500000)⟩⟩, .regular ⟨.polynomial 13,[200, 0, 185],⟨areaIndex (1,3,9),true,(236147/500000)⟩⟩,
   .regular ⟨.polynomial 14,[197, 2, 190],⟨areaIndex (2,3,4),true,(315327/1000000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(235573/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(684673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[179, 200, 204, 19, 7, 10, 156],⟨areaIndex (5,7,9),false,(121839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[179, 18, 204, 9, 214, 16, 211],⟨areaIndex (0,5,8),true,(62007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 189, 8, 200, 197, 188, 13],⟨areaIndex (7,8,9),true,(24447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[159, 14, 192, 171, 17, 4, 209],⟨areaIndex (1,2,7),true,(142877/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[160, 187, 16, 20, 18, 5, 210],⟨areaIndex (1,2,8),true,(142877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 188, 190, 199, 198, 197],⟨areaIndex (3,4,8),true,(128493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 3, 189, 191, 174, 197],⟨areaIndex (3,5,8),true,(34267/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(34267/200000)⟩, ⟨areaIndex (3,4,8),true,(128493/1000000)⟩, ⟨areaIndex (1,2,8),true,(142877/500000)⟩,
   ⟨areaIndex (1,2,7),true,(142877/500000)⟩, ⟨areaIndex (7,8,9),true,(24447/200000)⟩, ⟨areaIndex (0,5,8),true,(62007/500000)⟩,
   ⟨areaIndex (5,7,9),false,(121839/250000)⟩, ⟨areaIndex (2,4,5),false,(684673/1000000)⟩, ⟨areaIndex (1,2,5),true,(235573/500000)⟩,
   ⟨areaIndex (2,3,4),true,(315327/1000000)⟩, ⟨areaIndex (1,3,9),true,(236147/500000)⟩, ⟨areaIndex (1,7,9),true,(143147/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[218, 5, 0],⟨areaIndex (0,3,5),true,(388349/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 212, 208],⟨areaIndex (1,2,3),true,(235877/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 212, 207],⟨areaIndex (1,2,4),true,(235877/500000)⟩⟩, .regular ⟨.polynomial 21,[200, 199, 7],⟨areaIndex (3,8,9),true,(61647/200000)⟩⟩,
   .regular ⟨.polynomial 22,[196, 194, 8],⟨areaIndex (5,7,9),true,(61647/200000)⟩⟩, .regular ⟨.polynomial 2,[13, 211, 218, 213, 191],⟨areaIndex (2,5,9),true,(41267/250000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 208, 219, 18, 185],⟨areaIndex (2,4,9),true,(2751/25000)⟩⟩, .regular ⟨.polynomial 24,[228, 3, 225, 17, 195],⟨areaIndex (1,3,8),true,(6463/50000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 206, 220, 2, 169],⟨areaIndex (1,5,9),true,(62367/125000)⟩⟩, .regular ⟨.polynomial 5,[217, 199, 3, 9, 172],⟨areaIndex (2,5,8),true,(125801/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[203, 218, 212, 211, 3, 185, 173],⟨areaIndex (2,4,7),true,(129359/1000000)⟩⟩, .regular ⟨.polynomial 14,[218, 0, 211],⟨areaIndex (2,3,4),true,(315359/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(315359/1000000)⟩, ⟨areaIndex (2,4,7),true,(129359/1000000)⟩, ⟨areaIndex (2,5,8),true,(125801/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(62367/125000)⟩, ⟨areaIndex (1,3,8),true,(6463/50000)⟩, ⟨areaIndex (2,4,9),true,(2751/25000)⟩,
   ⟨areaIndex (2,5,9),true,(41267/250000)⟩, ⟨areaIndex (5,7,9),true,(61647/200000)⟩, ⟨areaIndex (3,8,9),true,(61647/200000)⟩,
   ⟨areaIndex (1,2,4),true,(235877/500000)⟩, ⟨areaIndex (1,2,3),true,(235877/500000)⟩, ⟨areaIndex (0,3,5),true,(388349/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(235877/500000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(684641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[200, 221, 225, 17, 5, 8, 177],⟨areaIndex (5,7,9),false,(97439/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[200, 16, 225, 7, 235, 14, 232],⟨areaIndex (0,5,8),true,(31007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 210, 6, 221, 218, 209, 11],⟨areaIndex (7,8,9),true,(122237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[180, 12, 213, 192, 15, 4, 230],⟨areaIndex (1,2,7),true,(57213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 1, 208, 210, 193, 216],⟨areaIndex (3,5,8),true,(2678/15625)⟩⟩, .regular ⟨.polynomial 19,[237, 3, 0],⟨areaIndex (0,3,5),true,(19421/50000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 231, 227],⟨areaIndex (1,2,3),true,(94413/200000)⟩⟩, .regular ⟨.polynomial 21,[218, 217, 4],⟨areaIndex (3,8,9),true,(308237/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[214, 212, 5],⟨areaIndex (5,7,9),true,(308237/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 229, 236, 231, 209],⟨areaIndex (2,5,9),true,(3303/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(3303/20000)⟩, ⟨areaIndex (5,7,9),true,(308237/1000000)⟩, ⟨areaIndex (3,8,9),true,(308237/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(94413/200000)⟩, ⟨areaIndex (0,3,5),true,(19421/50000)⟩, ⟨areaIndex (3,5,8),true,(2678/15625)⟩,
   ⟨areaIndex (1,2,7),true,(57213/200000)⟩, ⟨areaIndex (7,8,9),true,(122237/1000000)⟩, ⟨areaIndex (0,5,8),true,(31007/250000)⟩,
   ⟨areaIndex (5,7,9),false,(97439/200000)⟩, ⟨areaIndex (2,4,5),false,(684641/1000000)⟩, ⟨areaIndex (1,2,5),true,(235877/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[11, 222, 236, 0, 185],⟨areaIndex (1,5,9),true,(49947/100000)⟩⟩, .regular ⟨.polynomial 27,[237, 215, 0, 6, 188],⟨areaIndex (1,5,8),true,(99313/500000)⟩⟩,
   .regular ⟨.polynomial 5,[234, 216, 2, 7, 189],⟨areaIndex (2,5,8),true,(125831/1000000)⟩⟩, .regular ⟨.polynomial 28,[232, 0, 221],⟨areaIndex (2,4,5),true,(311831/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,4),false,(688169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[215, 236, 240, 11, 4, 5, 192],⟨areaIndex (5,7,9),false,(487113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[0, 13, 220, 222, 205, 228],⟨areaIndex (3,5,8),true,(8571/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(8571/50000)⟩, ⟨areaIndex (5,7,9),false,(487113/1000000)⟩, ⟨areaIndex (2,3,4),false,(688169/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(311831/1000000)⟩, ⟨areaIndex (2,5,8),true,(125831/1000000)⟩, ⟨areaIndex (1,5,8),true,(99313/500000)⟩,
   ⟨areaIndex (1,5,9),true,(49947/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19421/50000)⟩, ⟨areaIndex (1,2,3),true,(94413/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(99313/500000)⟩, ⟨areaIndex (2,3,4),false,(688169/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(8571/50000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(308237/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(308237/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmStage1
