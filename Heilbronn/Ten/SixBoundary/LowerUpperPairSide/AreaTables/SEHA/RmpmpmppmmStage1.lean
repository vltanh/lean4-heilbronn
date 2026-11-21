module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(333943/500000)), ((21139/200000),(494029/1000000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((253559/1000000),(135963/200000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((94067/200000),(881851/1000000)), ((357027/1000000),(785749/1000000)), ((21133/200000),(139461/250000)), ((191641/500000),(42203/50000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(624031483587/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(62512052271/100000000000)⟩,
   ⟨areaIndex (2,3,9),false,(398887184709/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(393007625153/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(54641690203/250000000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (624031483587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (62512052271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (398887184709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954128401/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (393007625153/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (54641690203/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 5 9 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 1 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,5,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,9) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (5,7,9) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,5,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation26 : Relation := .fan (3,8,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,1,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 29, 18],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 1,[43, 31, 41, 33, 10],⟨areaIndex (1,2,5),true,(49151/500000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 25, 33, 26, 4],⟨areaIndex (1,2,3),true,(124393/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 32, 39, 33, 12],⟨areaIndex (3,5,7),true,(12031/100000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 21, 41, 30, 11],⟨areaIndex (0,5,9),true,(7923/62500)⟩⟩, .regular ⟨.polynomial 5,[35, 17, 32, 1, 4],⟨areaIndex (3,5,8),true,(99241/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 16, 32, 0, 7],⟨areaIndex (1,5,8),true,(11093/100000)⟩⟩, .regular ⟨.polynomial 7,[3, 17, 24, 19, 7],⟨areaIndex (3,5,8),true,(121357/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 25, 34, 31, 14],⟨areaIndex (2,5,9),true,(60281/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 20, 38, 4, 45, 35, 10],⟨areaIndex (0,1,7),true,(16883/125000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 21, 40, 32, 8, 25, 14],⟨areaIndex (1,7,9),true,(117873/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 47, 40],⟨areaIndex (0,1,3),true,(40133/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(40133/125000)⟩, ⟨areaIndex (1,7,9),true,(117873/1000000)⟩, ⟨areaIndex (0,1,7),true,(16883/125000)⟩,
   ⟨areaIndex (2,5,9),true,(60281/500000)⟩, ⟨areaIndex (3,5,8),true,(121357/1000000)⟩, ⟨areaIndex (1,5,8),true,(11093/100000)⟩,
   ⟨areaIndex (3,5,8),true,(99241/1000000)⟩, ⟨areaIndex (0,5,9),true,(7923/62500)⟩, ⟨areaIndex (3,5,7),true,(12031/100000)⟩,
   ⟨areaIndex (1,2,3),true,(124393/1000000)⟩, ⟨areaIndex (1,2,5),true,(49151/500000)⟩, ⟨areaIndex (1,5,7),false,(804171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 45, 4],⟨areaIndex (0,3,5),true,(307357/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 38, 25],⟨areaIndex (1,5,7),true,(29693/100000)⟩⟩,
   .regular ⟨.polynomial 14,[52],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[36],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13],⟨areaIndex (1,2,5),true,(124393/1000000)⟩⟩, .regular ⟨.polynomial 17,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 47, 54, 8, 5, 48],⟨areaIndex (3,5,7),true,(4213/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[4, 48, 55, 9, 14, 45, 3],⟨areaIndex (5,7,9),false,(134883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[27, 1, 6, 49, 51, 43, 11],⟨areaIndex (2,7,9),true,(23897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[26, 35, 14, 49, 10, 34, 32],⟨areaIndex (7,8,9),true,(121847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[6, 33, 37, 3, 10, 62, 61],⟨areaIndex (0,1,7),true,(173837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[3, 1, 33, 35, 44, 43, 42],⟨areaIndex (3,4,8),true,(125061/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(125061/1000000)⟩, ⟨areaIndex (0,1,7),true,(173837/1000000)⟩, ⟨areaIndex (7,8,9),true,(121847/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23897/250000)⟩, ⟨areaIndex (5,7,9),false,(134883/250000)⟩, ⟨areaIndex (3,5,7),true,(4213/31250)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(124393/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (1,5,7),true,(29693/100000)⟩, ⟨areaIndex (0,3,5),true,(307357/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 2, 34, 36, 5, 41],⟨areaIndex (3,5,8),true,(8929/62500)⟩⟩, .regular ⟨.polynomial 18,[2, 61, 54],⟨areaIndex (0,1,3),true,(359837/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 60, 2],⟨areaIndex (0,3,4),true,(311061/1000000)⟩⟩, .regular ⟨.polynomial 20,[62, 60, 2],⟨areaIndex (0,3,5),true,(10277/31250)⟩⟩,
   .regular ⟨.polynomial 21,[12, 3, 38],⟨areaIndex (3,8,9),false,(551273/1000000)⟩⟩, .regular ⟨.polynomial 22,[41, 39, 7],⟨areaIndex (5,7,9),true,(307847/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 53, 61, 54, 32],⟨areaIndex (1,2,3),true,(64137/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 46, 48, 47, 2],⟨areaIndex (3,5,7),true,(141179/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 49, 4, 58, 39],⟨areaIndex (0,5,9),true,(5511/40000)⟩⟩, .regular ⟨.polynomial 6,[63, 43, 59, 8, 17],⟨areaIndex (1,5,8),true,(31711/250000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 44, 51, 46, 14],⟨areaIndex (3,5,8),true,(143961/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 5, 64, 2, 71, 61, 19],⟨areaIndex (0,1,7),true,(11427/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(11427/62500)⟩, ⟨areaIndex (3,5,8),true,(143961/1000000)⟩, ⟨areaIndex (1,5,8),true,(31711/250000)⟩,
   ⟨areaIndex (0,5,9),true,(5511/40000)⟩, ⟨areaIndex (3,5,7),true,(141179/1000000)⟩, ⟨areaIndex (1,2,3),true,(64137/500000)⟩,
   ⟨areaIndex (5,7,9),true,(307847/1000000)⟩, ⟨areaIndex (3,8,9),false,(551273/1000000)⟩, ⟨areaIndex (0,3,5),true,(10277/31250)⟩,
   ⟨areaIndex (0,3,4),true,(311061/1000000)⟩, ⟨areaIndex (0,1,3),true,(359837/1000000)⟩, ⟨areaIndex (3,5,8),true,(8929/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 10,[5, 6, 66, 15, 19, 51, 18],⟨areaIndex (1,7,9),true,(33513/250000)⟩⟩, .regular ⟨.polynomial 11,[1, 73, 66],⟨areaIndex (0,1,3),true,(5763/15625)⟩⟩,
   .regular ⟨.polynomial 12,[73, 71, 3],⟨areaIndex (0,3,5),true,(329961/1000000)⟩⟩, .regular ⟨.polynomial 24,[21, 42, 56],⟨areaIndex (2,5,9),false,(38243/62500)⟩⟩,
   .regular ⟨.polynomial 14,[13],⟨areaIndex (0,1,3),false,(688939/1000000)⟩⟩, .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(64137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[1, 71, 78, 6, 3, 72],⟨areaIndex (3,5,7),true,(144141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[2, 72, 79, 7, 10, 69, 27],⟨areaIndex (5,7,9),false,(526523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[49, 58, 10, 72, 7, 57, 14],⟨areaIndex (7,8,9),true,(128007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[29, 15, 60, 2, 7, 85, 84],⟨areaIndex (0,1,7),true,(200877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[2, 1, 56, 58, 67, 66, 65],⟨areaIndex (3,4,8),true,(125853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 57, 59, 4, 64],⟨areaIndex (3,5,8),true,(148041/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(148041/1000000)⟩, ⟨areaIndex (3,4,8),true,(125853/1000000)⟩, ⟨areaIndex (0,1,7),true,(200877/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(128007/1000000)⟩, ⟨areaIndex (5,7,9),false,(526523/1000000)⟩, ⟨areaIndex (3,5,7),true,(144141/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(64137/500000)⟩, ⟨areaIndex (0,1,3),false,(688939/1000000)⟩, ⟨areaIndex (2,5,9),false,(38243/62500)⟩,
   ⟨areaIndex (0,3,5),true,(329961/1000000)⟩, ⟨areaIndex (0,1,3),true,(5763/15625)⟩, ⟨areaIndex (1,7,9),true,(33513/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[2, 84, 77],⟨areaIndex (0,1,3),true,(386877/1000000)⟩⟩, .regular ⟨.polynomial 19,[84, 83, 2],⟨areaIndex (0,3,4),true,(311853/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[85, 83, 2],⟨areaIndex (0,3,5),true,(334041/1000000)⟩⟩, .regular ⟨.polynomial 22,[63, 61, 6],⟨areaIndex (5,7,9),true,(314007/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 75, 83, 76, 12],⟨areaIndex (1,2,3),true,(65819/500000)⟩⟩, .regular ⟨.polynomial 3,[2, 82, 89, 83, 12],⟨areaIndex (3,5,7),true,(36173/250000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 71, 3, 80, 61],⟨areaIndex (0,5,9),true,(138917/1000000)⟩⟩, .regular ⟨.polynomial 6,[85, 65, 81, 7, 39],⟨areaIndex (1,5,8),true,(128281/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 66, 73, 68, 12],⟨areaIndex (3,5,8),true,(74069/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 5, 87, 36, 15, 72, 39],⟨areaIndex (1,7,9),true,(68243/500000)⟩⟩,
   .regular ⟨.polynomial 12,[93, 91, 1],⟨areaIndex (0,3,5),true,(167069/500000)⟩⟩, .regular ⟨.polynomial 14,[9],⟨areaIndex (0,1,3),false,(688147/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(688147/1000000)⟩, ⟨areaIndex (0,3,5),true,(167069/500000)⟩, ⟨areaIndex (1,7,9),true,(68243/500000)⟩,
   ⟨areaIndex (3,5,8),true,(74069/500000)⟩, ⟨areaIndex (1,5,8),true,(128281/1000000)⟩, ⟨areaIndex (0,5,9),true,(138917/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(36173/250000)⟩, ⟨areaIndex (1,2,3),true,(65819/500000)⟩, ⟨areaIndex (5,7,9),true,(314007/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(334041/1000000)⟩, ⟨areaIndex (0,3,4),true,(311853/1000000)⟩, ⟨areaIndex (0,1,3),true,(386877/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[7],⟨areaIndex (1,2,5),true,(65819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[1, 90, 97, 15, 100, 69],⟨areaIndex (0,7,9),false,(561813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[2, 91, 98, 16, 3, 92],⟨areaIndex (3,5,7),true,(18109/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[3, 92, 99, 17, 8, 89, 47],⟨areaIndex (5,7,9),false,(526069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[69, 78, 8, 92, 6, 77, 12],⟨areaIndex (7,8,9),true,(129183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[49, 13, 80, 2, 16, 105, 104],⟨areaIndex (0,1,7),true,(105117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[2, 1, 76, 78, 87, 86, 85],⟨areaIndex (3,4,8),true,(125881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 77, 79, 4, 84],⟨areaIndex (3,5,8),true,(74149/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 104, 97],⟨areaIndex (0,1,3),true,(198117/500000)⟩⟩, .regular ⟨.polynomial 19,[104, 103, 2],⟨areaIndex (0,3,4),true,(311881/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[105, 103, 2],⟨areaIndex (0,3,5),true,(167149/500000)⟩⟩, .regular ⟨.polynomial 22,[83, 81, 6],⟨areaIndex (5,7,9),true,(315183/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(315183/1000000)⟩, ⟨areaIndex (0,3,5),true,(167149/500000)⟩, ⟨areaIndex (0,3,4),true,(311881/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(198117/500000)⟩, ⟨areaIndex (3,5,8),true,(74149/500000)⟩, ⟨areaIndex (3,4,8),true,(125881/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(105117/500000)⟩, ⟨areaIndex (7,8,9),true,(129183/1000000)⟩, ⟨areaIndex (5,7,9),false,(526069/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(18109/125000)⟩, ⟨areaIndex (0,7,9),false,(561813/1000000)⟩, ⟨areaIndex (1,2,5),true,(65819/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[11, 95, 103, 96, 32],⟨areaIndex (1,2,3),true,(132149/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 102, 109, 103, 13],⟨areaIndex (3,5,7),true,(144893/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[114, 91, 3, 100, 81],⟨areaIndex (0,5,9),true,(69487/500000)⟩⟩, .regular ⟨.polynomial 6,[105, 85, 101, 7, 59],⟨areaIndex (1,5,8),true,(128353/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 86, 93, 88, 12],⟨areaIndex (3,5,8),true,(148301/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 5, 107, 56, 16, 92, 59],⟨areaIndex (1,7,9),true,(137179/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[113, 111, 1],⟨areaIndex (0,3,5),true,(334301/1000000)⟩⟩, .regular ⟨.polynomial 14,[9],⟨areaIndex (0,1,3),false,(688119/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [14, 18] ⟨areaIndex (0,1,9),true,(94777/1000000)⟩, .regular ⟨.polynomial 16,[8],⟨areaIndex (1,2,5),true,(132149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[2, 111, 118, 16, 1, 90],⟨areaIndex (0,7,9),false,(140391/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 112, 119, 17, 4, 113],⟨areaIndex (3,5,7),true,(1449/10000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(1449/10000)⟩, ⟨areaIndex (0,7,9),false,(140391/250000)⟩, ⟨areaIndex (1,2,5),true,(132149/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(94777/1000000)⟩, ⟨areaIndex (0,1,3),false,(688119/1000000)⟩, ⟨areaIndex (0,3,5),true,(334301/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(137179/1000000)⟩, ⟨areaIndex (3,5,8),true,(148301/1000000)⟩, ⟨areaIndex (1,5,8),true,(128353/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(69487/500000)⟩, ⟨areaIndex (3,5,7),true,(144893/1000000)⟩, ⟨areaIndex (1,2,3),true,(132149/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[4, 113, 120, 18, 9, 110, 68],⟨areaIndex (5,7,9),false,(526051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[90, 99, 9, 113, 7, 98, 13],⟨areaIndex (7,8,9),true,(64719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[70, 14, 101, 2, 17, 126, 5],⟨areaIndex (0,1,7),true,(214747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[2, 1, 97, 99, 108, 107, 106],⟨areaIndex (3,4,8),true,(62941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 98, 100, 4, 105],⟨areaIndex (3,5,8),true,(37077/250000)⟩⟩, .regular ⟨.polynomial 18,[2, 125, 118],⟨areaIndex (0,1,3),true,(400747/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[125, 124, 2],⟨areaIndex (0,3,4),true,(155941/500000)⟩⟩, .regular ⟨.polynomial 20,[126, 124, 2],⟨areaIndex (0,3,5),true,(83577/250000)⟩⟩,
   .regular ⟨.polynomial 22,[104, 102, 6],⟨areaIndex (5,7,9),true,(157719/500000)⟩⟩, .regular ⟨.polynomial 2,[11, 116, 124, 117, 53],⟨areaIndex (1,2,3),true,(132227/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 123, 130, 124, 14],⟨areaIndex (3,5,7),true,(144901/1000000)⟩⟩, .regular ⟨.polynomial 6,[125, 105, 121, 6, 79],⟨areaIndex (1,5,8),true,(32089/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(32089/250000)⟩, ⟨areaIndex (3,5,7),true,(144901/1000000)⟩, ⟨areaIndex (1,2,3),true,(132227/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(157719/500000)⟩, ⟨areaIndex (0,3,5),true,(83577/250000)⟩, ⟨areaIndex (0,3,4),true,(155941/500000)⟩,
   ⟨areaIndex (0,1,3),true,(400747/1000000)⟩, ⟨areaIndex (3,5,8),true,(37077/250000)⟩, ⟨areaIndex (3,4,8),true,(62941/500000)⟩,
   ⟨areaIndex (0,1,7),true,(214747/1000000)⟩, ⟨areaIndex (7,8,9),true,(64719/500000)⟩, ⟨areaIndex (5,7,9),false,(526051/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[2, 3, 126, 75, 14, 111, 78],⟨areaIndex (1,7,9),true,(27459/200000)⟩⟩, .regular ⟨.polynomial 14,[6],⟨areaIndex (0,1,3),false,(344059/500000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [11, 15] ⟨areaIndex (0,1,9),true,(3027/31250)⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (1,2,5),true,(132227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[2, 129, 136, 13, 1, 108],⟨areaIndex (0,7,9),false,(561281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[106, 115, 5, 129, 4, 114, 8],⟨areaIndex (7,8,9),true,(129489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[86, 9, 117, 7, 12, 142, 3],⟨areaIndex (0,1,7),true,(108519/500000)⟩⟩, .regular ⟨.polynomial 18,[0, 139, 132],⟨areaIndex (0,1,3),true,(201519/500000)⟩⟩,
   .regular ⟨.polynomial 22,[116, 114, 2],⟨areaIndex (5,7,9),true,(315489/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 128, 136, 129, 65],⟨areaIndex (1,2,3),true,(132239/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 1, 136, 85, 6, 121, 88],⟨areaIndex (1,7,9),true,(27463/200000)⟩⟩, .support 25 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [4, 6] ⟨areaIndex (0,1,9),true,(97957/1000000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(97957/1000000)⟩, ⟨areaIndex (1,7,9),true,(27463/200000)⟩, ⟨areaIndex (1,2,3),true,(132239/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(315489/1000000)⟩, ⟨areaIndex (0,1,3),true,(201519/500000)⟩, ⟨areaIndex (0,1,7),true,(108519/500000)⟩,
   ⟨areaIndex (7,8,9),true,(129489/1000000)⟩, ⟨areaIndex (0,7,9),false,(561281/1000000)⟩, ⟨areaIndex (1,2,5),true,(132227/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(3027/31250)⟩, ⟨areaIndex (0,1,3),false,(344059/500000)⟩, ⟨areaIndex (1,7,9),true,(27459/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(132239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[11, 138, 145, 6, 1, 117],⟨areaIndex (0,7,9),false,(561133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[115, 124, 14, 138, 3, 123, 5],⟨areaIndex (7,8,9),true,(129499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[95, 6, 126, 16, 7, 151, 3],⟨areaIndex (0,1,7),true,(218177/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 148, 141],⟨areaIndex (0,1,3),true,(404177/1000000)⟩⟩, .regular ⟨.polynomial 22,[125, 123, 2],⟨areaIndex (5,7,9),true,(315499/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 137, 145, 138, 74],⟨areaIndex (1,2,3),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 1, 145, 94, 6, 130, 97],⟨areaIndex (1,7,9),true,(68659/500000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [4, 6] ⟨areaIndex (0,1,9),true,(98503/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[19, 146, 153, 5, 0, 125],⟨areaIndex (0,7,9),false,(28053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[123, 132, 22, 146, 2, 131, 4],⟨areaIndex (7,8,9),true,(129501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[103, 5, 134, 24, 6, 159, 2],⟨areaIndex (0,1,7),true,(109369/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(109369/500000)⟩, ⟨areaIndex (7,8,9),true,(129501/1000000)⟩, ⟨areaIndex (0,7,9),false,(28053/50000)⟩,
   ⟨areaIndex (0,1,9),true,(98503/1000000)⟩, ⟨areaIndex (1,7,9),true,(68659/500000)⟩, ⟨areaIndex (1,2,3),true,(132241/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(315499/1000000)⟩, ⟨areaIndex (0,1,3),true,(404177/1000000)⟩, ⟨areaIndex (0,1,7),true,(218177/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129499/1000000)⟩, ⟨areaIndex (0,7,9),false,(561133/1000000)⟩, ⟨areaIndex (1,2,5),true,(132239/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[0, 156, 149],⟨areaIndex (0,1,3),true,(202369/500000)⟩⟩, .regular ⟨.polynomial 26,[137, 136, 2],⟨areaIndex (3,8,9),true,(315501/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[134, 132, 3],⟨areaIndex (5,7,9),true,(315501/1000000)⟩⟩, .regular ⟨.polynomial 27,[107, 138, 0],⟨areaIndex (3,5,7),false,(94659/250000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [4, 6] ⟨areaIndex (0,1,9),true,(24693/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[27, 154, 161, 5, 0, 133],⟨areaIndex (0,7,9),false,(561023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[110, 3, 141, 31, 5, 166, 1],⟨areaIndex (0,1,7),true,(219013/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 163, 156],⟨areaIndex (0,1,3),true,(405013/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [1, 2] ⟨areaIndex (0,1,9),true,(12363/125000)⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[113, 139, 7, 40, 1, 169, 0],⟨areaIndex (0,1,8),true,(4093/31250)⟩⟩,
   .regular ⟨.polynomial 28,[0, 164, 158],⟨areaIndex (0,1,4),true,(19811/62500)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (1,3,4),false,(42689/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(42689/62500)⟩, ⟨areaIndex (0,1,4),true,(19811/62500)⟩, ⟨areaIndex (0,1,8),true,(4093/31250)⟩,
   ⟨areaIndex (0,1,9),true,(12363/125000)⟩, ⟨areaIndex (0,1,3),true,(405013/1000000)⟩, ⟨areaIndex (0,1,7),true,(219013/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(561023/1000000)⟩, ⟨areaIndex (0,1,9),true,(24693/250000)⟩, ⟨areaIndex (3,5,7),false,(94659/250000)⟩,
   ⟨areaIndex (5,7,9),true,(315501/1000000)⟩, ⟨areaIndex (3,8,9),true,(315501/1000000)⟩, ⟨areaIndex (0,1,3),true,(202369/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(83577/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(42689/62500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(94659/250000)⟩, ⟨areaIndex (3,5,8),true,(37077/250000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmmStage1
