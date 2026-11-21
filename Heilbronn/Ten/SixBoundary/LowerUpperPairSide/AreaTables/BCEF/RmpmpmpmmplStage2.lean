module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpL-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmplStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(308727/500000)), ((21139/200000),(201211/500000)), ((137369/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(9193/20000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(695139/1000000)), ((212863/1000000),(493821/1000000)), ((80399/250000),(150123/250000)), ((552619/1000000),(219273/250000)), ((14231/20000),(1)), ((119863/1000000),(256579/500000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(32640229161/125000000000)⟩, ⟨areaIndex (3,5,9),false,(16279257/20000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(625863500453/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(94854323481/100000000000)⟩, ⟨areaIndex (1,5,8),false,(29375061947/50000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(831003563999/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(50674152589/250000000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(136418051/250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(173015228179/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (32640229161/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (16279257/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (625863500453/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94854323481/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (29375061947/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (831003563999/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (50674152589/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47585531699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (136418051/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (173015228179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 9 1 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 1 3 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 9 2 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(4,5,7),(4,5,8)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (3,4,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,4,9) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 1 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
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
   clause33_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 41, 26],⟨areaIndex (0,2,4),true,(71803/200000)⟩⟩, .regular ⟨.polynomial 1,[42, 41, 14],⟨areaIndex (0,4,9),true,(71803/200000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 33, 13],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 28, 22],⟨areaIndex (2,3,4),true,(48587/125000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 28, 34, 30, 7],⟨areaIndex (2,3,7),true,(80441/500000)⟩⟩, .regular ⟨.polynomial 5,[42, 45, 25, 48, 40, 3, 14],⟨areaIndex (1,4,7),true,(34963/250000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 41, 30, 43, 32, 42, 14],⟨areaIndex (4,5,7),true,(95863/500000)⟩⟩, .regular ⟨.polynomial 7,[53, 33, 42, 6, 51, 3, 14],⟨areaIndex (0,3,7),true,(2203/20000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 36, 32, 26, 34, 24, 11],⟨areaIndex (3,7,9),true,(22281/200000)⟩⟩, .regular ⟨.polynomial 9,[45, 21, 6, 28, 42, 23, 10],⟨areaIndex (1,4,8),true,(2082/15625)⟩⟩,
   .regular ⟨.polynomial 10,[40, 22, 33, 29, 38, 24, 11],⟨areaIndex (2,4,8),true,(30449/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 51, 2],⟨areaIndex (0,3,9),true,(62911/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(62911/200000)⟩, ⟨areaIndex (2,4,8),true,(30449/250000)⟩, ⟨areaIndex (1,4,8),true,(2082/15625)⟩,
   ⟨areaIndex (3,7,9),true,(22281/200000)⟩, ⟨areaIndex (0,3,7),true,(2203/20000)⟩, ⟨areaIndex (4,5,7),true,(95863/500000)⟩,
   ⟨areaIndex (1,4,7),true,(34963/250000)⟩, ⟨areaIndex (2,3,7),true,(80441/500000)⟩, ⟨areaIndex (2,3,4),true,(48587/125000)⟩,
   ⟨areaIndex (1,5,9),true,(281171/1000000)⟩, ⟨areaIndex (0,4,9),true,(71803/200000)⟩, ⟨areaIndex (0,2,4),true,(71803/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 47, 7],⟨areaIndex (1,2,3),true,(173441/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 7, 39],⟨areaIndex (1,2,4),true,(81463/250000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 3, 33],⟨areaIndex (2,3,4),true,(104373/250000)⟩⟩, .regular ⟨.polynomial 15,[41, 39, 8],⟨areaIndex (2,4,5),true,(188863/500000)⟩⟩,
   .regular ⟨.polynomial 16,[37],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 17 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [10, 17] ⟨areaIndex (5,7,8),true,(142787/1000000)⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(173441/500000)⟩⟩, .regular ⟨.polynomial 19,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(145627/250000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(311137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[32, 48, 63, 64, 10, 50, 40],⟨areaIndex (3,7,9),true,(13861/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[32, 0, 63, 15, 70, 10, 61],⟨areaIndex (1,2,7),true,(30749/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30749/250000)⟩, ⟨areaIndex (3,7,9),true,(13861/100000)⟩, ⟨areaIndex (2,3,4),false,(311137/500000)⟩,
   ⟨areaIndex (2,4,5),false,(145627/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(173441/500000)⟩,
   ⟨areaIndex (5,7,8),true,(142787/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),true,(188863/500000)⟩,
   ⟨areaIndex (2,3,4),true,(104373/250000)⟩, ⟨areaIndex (1,2,4),true,(81463/250000)⟩, ⟨areaIndex (1,2,3),true,(173441/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,4, true⟩,[32, 19, 59, 0, 10, 61],⟨areaIndex (1,4,7),true,(70187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[33, 20, 60, 1, 6, 61],⟨areaIndex (1,5,7),true,(76947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[30, 37, 57, 0, 16, 40, 38],⟨areaIndex (4,7,8),true,(48473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[5, 46, 16, 56, 55, 45],⟨areaIndex (3,8,9),true,(104779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 21, 52, 54, 13, 58],⟨areaIndex (2,3,7),true,(88727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[31, 41, 1, 48, 0, 55, 51],⟨areaIndex (2,7,8),true,(104317/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 45],⟨areaIndex (2,3,5),true,(704167/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 6, 57],⟨areaIndex (1,2,4),true,(35637/100000)⟩⟩,
   .regular ⟨.polynomial 23,[51, 47, 5],⟨areaIndex (3,4,7),true,(141473/500000)⟩⟩, .regular ⟨.polynomial 24,[52, 5, 45],⟨areaIndex (3,4,9),true,(290779/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[51, 49, 16],⟨areaIndex (3,5,7),true,(328787/1000000)⟩⟩, .regular ⟨.polynomial 4,[20, 59, 4, 61, 14],⟨areaIndex (2,3,7),true,(179077/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(179077/1000000)⟩, ⟨areaIndex (3,5,7),true,(328787/1000000)⟩, ⟨areaIndex (3,4,9),true,(290779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(141473/500000)⟩, ⟨areaIndex (1,2,4),true,(35637/100000)⟩, ⟨areaIndex (2,3,5),true,(704167/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(104317/1000000)⟩, ⟨areaIndex (2,3,7),true,(88727/500000)⟩, ⟨areaIndex (3,8,9),true,(104779/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48473/500000)⟩, ⟨areaIndex (1,5,7),true,(76947/500000)⟩, ⟨areaIndex (1,4,7),true,(70187/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[21, 59, 64, 20, 16],⟨areaIndex (2,4,9),true,(83577/500000)⟩⟩, .regular ⟨.polynomial 27,[66, 3, 65, 56, 15],⟨areaIndex (3,8,9),true,(13577/125000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 57, 75, 27, 16],⟨areaIndex (1,4,8),true,(160063/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 5, 2, 60, 17],⟨areaIndex (4,5,9),true,(100743/500000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 5, 76, 64, 20],⟨areaIndex (1,5,7),true,(187887/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 76, 65, 78, 67, 77, 49],⟨areaIndex (4,5,7),true,(51239/250000)⟩⟩,
   .regular ⟨.polynomial 31,[79, 66, 9, 23, 77, 26, 22],⟨areaIndex (1,4,7),true,(101447/500000)⟩⟩, .regular ⟨.polynomial 10,[12, 55, 66, 62, 71, 57, 26],⟨areaIndex (2,4,8),true,(31787/250000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 79, 8],⟨areaIndex (1,2,3),true,(395073/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 2, 71],⟨areaIndex (1,2,4),true,(41889/100000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 2, 65],⟨areaIndex (2,3,4),true,(105711/250000)⟩⟩, .regular ⟨.polynomial 15,[73, 71, 5],⟨areaIndex (2,4,5),true,(97739/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(97739/250000)⟩, ⟨areaIndex (2,3,4),true,(105711/250000)⟩, ⟨areaIndex (1,2,4),true,(41889/100000)⟩,
   ⟨areaIndex (1,2,3),true,(395073/1000000)⟩, ⟨areaIndex (2,4,8),true,(31787/250000)⟩, ⟨areaIndex (1,4,7),true,(101447/500000)⟩,
   ⟨areaIndex (4,5,7),true,(51239/250000)⟩, ⟨areaIndex (1,5,7),true,(187887/1000000)⟩, ⟨areaIndex (4,5,9),true,(100743/500000)⟩,
   ⟨areaIndex (1,4,8),true,(160063/1000000)⟩, ⟨areaIndex (3,8,9),true,(13577/125000)⟩, ⟨areaIndex (2,4,9),true,(83577/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[67, 10, 60],⟨areaIndex (3,4,9),true,(36827/125000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (3,4,9),false,(678651/1000000)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [8, 50] ⟨areaIndex (5,7,8),true,(477/3125)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(395073/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(144289/250000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(152261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[58, 65, 85, 13, 15, 68, 66],⟨areaIndex (4,7,8),true,(3983/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[1, 74, 11, 84, 83, 6],⟨areaIndex (3,8,9),true,(28063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 14, 80, 82, 10, 4],⟨areaIndex (1,2,7),true,(131157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 15, 81, 83, 10, 26],⟨areaIndex (2,3,7),true,(227/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[8, 70, 2, 77, 0, 84, 80],⟨areaIndex (2,7,8),true,(105141/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 74],⟨areaIndex (2,3,5),true,(704991/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(704991/1000000)⟩, ⟨areaIndex (2,7,8),true,(105141/1000000)⟩, ⟨areaIndex (2,3,7),true,(227/1250)⟩,
   ⟨areaIndex (1,2,7),true,(131157/1000000)⟩, ⟨areaIndex (3,8,9),true,(28063/250000)⟩, ⟨areaIndex (4,7,8),true,(3983/40000)⟩,
   ⟨areaIndex (2,3,4),false,(152261/250000)⟩, ⟨areaIndex (2,4,5),false,(144289/250000)⟩, ⟨areaIndex (1,2,5),true,(395073/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(477/3125)⟩, ⟨areaIndex (3,4,9),false,(678651/1000000)⟩, ⟨areaIndex (3,4,9),true,(36827/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[3, 17, 86],⟨areaIndex (1,2,4),true,(427051/1000000)⟩⟩, .regular ⟨.polynomial 23,[80, 76, 6],⟨areaIndex (3,4,7),true,(11423/40000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 6, 74],⟨areaIndex (3,4,9),true,(74563/250000)⟩⟩, .regular ⟨.polynomial 25,[80, 78, 12],⟨areaIndex (3,5,7),true,(4233/12500)⟩⟩,
   .regular ⟨.polynomial 34,[3, 88, 12, 90, 11],⟨areaIndex (1,2,7),true,(16559/125000)⟩⟩, .regular ⟨.polynomial 4,[18, 89, 5, 91, 12],⟨areaIndex (2,3,7),true,(181733/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 89, 94, 18, 46],⟨areaIndex (2,4,9),true,(42539/250000)⟩⟩, .regular ⟨.polynomial 27,[96, 4, 95, 86, 13],⟨areaIndex (3,8,9),true,(56731/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 87, 105, 24, 14],⟨areaIndex (1,4,8),true,(22391/125000)⟩⟩, .regular ⟨.polynomial 29,[21, 6, 2, 90, 15],⟨areaIndex (4,5,9),true,(43487/200000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 6, 106, 94, 50],⟨areaIndex (1,5,7),true,(13103/62500)⟩⟩, .regular ⟨.polynomial 6,[23, 106, 95, 108, 97, 107, 79],⟨areaIndex (4,5,7),true,(206729/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(206729/1000000)⟩, ⟨areaIndex (1,5,7),true,(13103/62500)⟩, ⟨areaIndex (4,5,9),true,(43487/200000)⟩,
   ⟨areaIndex (1,4,8),true,(22391/125000)⟩, ⟨areaIndex (3,8,9),true,(56731/500000)⟩, ⟨areaIndex (2,4,9),true,(42539/250000)⟩,
   ⟨areaIndex (2,3,7),true,(181733/1000000)⟩, ⟨areaIndex (1,2,7),true,(16559/125000)⟩, ⟨areaIndex (3,5,7),true,(4233/12500)⟩,
   ⟨areaIndex (3,4,9),true,(74563/250000)⟩, ⟨areaIndex (3,4,7),true,(11423/40000)⟩, ⟨areaIndex (1,2,4),true,(427051/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[109, 96, 10, 20, 107, 24, 52],⟨areaIndex (1,4,7),true,(220429/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 85, 96, 92, 101, 87, 56],⟨areaIndex (2,4,8),true,(63623/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 109, 8],⟨areaIndex (1,2,3),true,(81441/200000)⟩⟩, .regular ⟨.polynomial 13,[10, 2, 101],⟨areaIndex (1,2,4),true,(445901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 2, 95],⟨areaIndex (2,3,4),true,(211471/500000)⟩⟩, .regular ⟨.polynomial 15,[103, 101, 5],⟨areaIndex (2,4,5),true,(392729/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[97, 10, 90],⟨areaIndex (3,4,9),true,(149731/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (3,4,9),false,(331351/500000)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [8, 80] ⟨areaIndex (5,7,8),true,(153961/1000000)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(81441/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(288529/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(607271/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(607271/1000000)⟩, ⟨areaIndex (2,4,5),false,(288529/500000)⟩, ⟨areaIndex (1,2,5),true,(81441/200000)⟩,
   ⟨areaIndex (5,7,8),true,(153961/1000000)⟩, ⟨areaIndex (3,4,9),false,(331351/500000)⟩, ⟨areaIndex (3,4,9),true,(149731/500000)⟩,
   ⟨areaIndex (2,4,5),true,(392729/1000000)⟩, ⟨areaIndex (2,3,4),true,(211471/500000)⟩, ⟨areaIndex (1,2,4),true,(445901/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(81441/200000)⟩, ⟨areaIndex (2,4,8),true,(63623/500000)⟩, ⟨areaIndex (1,4,7),true,(220429/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[88, 95, 115, 13, 15, 98, 96],⟨areaIndex (4,7,8),true,(25361/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[1, 104, 11, 114, 113, 6],⟨areaIndex (3,8,9),true,(114197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 14, 110, 112, 10, 4],⟨areaIndex (1,2,7),true,(8593/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 15, 111, 113, 10, 27],⟨areaIndex (2,3,7),true,(9089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[8, 100, 2, 107, 0, 114, 110],⟨areaIndex (2,7,8),true,(52729/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 104],⟨areaIndex (2,3,5),true,(176327/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 17, 116],⟨areaIndex (1,2,4),true,(450917/1000000)⟩⟩, .regular ⟨.polynomial 23,[110, 106, 6],⟨areaIndex (3,4,7),true,(71861/250000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 6, 104],⟨areaIndex (3,4,9),true,(300197/1000000)⟩⟩, .regular ⟨.polynomial 25,[110, 108, 12],⟨areaIndex (3,5,7),true,(339961/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 118, 12, 120, 11],⟨areaIndex (1,2,7),true,(17287/125000)⟩⟩, .regular ⟨.polynomial 4,[18, 119, 5, 121, 12],⟨areaIndex (2,3,7),true,(181831/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(181831/1000000)⟩, ⟨areaIndex (1,2,7),true,(17287/125000)⟩, ⟨areaIndex (3,5,7),true,(339961/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(300197/1000000)⟩, ⟨areaIndex (3,4,7),true,(71861/250000)⟩, ⟨areaIndex (1,2,4),true,(450917/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(176327/250000)⟩, ⟨areaIndex (2,7,8),true,(52729/500000)⟩, ⟨areaIndex (2,3,7),true,(9089/50000)⟩,
   ⟨areaIndex (1,2,7),true,(8593/62500)⟩, ⟨areaIndex (3,8,9),true,(114197/1000000)⟩, ⟨areaIndex (4,7,8),true,(25361/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[19, 119, 124, 18, 76],⟨areaIndex (2,4,9),true,(2662/15625)⟩⟩, .regular ⟨.polynomial 27,[126, 4, 125, 116, 13],⟨areaIndex (3,8,9),true,(57221/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 117, 135, 24, 14],⟨areaIndex (1,4,8),true,(91697/500000)⟩⟩, .regular ⟨.polynomial 29,[21, 6, 2, 120, 15],⟨areaIndex (4,5,9),true,(220231/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 6, 136, 124, 80],⟨areaIndex (1,5,7),true,(214771/1000000)⟩⟩, .regular ⟨.polynomial 6,[23, 136, 125, 138, 127, 137, 109],⟨areaIndex (4,5,7),true,(103483/500000)⟩⟩,
   .regular ⟨.polynomial 31,[139, 126, 10, 20, 137, 24, 82],⟨areaIndex (1,4,7),true,(22527/100000)⟩⟩, .regular ⟨.polynomial 10,[13, 115, 126, 122, 131, 117, 86],⟨areaIndex (2,4,8),true,(127283/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 139, 8],⟨areaIndex (1,2,3),true,(413127/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 2, 131],⟨areaIndex (1,2,4),true,(228283/500000)⟩⟩,
   .regular ⟨.polynomial 14,[135, 2, 125],⟨areaIndex (2,3,4),true,(422979/1000000)⟩⟩, .regular ⟨.polynomial 15,[133, 131, 5],⟨areaIndex (2,4,5),true,(196483/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(196483/500000)⟩, ⟨areaIndex (2,3,4),true,(422979/1000000)⟩, ⟨areaIndex (1,2,4),true,(228283/500000)⟩,
   ⟨areaIndex (1,2,3),true,(413127/1000000)⟩, ⟨areaIndex (2,4,8),true,(127283/1000000)⟩, ⟨areaIndex (1,4,7),true,(22527/100000)⟩,
   ⟨areaIndex (4,5,7),true,(103483/500000)⟩, ⟨areaIndex (1,5,7),true,(214771/1000000)⟩, ⟨areaIndex (4,5,9),true,(220231/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(91697/500000)⟩, ⟨areaIndex (3,8,9),true,(57221/500000)⟩, ⟨areaIndex (2,4,9),true,(2662/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[127, 10, 120],⟨areaIndex (3,4,9),true,(150221/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (3,4,9),false,(329953/500000)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [8, 110] ⟨areaIndex (5,7,8),true,(154137/1000000)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(413127/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(577021/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(303517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[118, 125, 145, 13, 15, 128, 126],⟨areaIndex (4,7,8),true,(50931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[1, 134, 11, 144, 143, 6],⟨areaIndex (3,8,9),true,(114569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 14, 140, 142, 10, 4],⟨areaIndex (1,2,7),true,(14017/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 15, 141, 143, 10, 27],⟨areaIndex (2,3,7),true,(22731/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[8, 130, 2, 137, 0, 144, 140],⟨areaIndex (2,7,8),true,(105521/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 134],⟨areaIndex (2,3,5),true,(705371/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(705371/1000000)⟩, ⟨areaIndex (2,7,8),true,(105521/1000000)⟩, ⟨areaIndex (2,3,7),true,(22731/125000)⟩,
   ⟨areaIndex (1,2,7),true,(14017/100000)⟩, ⟨areaIndex (3,8,9),true,(114569/1000000)⟩, ⟨areaIndex (4,7,8),true,(50931/500000)⟩,
   ⟨areaIndex (2,3,4),false,(303517/500000)⟩, ⟨areaIndex (2,4,5),false,(577021/1000000)⟩, ⟨areaIndex (1,2,5),true,(413127/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(154137/1000000)⟩, ⟨areaIndex (3,4,9),false,(329953/500000)⟩, ⟨areaIndex (3,4,9),true,(150221/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[3, 17, 146],⟨areaIndex (1,2,4),true,(11461/25000)⟩⟩, .regular ⟨.polynomial 23,[140, 136, 6],⟨areaIndex (3,4,7),true,(143931/500000)⟩⟩,
   .regular ⟨.polynomial 24,[141, 6, 134],⟨areaIndex (3,4,9),true,(300569/1000000)⟩⟩, .regular ⟨.polynomial 25,[140, 138, 12],⟨areaIndex (3,5,7),true,(340137/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 148, 12, 150, 11],⟨areaIndex (1,2,7),true,(17559/125000)⟩⟩, .regular ⟨.polynomial 4,[18, 149, 5, 151, 12],⟨areaIndex (2,3,7),true,(181859/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 149, 154, 18, 106],⟨areaIndex (2,4,9),true,(42601/250000)⟩⟩, .regular ⟨.polynomial 27,[156, 4, 155, 146, 13],⟨areaIndex (3,8,9),true,(114611/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 147, 165, 24, 14],⟨areaIndex (1,4,8),true,(184651/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 6, 2, 150, 15],⟨areaIndex (4,5,9),true,(220681/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 6, 166, 154, 110],⟨areaIndex (1,5,7),true,(217071/1000000)⟩⟩, .regular ⟨.polynomial 6,[23, 166, 155, 168, 157, 167, 139],⟨areaIndex (4,5,7),true,(103499/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(103499/500000)⟩, ⟨areaIndex (1,5,7),true,(217071/1000000)⟩, ⟨areaIndex (4,5,9),true,(220681/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(184651/1000000)⟩, ⟨areaIndex (3,8,9),true,(114611/1000000)⟩, ⟨areaIndex (2,4,9),true,(42601/250000)⟩,
   ⟨areaIndex (2,3,7),true,(181859/1000000)⟩, ⟨areaIndex (1,2,7),true,(17559/125000)⟩, ⟨areaIndex (3,5,7),true,(340137/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(300569/1000000)⟩, ⟨areaIndex (3,4,7),true,(143931/500000)⟩, ⟨areaIndex (1,2,4),true,(11461/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[169, 156, 10, 20, 167, 24, 112],⟨areaIndex (1,4,7),true,(227361/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 145, 156, 152, 161, 147, 116],⟨areaIndex (2,4,8),true,(127291/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 169, 8],⟨areaIndex (1,2,3),true,(415331/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 2, 161],⟨areaIndex (1,2,4),true,(460833/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[165, 2, 155],⟨areaIndex (2,3,4),true,(422987/1000000)⟩⟩, .regular ⟨.polynomial 15,[163, 161, 5],⟨areaIndex (2,4,5),true,(196499/500000)⟩⟩,
   .regular ⟨.polynomial 32,[157, 10, 150],⟨areaIndex (3,4,9),true,(300611/1000000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (3,4,9),false,(10304/15625)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [8, 140] ⟨areaIndex (5,7,8),true,(154161/1000000)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(415331/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(577013/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(303501/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(303501/500000)⟩, ⟨areaIndex (2,4,5),false,(577013/1000000)⟩, ⟨areaIndex (1,2,5),true,(415331/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(154161/1000000)⟩, ⟨areaIndex (3,4,9),false,(10304/15625)⟩, ⟨areaIndex (3,4,9),true,(300611/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(196499/500000)⟩, ⟨areaIndex (2,3,4),true,(422987/1000000)⟩, ⟨areaIndex (1,2,4),true,(460833/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(415331/1000000)⟩, ⟨areaIndex (2,4,8),true,(127291/1000000)⟩, ⟨areaIndex (1,4,7),true,(227361/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[148, 155, 175, 13, 15, 158, 156],⟨areaIndex (4,7,8),true,(20397/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[1, 164, 11, 174, 173, 6],⟨areaIndex (3,8,9),true,(114631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 14, 170, 172, 10, 4],⟨areaIndex (1,2,7),true,(28243/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 15, 171, 173, 10, 27],⟨areaIndex (2,3,7),true,(90931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[8, 160, 2, 167, 0, 174, 170],⟨areaIndex (2,7,8),true,(105531/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 164],⟨areaIndex (2,3,5),true,(705381/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 17, 176],⟨areaIndex (1,2,4),true,(57697/125000)⟩⟩, .regular ⟨.polynomial 23,[170, 166, 6],⟨areaIndex (3,4,7),true,(57597/200000)⟩⟩,
   .regular ⟨.polynomial 24,[171, 6, 164],⟨areaIndex (3,4,9),true,(300631/1000000)⟩⟩, .regular ⟨.polynomial 25,[170, 168, 12],⟨areaIndex (3,5,7),true,(340161/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 178, 12, 180, 11],⟨areaIndex (1,2,7),true,(28267/200000)⟩⟩, .regular ⟨.polynomial 4,[18, 179, 5, 181, 12],⟨areaIndex (2,3,7),true,(22733/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(22733/125000)⟩, ⟨areaIndex (1,2,7),true,(28267/200000)⟩, ⟨areaIndex (3,5,7),true,(340161/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(300631/1000000)⟩, ⟨areaIndex (3,4,7),true,(57597/200000)⟩, ⟨areaIndex (1,2,4),true,(57697/125000)⟩,
   ⟨areaIndex (2,3,5),true,(705381/1000000)⟩, ⟨areaIndex (2,7,8),true,(105531/1000000)⟩, ⟨areaIndex (2,3,7),true,(90931/500000)⟩,
   ⟨areaIndex (1,2,7),true,(28243/200000)⟩, ⟨areaIndex (3,8,9),true,(114631/1000000)⟩, ⟨areaIndex (4,7,8),true,(20397/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[19, 179, 184, 18, 136],⟨areaIndex (2,4,9),true,(17041/100000)⟩⟩, .regular ⟨.polynomial 27,[186, 4, 185, 176, 13],⟨areaIndex (3,8,9),true,(57319/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 177, 195, 24, 14],⟨areaIndex (1,4,8),true,(46287/250000)⟩⟩, .regular ⟨.polynomial 29,[21, 6, 2, 180, 15],⟨areaIndex (4,5,9),true,(220749/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 6, 196, 184, 140],⟨areaIndex (1,5,7),true,(54477/250000)⟩⟩, .regular ⟨.polynomial 6,[23, 196, 185, 198, 187, 197, 169],⟨areaIndex (4,5,7),true,(103501/500000)⟩⟩,
   .regular ⟨.polynomial 31,[199, 186, 10, 20, 197, 24, 142],⟨areaIndex (1,4,7),true,(5703/25000)⟩⟩, .regular ⟨.polynomial 10,[13, 175, 186, 182, 191, 177, 146],⟨areaIndex (2,4,8),true,(31823/250000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 199, 8],⟨areaIndex (1,2,3),true,(416199/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 2, 191],⟨areaIndex (1,2,4),true,(92491/200000)⟩⟩,
   .regular ⟨.polynomial 14,[195, 2, 185],⟨areaIndex (2,3,4),true,(105747/250000)⟩⟩, .regular ⟨.polynomial 15,[193, 191, 5],⟨areaIndex (2,4,5),true,(196501/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(196501/500000)⟩, ⟨areaIndex (2,3,4),true,(105747/250000)⟩, ⟨areaIndex (1,2,4),true,(92491/200000)⟩,
   ⟨areaIndex (1,2,3),true,(416199/1000000)⟩, ⟨areaIndex (2,4,8),true,(31823/250000)⟩, ⟨areaIndex (1,4,7),true,(5703/25000)⟩,
   ⟨areaIndex (4,5,7),true,(103501/500000)⟩, ⟨areaIndex (1,5,7),true,(54477/250000)⟩, ⟨areaIndex (4,5,9),true,(220749/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(46287/250000)⟩, ⟨areaIndex (3,8,9),true,(57319/500000)⟩, ⟨areaIndex (2,4,9),true,(17041/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[187, 10, 180],⟨areaIndex (3,4,9),true,(150319/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (3,4,9),false,(164847/250000)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [8, 170] ⟨areaIndex (5,7,8),true,(38541/250000)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(416199/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(144253/250000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(303499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[178, 185, 205, 13, 15, 188, 186],⟨areaIndex (4,7,8),true,(51017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[1, 194, 11, 204, 203, 6],⟨areaIndex (3,8,9),true,(114641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 14, 200, 202, 10, 4],⟨areaIndex (1,2,7),true,(141617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 15, 201, 203, 10, 27],⟨areaIndex (2,3,7),true,(36373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 16, 202, 204, 5],⟨areaIndex (4,5,7),false,(97753/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[9, 191, 3, 198, 1, 205, 201],⟨areaIndex (2,7,8),true,(105533/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(105533/1000000)⟩, ⟨areaIndex (4,5,7),false,(97753/250000)⟩, ⟨areaIndex (2,3,7),true,(36373/200000)⟩,
   ⟨areaIndex (1,2,7),true,(141617/1000000)⟩, ⟨areaIndex (3,8,9),true,(114641/1000000)⟩, ⟨areaIndex (4,7,8),true,(51017/500000)⟩,
   ⟨areaIndex (2,3,4),false,(303499/500000)⟩, ⟨areaIndex (2,4,5),false,(144253/250000)⟩, ⟨areaIndex (1,2,5),true,(416199/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(38541/250000)⟩, ⟨areaIndex (3,4,9),false,(164847/250000)⟩, ⟨areaIndex (3,4,9),true,(150319/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[0, 195],⟨areaIndex (2,3,5),true,(705383/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 18, 207],⟨areaIndex (1,2,4),true,(462737/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[201, 197, 7],⟨areaIndex (3,4,7),true,(144017/500000)⟩⟩, .regular ⟨.polynomial 24,[202, 7, 195],⟨areaIndex (3,4,9),true,(300641/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 199, 13],⟨areaIndex (3,5,7),true,(85041/250000)⟩⟩, .regular ⟨.polynomial 34,[3, 209, 13, 211, 12],⟨areaIndex (1,2,7),true,(70831/500000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 209, 214, 18, 166],⟨areaIndex (2,4,9),true,(170411/1000000)⟩⟩, .regular ⟨.polynomial 27,[216, 3, 215, 206, 13],⟨areaIndex (3,8,9),true,(57321/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 207, 225, 24, 14],⟨areaIndex (1,4,8),true,(11583/62500)⟩⟩, .regular ⟨.polynomial 29,[21, 5, 2, 210, 15],⟨areaIndex (4,5,9),true,(220759/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 5, 226, 214, 170],⟨areaIndex (1,5,7),true,(43647/200000)⟩⟩, .regular ⟨.polynomial 6,[23, 226, 215, 228, 217, 227, 199],⟨areaIndex (4,5,7),true,(207003/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(207003/1000000)⟩, ⟨areaIndex (1,5,7),true,(43647/200000)⟩, ⟨areaIndex (4,5,9),true,(220759/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(11583/62500)⟩, ⟨areaIndex (3,8,9),true,(57321/500000)⟩, ⟨areaIndex (2,4,9),true,(170411/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(70831/500000)⟩, ⟨areaIndex (3,5,7),true,(85041/250000)⟩, ⟨areaIndex (3,4,9),true,(300641/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(144017/500000)⟩, ⟨areaIndex (1,2,4),true,(462737/1000000)⟩, ⟨areaIndex (2,3,5),true,(705383/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[229, 216, 9, 20, 227, 24, 172],⟨areaIndex (1,4,7),true,(228419/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 228, 15],⟨areaIndex (1,2,3),true,(416527/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 1, 220],⟨areaIndex (1,2,4),true,(463081/1000000)⟩⟩, .regular ⟨.polynomial 15,[221, 219, 3],⟨areaIndex (2,4,5),true,(393003/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[215, 8, 208],⟨areaIndex (3,4,9),true,(150321/500000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (3,4,9),false,(329689/500000)⟩⟩,
   .support 17 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [6, 198] ⟨areaIndex (5,7,8),true,(30833/200000)⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(416527/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(606997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[205, 212, 232, 10, 12, 215, 213],⟨areaIndex (4,7,8),true,(25513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[1, 221, 38, 231, 1],⟨areaIndex (2,4,8),false,(311301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[2, 222, 39, 232, 231, 6],⟨areaIndex (3,8,9),true,(114643/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(114643/1000000)⟩, ⟨areaIndex (2,4,8),false,(311301/1000000)⟩, ⟨areaIndex (4,7,8),true,(25513/250000)⟩,
   ⟨areaIndex (2,3,4),false,(606997/1000000)⟩, ⟨areaIndex (1,2,5),true,(416527/1000000)⟩, ⟨areaIndex (5,7,8),true,(30833/200000)⟩,
   ⟨areaIndex (3,4,9),false,(329689/500000)⟩, ⟨areaIndex (3,4,9),true,(150321/500000)⟩, ⟨areaIndex (2,4,5),true,(393003/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(463081/1000000)⟩, ⟨areaIndex (1,2,3),true,(416527/1000000)⟩, ⟨areaIndex (1,4,7),true,(228419/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[184, 19, 228, 26, 4, 240],⟨areaIndex (1,5,7),true,(109179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[32, 13, 229, 231, 10, 5],⟨areaIndex (1,2,7),true,(14177/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[8, 218, 2, 225, 25, 10, 229],⟨areaIndex (2,5,8),true,(358959/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 14, 233],⟨areaIndex (1,2,4),true,(463189/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[227, 223, 6],⟨areaIndex (3,4,7),true,(72013/250000)⟩⟩, .regular ⟨.polynomial 25,[226, 224, 10],⟨areaIndex (3,5,7),true,(68033/200000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 234, 10, 236, 37],⟨areaIndex (1,2,7),true,(35447/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 230, 248, 47, 10],⟨areaIndex (1,4,8),true,(92699/500000)⟩⟩,
   .regular ⟨.polynomial 31,[249, 236, 3, 12, 247, 16, 192],⟨areaIndex (1,4,7),true,(228531/1000000)⟩⟩, .regular ⟨.polynomial 12,[2, 248, 35],⟨areaIndex (1,2,3),true,(416653/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 1, 240],⟨areaIndex (1,2,4),true,(463319/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (1,2,5),true,(416653/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(416653/1000000)⟩, ⟨areaIndex (1,2,4),true,(463319/1000000)⟩, ⟨areaIndex (1,2,3),true,(416653/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(228531/1000000)⟩, ⟨areaIndex (1,4,8),true,(92699/500000)⟩, ⟨areaIndex (1,2,7),true,(35447/250000)⟩,
   ⟨areaIndex (3,5,7),true,(68033/200000)⟩, ⟨areaIndex (3,4,7),true,(72013/250000)⟩, ⟨areaIndex (1,2,4),true,(463189/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(358959/1000000)⟩, ⟨areaIndex (1,2,7),true,(14177/100000)⟩, ⟨areaIndex (1,5,7),true,(109179/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[220, 227, 247, 11, 4, 230, 228],⟨areaIndex (4,7,8),true,(102059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[197, 7, 241, 39, 1, 253],⟨areaIndex (1,5,7),true,(109203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[45, 26, 242, 244, 3, 2],⟨areaIndex (1,2,7),true,(141829/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 6, 245],⟨areaIndex (1,2,4),true,(1448/3125)⟩⟩,
   .regular ⟨.polynomial 23,[239, 235, 3],⟨areaIndex (3,4,7),true,(288059/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 245, 5, 247, 48],⟨areaIndex (1,2,7),true,(35459/250000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 241, 259, 58, 21],⟨areaIndex (1,4,8),true,(11589/62500)⟩⟩, .regular ⟨.polynomial 31,[260, 247, 2, 7, 258, 27, 203],⟨areaIndex (1,4,7),true,(114287/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 259, 46],⟨areaIndex (1,2,3),true,(416701/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 1, 251],⟨areaIndex (1,2,4),true,(46341/100000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (1,2,5),true,(416701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[231, 238, 258, 9, 4, 241, 239],⟨areaIndex (4,7,8),true,(102061/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(102061/1000000)⟩, ⟨areaIndex (1,2,5),true,(416701/1000000)⟩, ⟨areaIndex (1,2,4),true,(46341/100000)⟩,
   ⟨areaIndex (1,2,3),true,(416701/1000000)⟩, ⟨areaIndex (1,4,7),true,(114287/500000)⟩, ⟨areaIndex (1,4,8),true,(11589/62500)⟩,
   ⟨areaIndex (1,2,7),true,(35459/250000)⟩, ⟨areaIndex (3,4,7),true,(288059/1000000)⟩, ⟨areaIndex (1,2,4),true,(1448/3125)⟩,
   ⟨areaIndex (1,2,7),true,(141829/1000000)⟩, ⟨areaIndex (1,5,7),true,(109203/500000)⟩, ⟨areaIndex (4,7,8),true,(102059/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[55, 36, 252, 254, 2, 1],⟨areaIndex (1,2,7),true,(35463/250000)⟩⟩, .regular ⟨.polynomial 22,[0, 5, 255],⟨areaIndex (1,2,4),true,(231713/500000)⟩⟩,
   .regular ⟨.polynomial 23,[249, 245, 2],⟨areaIndex (3,4,7),true,(288061/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 255, 4, 257, 58],⟨areaIndex (1,2,7),true,(70927/500000)⟩⟩,
   .regular ⟨.polynomial 31,[269, 256, 1, 5, 267, 36, 212],⟨areaIndex (1,4,7),true,(228591/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 268, 55],⟨areaIndex (1,2,3),true,(416719/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 1, 260],⟨areaIndex (1,2,4),true,(92689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[215, 252, 28, 264, 1, 241],⟨areaIndex (1,3,8),false,(454039/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(454039/1000000)⟩, ⟨areaIndex (1,2,4),true,(92689/200000)⟩, ⟨areaIndex (1,2,3),true,(416719/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(228591/1000000)⟩, ⟨areaIndex (1,2,7),true,(70927/500000)⟩, ⟨areaIndex (3,4,7),true,(288061/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(231713/500000)⟩, ⟨areaIndex (1,2,7),true,(35463/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(416719/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(92689/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,4),true,(136418051/250000000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),false,(454039/1000000)⟩, ⟨areaIndex (1,5,8),false,(29375061947/50000000000)⟩, ⟨areaIndex (2,3,4),true,(105747/250000)⟩,
   ⟨areaIndex (2,3,4),false,(606997/1000000)⟩, ⟨areaIndex (2,3,5),true,(705383/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(393003/1000000)⟩, ⟨areaIndex (2,4,5),false,(144253/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(31823/250000)⟩, ⟨areaIndex (2,4,8),false,(311301/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,7),true,(207003/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(97753/250000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(32640229161/125000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmplStage2
