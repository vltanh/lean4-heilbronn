module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(671087/1000000)), ((21139/200000),(201211/500000)), ((472767/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((244223/1000000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((409629/1000000),(881851/1000000)), ((9469/50000),(683183/1000000)), ((21133/200000),(634533/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(576903/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(956032669/1000000000)⟩, ⟨areaIndex (1,4,9),false,(27428144323/31250000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(380698132923/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(879062474801/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(383011790643/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956032669/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27428144323/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (380698132923/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (879062474801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (383011790643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 3 4 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 1 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (4,5,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 8 1 2 3 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 7 0 1 2 3

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .fan (0,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,3,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 43, 15],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 44, 41],⟨areaIndex (4,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[55, 44, 53, 49, 11],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 2,[48, 45, 47, 46, 11],⟨areaIndex (0,8,9),true,(59423/500000)⟩⟩,
   .regular ⟨.polynomial 3,[57, 41, 54, 43, 15],⟨areaIndex (1,2,5),true,(107451/1000000)⟩⟩, .regular ⟨.polynomial 4,[44, 28, 42, 36, 5],⟨areaIndex (1,3,4),true,(204007/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[43, 35, 42, 36, 11],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 6,[52, 22, 50, 26, 6],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 35, 50, 46, 9],⟨areaIndex (0,2,9),true,(106163/1000000)⟩⟩, .regular ⟨.polynomial 8,[51, 21, 5, 25, 7],⟨areaIndex (0,7,9),true,(13613/125000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 4, 26, 47, 27, 46, 13],⟨areaIndex (4,5,7),true,(3597/25000)⟩⟩, .regular ⟨.polynomial 10,[57, 43, 32, 60, 53, 47, 18],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(125947/1000000)⟩, ⟨areaIndex (4,5,7),true,(3597/25000)⟩, ⟨areaIndex (0,7,9),true,(13613/125000)⟩,
   ⟨areaIndex (0,2,9),true,(106163/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩,
   ⟨areaIndex (1,3,4),true,(204007/1000000)⟩, ⟨areaIndex (1,2,5),true,(107451/1000000)⟩, ⟨areaIndex (0,8,9),true,(59423/500000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (4,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 32, 54, 48, 9, 34, 13],⟨areaIndex (0,3,7),true,(113973/1000000)⟩⟩, .regular ⟨.polynomial 12,[52, 31, 43, 47, 8, 5, 17],⟨areaIndex (2,4,8),true,(102469/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[53, 27, 51, 38, 9, 34, 14],⟨areaIndex (1,7,9),true,(24137/250000)⟩⟩, .regular ⟨.polynomial 14,[60, 58, 7],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 6, 36],⟨areaIndex (0,3,9),true,(315877/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 33, 30],⟨areaIndex (4,5,9),true,(8247/25000)⟩⟩,
   .regular ⟨.polynomial 17,[45],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(16753/25000)⟩⟩,
   .regular ⟨.polynomial 19,[43],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 20,[60],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 21,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[31, 15, 66, 68, 6, 65],⟨areaIndex (0,8,9),true,(2467/20000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(2467/20000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(16753/25000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (4,5,9),true,(8247/25000)⟩, ⟨areaIndex (0,3,9),true,(315877/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩,
   ⟨areaIndex (1,7,9),true,(24137/250000)⟩, ⟨areaIndex (2,4,8),true,(102469/1000000)⟩, ⟨areaIndex (0,3,7),true,(113973/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[31, 44, 14, 11, 77, 63, 62],⟨areaIndex (1,2,7),true,(118733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[28, 45, 10, 61, 76, 9, 67],⟨areaIndex (0,4,7),true,(167539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[29, 46, 11, 62, 74, 71, 2],⟨areaIndex (0,7,8),true,(97009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[30, 47, 12, 63, 62, 50, 9],⟨areaIndex (4,5,7),true,(37217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[30, 46, 61, 62, 3, 56, 54],⟨areaIndex (2,7,8),true,(14417/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[31, 47, 62, 63, 65, 51, 22],⟨areaIndex (3,7,8),true,(101567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[31, 46, 15, 18, 8, 11, 10],⟨areaIndex (2,5,7),false,(607741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 49, 56, 17, 84, 82, 81],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 46, 3, 57, 63, 55, 54],⟨areaIndex (3,4,8),true,(60731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 47, 4, 58, 63, 26],⟨areaIndex (3,5,8),true,(132859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[13, 47, 54, 27, 73, 12, 72],⟨areaIndex (1,2,7),true,(136951/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 47],⟨areaIndex (0,4,9),true,(696859/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(696859/1000000)⟩, ⟨areaIndex (1,2,7),true,(136951/1000000)⟩, ⟨areaIndex (3,5,8),true,(132859/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(60731/500000)⟩, ⟨areaIndex (0,1,8),true,(116991/1000000)⟩, ⟨areaIndex (2,5,7),false,(607741/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(101567/1000000)⟩, ⟨areaIndex (2,7,8),true,(14417/125000)⟩, ⟨areaIndex (4,5,7),true,(37217/250000)⟩,
   ⟨areaIndex (0,7,8),true,(97009/1000000)⟩, ⟨areaIndex (0,4,7),true,(167539/500000)⟩, ⟨areaIndex (1,2,7),true,(118733/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[6, 50],⟨areaIndex (2,3,5),true,(701417/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 80, 71],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 81, 5],⟨areaIndex (0,3,4),true,(153731/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 75, 68],⟨areaIndex (1,2,3),true,(322951/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[65, 11, 54],⟨areaIndex (2,5,7),true,(37667/125000)⟩⟩, .regular ⟨.polynomial 28,[13, 57, 54],⟨areaIndex (4,5,9),true,(83717/250000)⟩⟩,
   .regular ⟨.polynomial 1,[95, 6, 4, 33, 51],⟨areaIndex (0,1,9),true,(11/100)⟩⟩, .regular ⟨.polynomial 4,[3, 66, 80, 74, 20],⟨areaIndex (1,3,4),true,(109771/500000)⟩⟩,
   .regular ⟨.polynomial 5,[81, 73, 80, 7, 49],⟨areaIndex (3,5,7),true,(175209/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 11, 82, 70, 22],⟨areaIndex (1,5,8),true,(103011/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 73, 10, 84, 47],⟨areaIndex (0,2,9),true,(27201/250000)⟩⟩, .regular ⟨.polynomial 30,[7, 88, 10, 15, 25, 92, 51],⟨areaIndex (0,2,8),true,(139411/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(139411/1000000)⟩, ⟨areaIndex (0,2,9),true,(27201/250000)⟩, ⟨areaIndex (1,5,8),true,(103011/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(175209/1000000)⟩, ⟨areaIndex (1,3,4),true,(109771/500000)⟩, ⟨areaIndex (0,1,9),true,(11/100)⟩,
   ⟨areaIndex (4,5,9),true,(83717/250000)⟩, ⟨areaIndex (2,5,7),true,(37667/125000)⟩, ⟨areaIndex (1,2,3),true,(322951/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(153731/500000)⟩, ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (2,3,5),true,(701417/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[61, 4, 64, 85, 6, 84, 51],⟨areaIndex (4,5,7),true,(153313/1000000)⟩⟩, .regular ⟨.polynomial 31,[102, 71, 9, 23, 101, 77, 59],⟨areaIndex (1,4,7),true,(151057/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 68, 13, 84, 28, 17, 54],⟨areaIndex (2,4,8),true,(32609/250000)⟩⟩, .regular ⟨.polynomial 13,[11, 64, 88, 75, 29, 71, 28],⟨areaIndex (1,7,9),true,(15483/125000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 68, 65],⟨areaIndex (4,5,9),true,(339313/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(660687/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,2,5),true,(322951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[60, 84, 91, 20, 23, 7, 100],⟨areaIndex (0,7,8),true,(51217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[59, 76, 4, 92, 18, 17, 20],⟨areaIndex (0,4,7),true,(88953/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[59, 75, 11, 91, 22, 85, 16],⟨areaIndex (2,7,8),true,(59807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[60, 76, 12, 92, 94, 80, 13],⟨areaIndex (3,7,8),true,(12709/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[60, 75, 7, 9, 4, 40, 5],⟨areaIndex (2,5,7),false,(120001/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(120001/200000)⟩, ⟨areaIndex (3,7,8),true,(12709/125000)⟩, ⟨areaIndex (2,7,8),true,(59807/500000)⟩,
   ⟨areaIndex (0,4,7),true,(88953/250000)⟩, ⟨areaIndex (0,7,8),true,(51217/500000)⟩, ⟨areaIndex (1,2,5),true,(322951/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(660687/1000000)⟩, ⟨areaIndex (4,5,9),true,(339313/1000000)⟩, ⟨areaIndex (1,7,9),true,(15483/125000)⟩,
   ⟨areaIndex (2,4,8),true,(32609/250000)⟩, ⟨areaIndex (1,4,7),true,(151057/1000000)⟩, ⟨areaIndex (4,5,7),true,(153313/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[41, 78, 85, 9, 113, 22, 110],⟨areaIndex (0,1,8),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 75, 3, 86, 92, 84, 83],⟨areaIndex (3,4,8),true,(121829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 76, 4, 87, 25, 17],⟨areaIndex (3,5,8),true,(1087/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[42, 76, 83, 18, 23, 8, 101],⟨areaIndex (1,2,7),true,(147337/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [26, 72] ⟨areaIndex (0,1,3),true,(178263/1000000)⟩, .regular ⟨.polynomial 22,[9, 77],⟨areaIndex (0,4,9),true,(175571/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 80],⟨areaIndex (2,3,5),true,(350761/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 110, 101],⟨areaIndex (0,1,4),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 111, 6],⟨areaIndex (0,3,4),true,(307829/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 105, 98],⟨areaIndex (1,2,3),true,(333337/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[95, 12, 84],⟨areaIndex (2,5,7),true,(152807/500000)⟩⟩, .regular ⟨.polynomial 1,[124, 5, 3, 24, 80],⟨areaIndex (0,1,9),true,(55931/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(55931/500000)⟩, ⟨areaIndex (2,5,7),true,(152807/500000)⟩, ⟨areaIndex (1,2,3),true,(333337/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(307829/1000000)⟩, ⟨areaIndex (0,1,4),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(350761/500000)⟩,
   ⟨areaIndex (0,4,9),true,(175571/250000)⟩, ⟨areaIndex (0,1,3),true,(178263/1000000)⟩, ⟨areaIndex (1,2,7),true,(147337/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1087/8000)⟩, ⟨areaIndex (3,4,8),true,(121829/1000000)⟩, ⟨areaIndex (0,1,8),true,(60043/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[2, 95, 109, 103, 49],⟨areaIndex (1,3,4),true,(220607/1000000)⟩⟩, .regular ⟨.polynomial 5,[110, 102, 109, 6, 78],⟨areaIndex (3,5,7),true,(175223/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 11, 111, 99, 51],⟨areaIndex (1,5,8),true,(110523/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 102, 9, 113, 76],⟨areaIndex (0,2,9),true,(109971/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 117, 9, 15, 21, 121, 80],⟨areaIndex (0,2,8),true,(146719/1000000)⟩⟩, .regular ⟨.polynomial 9,[90, 4, 93, 114, 24, 113, 80],⟨areaIndex (4,5,7),true,(154041/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[131, 100, 8, 21, 13, 106, 88],⟨areaIndex (1,4,7),true,(8181/50000)⟩⟩, .regular ⟨.polynomial 12,[9, 97, 12, 113, 24, 17, 83],⟨areaIndex (2,4,8),true,(34233/250000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 93, 117, 104, 25, 100, 57],⟨areaIndex (1,7,9),true,(32359/250000)⟩⟩, .regular ⟨.polynomial 16,[3, 97, 94],⟨areaIndex (4,5,9),true,(340041/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(659959/1000000)⟩⟩, .regular ⟨.polynomial 20,[13],⟨areaIndex (1,2,5),true,(333337/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(333337/1000000)⟩, ⟨areaIndex (2,5,9),false,(659959/1000000)⟩, ⟨areaIndex (4,5,9),true,(340041/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(32359/250000)⟩, ⟨areaIndex (2,4,8),true,(34233/250000)⟩, ⟨areaIndex (1,4,7),true,(8181/50000)⟩,
   ⟨areaIndex (4,5,7),true,(154041/1000000)⟩, ⟨areaIndex (0,2,8),true,(146719/1000000)⟩, ⟨areaIndex (0,2,9),true,(109971/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(110523/1000000)⟩, ⟨areaIndex (3,5,7),true,(175223/1000000)⟩, ⟨areaIndex (1,3,4),true,(220607/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[89, 113, 120, 20, 23, 7, 129],⟨areaIndex (0,7,8),true,(25957/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[88, 105, 4, 121, 17, 16, 19],⟨areaIndex (0,4,7),true,(358749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[88, 104, 11, 120, 22, 114, 15],⟨areaIndex (2,7,8),true,(121161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[89, 105, 12, 121, 123, 109, 13],⟨areaIndex (3,7,8),true,(101673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[89, 104, 7, 9, 4, 69, 5],⟨areaIndex (2,5,7),false,(119581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[70, 107, 114, 9, 142, 21, 139],⟨areaIndex (0,1,8),true,(24097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 104, 3, 115, 121, 113, 112],⟨areaIndex (3,4,8),true,(121931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 105, 4, 116, 24, 17],⟨areaIndex (3,5,8),true,(136371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[71, 105, 112, 18, 22, 8, 130],⟨areaIndex (1,2,7),true,(149791/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [25, 101] ⟨areaIndex (0,1,3),true,(45021/250000)⟩,
   .regular ⟨.polynomial 22,[9, 106],⟨areaIndex (0,4,9),true,(351839/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 109],⟨areaIndex (2,3,5),true,(701523/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(701523/1000000)⟩, ⟨areaIndex (0,4,9),true,(351839/500000)⟩, ⟨areaIndex (0,1,3),true,(45021/250000)⟩,
   ⟨areaIndex (1,2,7),true,(149791/1000000)⟩, ⟨areaIndex (3,5,8),true,(136371/1000000)⟩, ⟨areaIndex (3,4,8),true,(121931/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(24097/200000)⟩, ⟨areaIndex (2,5,7),false,(119581/200000)⟩, ⟨areaIndex (3,7,8),true,(101673/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(121161/1000000)⟩, ⟨areaIndex (0,4,7),true,(358749/1000000)⟩, ⟨areaIndex (0,7,8),true,(25957/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[6, 139, 130],⟨areaIndex (0,1,4),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 25,[142, 140, 6],⟨areaIndex (0,3,4),true,(307931/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 134, 127],⟨areaIndex (1,2,3),true,(335791/1000000)⟩⟩, .regular ⟨.polynomial 27,[124, 12, 113],⟨areaIndex (2,5,7),true,(307161/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[153, 5, 3, 24, 109],⟨areaIndex (0,1,9),true,(7029/62500)⟩⟩, .regular ⟨.polynomial 4,[2, 124, 138, 132, 78],⟨areaIndex (1,3,4),true,(220859/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 10, 139, 127, 79],⟨areaIndex (1,5,8),true,(112261/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 130, 8, 141, 104],⟨areaIndex (0,2,9),true,(11031/100000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 145, 8, 14, 20, 149, 108],⟨areaIndex (0,2,8),true,(9263/62500)⟩⟩, .regular ⟨.polynomial 9,[118, 3, 121, 142, 23, 141, 108],⟨areaIndex (4,5,7),true,(154171/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[159, 128, 7, 20, 12, 134, 116],⟨areaIndex (1,4,7),true,(20741/125000)⟩⟩, .regular ⟨.polynomial 12,[8, 125, 11, 141, 23, 16, 111],⟨areaIndex (2,4,8),true,(5539/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5539/40000)⟩, ⟨areaIndex (1,4,7),true,(20741/125000)⟩, ⟨areaIndex (4,5,7),true,(154171/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(9263/62500)⟩, ⟨areaIndex (0,2,9),true,(11031/100000)⟩, ⟨areaIndex (1,5,8),true,(112261/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(220859/1000000)⟩, ⟨areaIndex (0,1,9),true,(7029/62500)⟩, ⟨areaIndex (2,5,7),true,(307161/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(335791/1000000)⟩, ⟨areaIndex (0,3,4),true,(307931/1000000)⟩, ⟨areaIndex (0,1,4),true,(61297/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[9, 121, 145, 132, 24, 128, 85],⟨areaIndex (1,7,9),true,(2043/15625)⟩⟩, .regular ⟨.polynomial 16,[3, 125, 122],⟨areaIndex (4,5,9),true,(340171/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(659829/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (1,2,5),true,(335791/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,5),false,(298477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[118, 142, 149, 20, 23, 8, 158],⟨areaIndex (0,7,8),true,(104081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[117, 134, 5, 150, 17, 16, 19],⟨areaIndex (0,4,7),true,(89807/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[117, 133, 12, 149, 22, 143, 15],⟨areaIndex (2,7,8),true,(121583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[117, 132, 7, 9, 4, 97, 5],⟨areaIndex (2,5,7),false,(29873/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[98, 135, 142, 9, 170, 20, 167],⟨areaIndex (0,1,8),true,(15067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 132, 2, 143, 149, 141, 140],⟨areaIndex (3,4,8),true,(3811/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 133, 3, 144, 23, 45],⟨areaIndex (3,5,8),true,(136473/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(136473/1000000)⟩, ⟨areaIndex (3,4,8),true,(3811/31250)⟩, ⟨areaIndex (0,1,8),true,(15067/125000)⟩,
   ⟨areaIndex (2,5,7),false,(29873/50000)⟩, ⟨areaIndex (2,7,8),true,(121583/1000000)⟩, ⟨areaIndex (0,4,7),true,(89807/250000)⟩,
   ⟨areaIndex (0,7,8),true,(104081/1000000)⟩, ⟨areaIndex (3,4,5),false,(298477/1000000)⟩, ⟨areaIndex (1,2,5),true,(335791/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(659829/1000000)⟩, ⟨areaIndex (4,5,9),true,(340171/1000000)⟩, ⟨areaIndex (1,7,9),true,(2043/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[99, 133, 140, 46, 21, 8, 158],⟨areaIndex (1,2,7),true,(150371/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [24, 129] ⟨areaIndex (0,1,3),true,(180319/1000000)⟩,
   .regular ⟨.polynomial 22,[8, 134],⟨areaIndex (0,4,9),true,(703931/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 166, 157],⟨areaIndex (0,1,4),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 25,[169, 167, 5],⟨areaIndex (0,3,4),true,(19247/62500)⟩⟩, .regular ⟨.polynomial 26,[4, 161, 154],⟨areaIndex (1,2,3),true,(336371/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[151, 10, 140],⟨areaIndex (2,5,7),true,(307583/1000000)⟩⟩, .regular ⟨.polynomial 1,[180, 4, 3, 23, 136],⟨areaIndex (0,1,9),true,(22523/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 151, 165, 159, 105],⟨areaIndex (1,3,4),true,(110459/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 9, 166, 154, 106],⟨areaIndex (1,5,8),true,(28167/250000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 157, 7, 168, 131],⟨areaIndex (0,2,9),true,(22077/200000)⟩⟩, .regular ⟨.polynomial 30,[5, 172, 35, 13, 19, 176, 135],⟨areaIndex (0,2,8),true,(148529/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(148529/1000000)⟩, ⟨areaIndex (0,2,9),true,(22077/200000)⟩, ⟨areaIndex (1,5,8),true,(28167/250000)⟩,
   ⟨areaIndex (1,3,4),true,(110459/500000)⟩, ⟨areaIndex (0,1,9),true,(22523/200000)⟩, ⟨areaIndex (2,5,7),true,(307583/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(336371/1000000)⟩, ⟨areaIndex (0,3,4),true,(19247/62500)⟩, ⟨areaIndex (0,1,4),true,(38317/125000)⟩,
   ⟨areaIndex (0,4,9),true,(703931/1000000)⟩, ⟨areaIndex (0,1,3),true,(180319/1000000)⟩, ⟨areaIndex (1,2,7),true,(150371/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[145, 3, 148, 169, 22, 168, 135],⟨areaIndex (4,5,7),true,(38549/250000)⟩⟩, .regular ⟨.polynomial 31,[186, 155, 7, 18, 11, 161, 143],⟨areaIndex (1,4,7),true,(166373/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 152, 38, 168, 22, 15, 138],⟨areaIndex (2,4,8),true,(138839/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 148, 172, 159, 23, 155, 112],⟨areaIndex (1,7,9),true,(131063/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 152, 149],⟨areaIndex (4,5,9),true,(85049/250000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(164951/250000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (1,2,5),true,(336371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[144, 168, 175, 18, 21, 7, 184],⟨areaIndex (0,7,8),true,(104131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[143, 160, 4, 176, 16, 15, 17],⟨areaIndex (0,4,7),true,(3593/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[143, 159, 11, 175, 20, 169, 14],⟨areaIndex (2,7,8),true,(121689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[143, 158, 6, 8, 3, 123, 4],⟨areaIndex (2,5,7),false,(597363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[124, 161, 168, 8, 196, 19, 193],⟨areaIndex (0,1,8),true,(120543/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(120543/1000000)⟩, ⟨areaIndex (2,5,7),false,(597363/1000000)⟩, ⟨areaIndex (2,7,8),true,(121689/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(3593/10000)⟩, ⟨areaIndex (0,7,8),true,(104131/1000000)⟩, ⟨areaIndex (1,2,5),true,(336371/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(164951/250000)⟩, ⟨areaIndex (4,5,9),true,(85049/250000)⟩, ⟨areaIndex (1,7,9),true,(131063/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(138839/1000000)⟩, ⟨areaIndex (1,4,7),true,(166373/1000000)⟩, ⟨areaIndex (4,5,7),true,(38549/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 158, 2, 169, 175, 167, 166],⟨areaIndex (3,4,8),true,(121957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 159, 3, 170, 49, 71],⟨areaIndex (3,5,8),true,(27299/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 159, 166, 72, 20, 7, 184],⟨areaIndex (1,2,7),true,(37627/250000)⟩⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [23, 155] ⟨areaIndex (0,1,3),true,(180349/1000000)⟩,
   .regular ⟨.polynomial 22,[8, 160],⟨areaIndex (0,4,9),true,(703981/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 192, 183],⟨areaIndex (0,1,4),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[195, 193, 5],⟨areaIndex (0,3,4),true,(307957/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 187, 180],⟨areaIndex (1,2,3),true,(84127/250000)⟩⟩,
   .regular ⟨.polynomial 27,[177, 10, 166],⟨areaIndex (2,5,7),true,(307689/1000000)⟩⟩, .regular ⟨.polynomial 1,[206, 4, 3, 22, 162],⟨areaIndex (0,1,9),true,(14081/125000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 177, 191, 185, 131],⟨areaIndex (1,3,4),true,(220933/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 9, 192, 180, 132],⟨areaIndex (1,5,8),true,(112763/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(112763/1000000)⟩, ⟨areaIndex (1,3,4),true,(220933/1000000)⟩, ⟨areaIndex (0,1,9),true,(14081/125000)⟩,
   ⟨areaIndex (2,5,7),true,(307689/1000000)⟩, ⟨areaIndex (1,2,3),true,(84127/250000)⟩, ⟨areaIndex (0,3,4),true,(307957/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(306543/1000000)⟩, ⟨areaIndex (0,4,9),true,(703981/1000000)⟩, ⟨areaIndex (0,1,3),true,(180349/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(37627/250000)⟩, ⟨areaIndex (3,5,8),true,(27299/200000)⟩, ⟨areaIndex (3,4,8),true,(121957/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 7,[2, 183, 7, 194, 157],⟨areaIndex (0,2,9),true,(69/625)⟩⟩, .regular ⟨.polynomial 30,[5, 198, 61, 13, 18, 202, 161],⟨areaIndex (0,2,8),true,(74301/500000)⟩⟩,
   .regular ⟨.polynomial 9,[171, 3, 174, 195, 21, 194, 161],⟨areaIndex (4,5,7),true,(154201/1000000)⟩⟩, .regular ⟨.polynomial 31,[212, 181, 7, 18, 11, 187, 169],⟨areaIndex (1,4,7),true,(8323/50000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 178, 64, 194, 21, 15, 164],⟨areaIndex (2,4,8),true,(5557/40000)⟩⟩, .regular ⟨.polynomial 13,[9, 174, 198, 185, 22, 181, 138],⟨areaIndex (1,7,9),true,(131137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 178, 175],⟨areaIndex (4,5,9),true,(340201/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(659799/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (1,2,5),true,(84127/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[170, 194, 201, 18, 21, 7, 210],⟨areaIndex (0,7,8),true,(104141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[169, 186, 4, 202, 16, 15, 17],⟨areaIndex (0,4,7),true,(359313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[169, 185, 11, 201, 20, 195, 14],⟨areaIndex (2,7,8),true,(60857/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(60857/500000)⟩, ⟨areaIndex (0,4,7),true,(359313/1000000)⟩, ⟨areaIndex (0,7,8),true,(104141/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84127/250000)⟩, ⟨areaIndex (2,5,9),false,(659799/1000000)⟩, ⟨areaIndex (4,5,9),true,(340201/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(131137/1000000)⟩, ⟨areaIndex (2,4,8),true,(5557/40000)⟩, ⟨areaIndex (1,4,7),true,(8323/50000)⟩,
   ⟨areaIndex (4,5,7),true,(154201/1000000)⟩, ⟨areaIndex (0,2,8),true,(74301/500000)⟩, ⟨areaIndex (0,2,9),true,(69/625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[169, 184, 6, 8, 3, 149, 4],⟨areaIndex (2,5,7),false,(597341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[150, 187, 194, 8, 222, 19, 219],⟨areaIndex (0,1,8),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 184, 2, 195, 201, 193, 192],⟨areaIndex (3,4,8),true,(60979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 185, 3, 196, 75, 97],⟨areaIndex (3,5,8),true,(273/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[151, 185, 192, 98, 20, 7, 210],⟨areaIndex (1,2,7),true,(7527/50000)⟩⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [23, 181] ⟨areaIndex (0,1,3),true,(180353/1000000)⟩,
   .regular ⟨.polynomial 22,[8, 186],⟨areaIndex (0,4,9),true,(703991/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 218, 209],⟨areaIndex (0,1,4),true,(19159/62500)⟩⟩,
   .regular ⟨.polynomial 25,[221, 219, 5],⟨areaIndex (0,3,4),true,(153979/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 213, 206],⟨areaIndex (1,2,3),true,(16827/50000)⟩⟩,
   .regular ⟨.polynomial 27,[203, 10, 192],⟨areaIndex (2,5,7),true,(153857/500000)⟩⟩, .regular ⟨.polynomial 1,[232, 4, 3, 22, 188],⟨areaIndex (0,1,9),true,(56327/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(56327/500000)⟩, ⟨areaIndex (2,5,7),true,(153857/500000)⟩, ⟨areaIndex (1,2,3),true,(16827/50000)⟩,
   ⟨areaIndex (0,3,4),true,(153979/500000)⟩, ⟨areaIndex (0,1,4),true,(19159/62500)⟩, ⟨areaIndex (0,4,9),true,(703991/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(180353/1000000)⟩, ⟨areaIndex (1,2,7),true,(7527/50000)⟩, ⟨areaIndex (3,5,8),true,(273/2000)⟩,
   ⟨areaIndex (3,4,8),true,(60979/500000)⟩, ⟨areaIndex (0,1,8),true,(3767/31250)⟩, ⟨areaIndex (2,5,7),false,(597341/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 4,[2, 203, 217, 211, 157],⟨areaIndex (1,3,4),true,(27617/125000)⟩⟩, .regular ⟨.polynomial 29,[16, 9, 218, 206, 158],⟨areaIndex (1,5,8),true,(56393/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 209, 7, 220, 183],⟨areaIndex (0,2,9),true,(110403/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 224, 87, 13, 18, 228, 187],⟨areaIndex (0,2,8),true,(74309/500000)⟩⟩,
   .regular ⟨.polynomial 9,[197, 3, 200, 221, 21, 220, 187],⟨areaIndex (4,5,7),true,(77101/500000)⟩⟩, .regular ⟨.polynomial 31,[238, 207, 7, 18, 11, 213, 195],⟨areaIndex (1,4,7),true,(83239/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 199, 223, 210, 21, 206, 163],⟨areaIndex (1,7,9),true,(65577/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 203, 200],⟨areaIndex (4,5,9),true,(170101/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(329899/500000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (1,2,5),true,(16827/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[195, 219, 226, 17, 20, 6, 235],⟨areaIndex (0,7,8),true,(6509/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[194, 211, 4, 227, 15, 14, 16],⟨areaIndex (0,4,7),true,(71863/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(71863/200000)⟩, ⟨areaIndex (0,7,8),true,(6509/62500)⟩, ⟨areaIndex (1,2,5),true,(16827/50000)⟩,
   ⟨areaIndex (2,5,9),false,(329899/500000)⟩, ⟨areaIndex (4,5,9),true,(170101/500000)⟩, ⟨areaIndex (1,7,9),true,(65577/500000)⟩,
   ⟨areaIndex (1,4,7),true,(83239/500000)⟩, ⟨areaIndex (4,5,7),true,(77101/500000)⟩, ⟨areaIndex (0,2,8),true,(74309/500000)⟩,
   ⟨areaIndex (0,2,9),true,(110403/1000000)⟩, ⟨areaIndex (1,5,8),true,(56393/500000)⟩, ⟨areaIndex (1,3,4),true,(27617/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[194, 210, 10, 226, 19, 220, 13],⟨areaIndex (2,7,8),true,(3043/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[194, 209, 6, 7, 3, 174, 4],⟨areaIndex (2,5,7),false,(74667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 208, 1, 219, 98, 120],⟨areaIndex (3,5,8),true,(136501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[174, 208, 215, 121, 17, 5, 233],⟨areaIndex (1,2,7),true,(37637/250000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 208],⟨areaIndex (0,4,9),true,(351997/500000)⟩⟩, .regular ⟨.polynomial 33,[238, 6, 211],⟨areaIndex (0,5,7),true,(9067/31250)⟩⟩,
   .regular ⟨.polynomial 26,[2, 234, 227],⟨areaIndex (1,2,3),true,(84137/250000)⟩⟩, .regular ⟨.polynomial 27,[224, 6, 213],⟨areaIndex (2,5,7),true,(7693/25000)⟩⟩,
   .regular ⟨.polynomial 1,[253, 3, 24, 17, 209],⟨areaIndex (0,1,9),true,(22531/200000)⟩⟩, .regular ⟨.polynomial 29,[11, 6, 238, 226, 178],⟨areaIndex (1,5,8),true,(112791/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 222, 5, 238, 1, 224, 203],⟨areaIndex (0,3,7),true,(29753/250000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(84137/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(84137/250000)⟩, ⟨areaIndex (0,3,7),true,(29753/250000)⟩, ⟨areaIndex (1,5,8),true,(112791/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(22531/200000)⟩, ⟨areaIndex (2,5,7),true,(7693/25000)⟩, ⟨areaIndex (1,2,3),true,(84137/250000)⟩,
   ⟨areaIndex (0,5,7),true,(9067/31250)⟩, ⟨areaIndex (0,4,9),true,(351997/500000)⟩, ⟨areaIndex (1,2,7),true,(37637/250000)⟩,
   ⟨areaIndex (3,5,8),true,(136501/1000000)⟩, ⟨areaIndex (2,5,7),false,(74667/125000)⟩, ⟨areaIndex (2,7,8),true,(3043/25000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[206, 222, 2, 238, 8, 232, 4],⟨areaIndex (2,7,8),true,(60861/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[184, 218, 225, 131, 6, 1, 243],⟨areaIndex (1,2,7),true,(3011/20000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 242, 235],⟨areaIndex (1,2,3),true,(6731/20000)⟩⟩, .regular ⟨.polynomial 27,[232, 2, 221],⟨areaIndex (2,5,7),true,(153861/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 221, 245, 232, 4, 228, 185],⟨areaIndex (1,7,9),true,(131159/1000000)⟩⟩, .regular ⟨.polynomial 34,[245, 0, 229],⟨areaIndex (1,3,9),true,(317159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[187, 136, 2, 239, 191, 97],⟨areaIndex (4,5,7),false,(503721/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 224, 13, 227, 0],⟨areaIndex (0,7,9),true,(119907/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 0, 232],⟨areaIndex (0,3,9),true,(331919/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(331919/1000000)⟩, ⟨areaIndex (0,7,9),true,(119907/1000000)⟩, ⟨areaIndex (4,5,7),false,(503721/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(317159/1000000)⟩, ⟨areaIndex (1,7,9),true,(131159/1000000)⟩, ⟨areaIndex (2,5,7),true,(153861/500000)⟩,
   ⟨areaIndex (1,2,3),true,(6731/20000)⟩, ⟨areaIndex (1,2,7),true,(3011/20000)⟩, ⟨areaIndex (2,7,8),true,(60861/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(331919/1000000)⟩, ⟨areaIndex (0,5,7),true,(9067/31250)⟩, ⟨areaIndex (1,2,3),true,(6731/20000)⟩,
   ⟨areaIndex (1,2,7),true,(3011/20000)⟩, ⟨areaIndex (1,3,9),true,(317159/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(136501/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmStage0
