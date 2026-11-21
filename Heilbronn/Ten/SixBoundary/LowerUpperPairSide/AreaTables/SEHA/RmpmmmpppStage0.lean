module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(671087/1000000)), ((21139/200000),(201211/500000)), ((472767/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((244223/1000000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((409629/1000000),(881851/1000000)), ((9469/50000),(683183/1000000)), ((21133/200000),(634533/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(585339/1000000))]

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
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(732070377361/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(415004601921/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(27428144323/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(380698132923/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(879062474801/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(383011790643/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (732070377361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (415004601921/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 0 1 4 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 7 0 1 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 8 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def terms18 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,5,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (4,8,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 8 1 2 3 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 45, 17],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 46, 42],⟨areaIndex (4,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[54, 46, 53, 50, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 2,[50, 47, 49, 48, 13],⟨areaIndex (0,8,9),true,(59423/500000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 41, 54, 44, 18],⟨areaIndex (1,2,5),true,(107451/1000000)⟩⟩, .regular ⟨.polynomial 4,[42, 35, 41, 36, 11],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 5,[37, 22, 32, 0, 6],⟨areaIndex (3,5,8),true,(22059/200000)⟩⟩, .regular ⟨.polynomial 6,[54, 24, 52, 27, 6],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 36, 52, 46, 10],⟨areaIndex (0,2,9),true,(106163/1000000)⟩⟩, .regular ⟨.polynomial 8,[53, 24, 5, 27, 7],⟨areaIndex (0,7,9),true,(13613/125000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 35, 54, 49, 7, 39, 12],⟨areaIndex (0,2,7),true,(113973/1000000)⟩⟩, .regular ⟨.polynomial 10,[62, 32, 55, 47, 8, 34, 13],⟨areaIndex (0,3,7),true,(113973/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(113973/1000000)⟩, ⟨areaIndex (0,2,7),true,(113973/1000000)⟩, ⟨areaIndex (0,7,9),true,(13613/125000)⟩,
   ⟨areaIndex (0,2,9),true,(106163/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (3,5,8),true,(22059/200000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,2,5),true,(107451/1000000)⟩, ⟨areaIndex (0,8,9),true,(59423/500000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (4,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[52, 31, 43, 47, 7, 4, 17],⟨areaIndex (2,4,8),true,(102469/1000000)⟩⟩, .regular ⟨.polynomial 12,[60, 58, 5],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 4, 35],⟨areaIndex (0,3,9),true,(315877/1000000)⟩⟩, .regular ⟨.polynomial 14,[43],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 15,[40],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 16,[57],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 17,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[32, 49, 7, 8, 30, 28],⟨areaIndex (0,5,7),false,(77351/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[30, 12, 65, 67, 5, 64],⟨areaIndex (0,8,9),true,(2467/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[31, 13, 66, 68, 28, 43],⟨areaIndex (4,8,9),false,(653771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[31, 15, 65, 69, 74, 62, 4],⟨areaIndex (1,2,8),true,(132307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[31, 44, 13, 11, 75, 63, 61],⟨areaIndex (1,2,7),true,(118733/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(118733/1000000)⟩, ⟨areaIndex (1,2,8),true,(132307/1000000)⟩, ⟨areaIndex (4,8,9),false,(653771/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(2467/20000)⟩, ⟨areaIndex (0,5,7),false,(77351/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (0,3,9),true,(315877/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),true,(102469/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 40, 66, 67, 10, 48, 47],⟨areaIndex (3,4,8),true,(5823/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[31, 55, 61, 1, 7, 6],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[30, 47, 59, 62, 75, 73, 5],⟨areaIndex (0,7,8),true,(97009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[31, 48, 60, 63, 62, 2, 44],⟨areaIndex (4,7,8),true,(3771/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[31, 47, 62, 63, 68, 60, 59],⟨areaIndex (2,3,8),true,(322779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[32, 48, 63, 64, 5, 58, 56],⟨areaIndex (2,7,8),true,(14417/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[33, 49, 64, 65, 66, 53, 24],⟨areaIndex (3,7,8),true,(101567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[12, 24, 57, 2, 32, 14],⟨areaIndex (3,8,9),false,(26447/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 51, 58, 19, 84, 83, 82],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 49, 3, 59, 65, 57, 56],⟨areaIndex (3,4,8),true,(120609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 50, 4, 60, 65, 28],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 50, 56, 4, 75, 12, 73],⟨areaIndex (1,2,7),true,(124691/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124691/1000000)⟩, ⟨areaIndex (3,5,8),true,(1031/8000)⟩, ⟨areaIndex (3,4,8),true,(120609/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(116991/1000000)⟩, ⟨areaIndex (3,8,9),false,(26447/40000)⟩, ⟨areaIndex (3,7,8),true,(101567/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(14417/125000)⟩, ⟨areaIndex (2,3,8),true,(322779/1000000)⟩, ⟨areaIndex (4,7,8),true,(3771/31250)⟩,
   ⟨areaIndex (0,7,8),true,(97009/1000000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (3,4,8),true,(5823/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[14, 51, 54, 8, 80, 15],⟨areaIndex (0,7,9),true,(116269/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 52],⟨areaIndex (0,4,9),true,(696859/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 54],⟨areaIndex (2,3,5),true,(701417/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 84, 74],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 3, 61],⟨areaIndex (0,3,9),true,(161621/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 77, 71],⟨areaIndex (1,2,3),true,(310691/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[68, 12, 58],⟨areaIndex (2,5,7),true,(37667/125000)⟩⟩, .regular ⟨.polynomial 24,[15, 61, 58],⟨areaIndex (4,8,9),true,(19167/62500)⟩⟩,
   .regular ⟨.polynomial 1,[96, 6, 4, 35, 56],⟨areaIndex (0,1,9),true,(11/100)⟩⟩, .regular ⟨.polynomial 2,[92, 7, 4, 90, 55],⟨areaIndex (0,8,9),true,(124599/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 3, 28, 76, 27],⟨areaIndex (1,2,7),true,(131829/1000000)⟩⟩, .regular ⟨.polynomial 4,[84, 77, 83, 8, 53],⟨areaIndex (3,5,7),true,(175209/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(175209/1000000)⟩, ⟨areaIndex (1,2,7),true,(131829/1000000)⟩, ⟨areaIndex (0,8,9),true,(124599/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(11/100)⟩, ⟨areaIndex (4,8,9),true,(19167/62500)⟩, ⟨areaIndex (2,5,7),true,(37667/125000)⟩,
   ⟨areaIndex (1,2,3),true,(310691/1000000)⟩, ⟨areaIndex (0,3,9),true,(161621/500000)⟩, ⟨areaIndex (0,1,4),true,(302991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701417/1000000)⟩, ⟨areaIndex (0,4,9),true,(696859/1000000)⟩, ⟨areaIndex (0,7,9),true,(116269/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[30, 13, 85, 74, 29],⟨areaIndex (1,5,8),true,(20357/200000)⟩⟩, .regular ⟨.polynomial 7,[4, 77, 11, 87, 51],⟨areaIndex (0,2,9),true,(27201/250000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 65, 4, 68, 28],⟨areaIndex (0,7,9),true,(116853/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 94, 12, 18, 33, 98, 56],⟨areaIndex (0,2,8),true,(138259/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 73, 14, 88, 7, 75, 54],⟨areaIndex (0,3,7),true,(58799/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 72, 14, 88, 35, 19, 58],⟨areaIndex (2,4,8),true,(32261/250000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 3, 75],⟨areaIndex (0,3,9),true,(327451/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 91, 85],⟨areaIndex (1,2,3),true,(317829/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(317829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[67, 23, 102, 104, 2, 19],⟨areaIndex (0,8,9),true,(125113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[64, 88, 94, 11, 25, 6, 105],⟨areaIndex (0,7,8),true,(102279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[65, 89, 95, 12, 2, 40],⟨areaIndex (2,5,7),false,(621323/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(621323/1000000)⟩, ⟨areaIndex (0,7,8),true,(102279/1000000)⟩, ⟨areaIndex (0,8,9),true,(125113/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(317829/1000000)⟩, ⟨areaIndex (1,2,3),true,(317829/1000000)⟩, ⟨areaIndex (0,3,9),true,(327451/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(32261/250000)⟩, ⟨areaIndex (0,3,7),true,(58799/500000)⟩, ⟨areaIndex (0,2,8),true,(138259/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(116853/1000000)⟩, ⟨areaIndex (0,2,9),true,(27201/250000)⟩, ⟨areaIndex (1,5,8),true,(20357/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[64, 81, 93, 96, 95, 26, 16],⟨areaIndex (4,7,8),true,(31219/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[64, 80, 12, 96, 14, 90, 18],⟨areaIndex (2,7,8),true,(59537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[65, 81, 13, 97, 98, 85, 14],⟨areaIndex (3,7,8),true,(12709/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[44, 15, 20, 93, 7, 6],⟨areaIndex (1,2,7),true,(69091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[48, 83, 90, 10, 116, 24, 114],⟨areaIndex (0,1,8),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 81, 3, 91, 97, 89, 88],⟨areaIndex (3,4,8),true,(3021/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 82, 4, 92, 27, 18],⟨areaIndex (3,5,8),true,(131213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[45, 82, 85, 6, 29, 9],⟨areaIndex (0,7,9),true,(58463/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 83],⟨areaIndex (0,4,9),true,(702129/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 85],⟨areaIndex (2,3,5),true,(350761/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 115, 105],⟨areaIndex (0,1,4),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 21,[18, 3, 92],⟨areaIndex (0,3,9),true,(81881/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(81881/250000)⟩, ⟨areaIndex (0,1,4),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(350761/500000)⟩,
   ⟨areaIndex (0,4,9),true,(702129/1000000)⟩, ⟨areaIndex (0,7,9),true,(58463/500000)⟩, ⟨areaIndex (3,5,8),true,(131213/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3021/25000)⟩, ⟨areaIndex (0,1,8),true,(60043/500000)⟩, ⟨areaIndex (1,2,7),true,(69091/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12709/125000)⟩, ⟨areaIndex (2,7,8),true,(59537/500000)⟩, ⟨areaIndex (4,7,8),true,(31219/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[8, 108, 102],⟨areaIndex (1,2,3),true,(162091/500000)⟩⟩, .regular ⟨.polynomial 23,[99, 11, 89],⟨areaIndex (2,5,7),true,(152537/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 92, 89],⟨areaIndex (4,8,9),true,(77719/250000)⟩⟩, .regular ⟨.polynomial 1,[127, 6, 4, 25, 87],⟨areaIndex (0,1,9),true,(55923/500000)⟩⟩,
   .regular ⟨.polynomial 2,[123, 7, 4, 121, 86],⟨areaIndex (0,8,9),true,(25153/200000)⟩⟩, .regular ⟨.polynomial 25,[4, 3, 20, 107, 58],⟨areaIndex (1,2,7),true,(141629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[115, 108, 114, 8, 84],⟨areaIndex (3,5,7),true,(175223/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 12, 116, 105, 60],⟨areaIndex (1,5,8),true,(54061/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 108, 11, 118, 82],⟨areaIndex (0,2,9),true,(109949/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 96, 4, 99, 59],⟨areaIndex (0,7,9),true,(117769/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 125, 12, 17, 25, 129, 87],⟨areaIndex (0,2,8),true,(145379/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 104, 14, 119, 7, 106, 85],⟨areaIndex (0,3,7),true,(2967/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(2967/25000)⟩, ⟨areaIndex (0,2,8),true,(145379/1000000)⟩, ⟨areaIndex (0,7,9),true,(117769/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(109949/1000000)⟩, ⟨areaIndex (1,5,8),true,(54061/500000)⟩, ⟨areaIndex (3,5,7),true,(175223/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(141629/1000000)⟩, ⟨areaIndex (0,8,9),true,(25153/200000)⟩, ⟨areaIndex (0,1,9),true,(55923/500000)⟩,
   ⟨areaIndex (4,8,9),true,(77719/250000)⟩, ⟨areaIndex (2,5,7),true,(152537/500000)⟩, ⟨areaIndex (1,2,3),true,(162091/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[11, 103, 14, 119, 27, 18, 89],⟨areaIndex (2,4,8),true,(1081/8000)⟩⟩, .regular ⟨.polynomial 13,[1, 3, 106],⟨areaIndex (0,3,9),true,(329449/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 122, 116],⟨areaIndex (1,2,3),true,(327629/1000000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(327629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[98, 22, 133, 135, 2, 19],⟨areaIndex (0,8,9),true,(126001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 119, 125, 11, 24, 6, 136],⟨areaIndex (0,7,8),true,(3239/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[96, 120, 126, 12, 2, 71],⟨areaIndex (2,5,7),false,(62001/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[95, 112, 124, 127, 126, 25, 16],⟨areaIndex (4,7,8),true,(62731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[95, 111, 12, 127, 14, 121, 18],⟨areaIndex (2,7,8),true,(60251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[96, 112, 13, 128, 129, 116, 14],⟨areaIndex (3,7,8),true,(101673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[75, 15, 20, 124, 7, 6],⟨areaIndex (1,2,7),true,(143793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[79, 114, 121, 10, 147, 24, 145],⟨areaIndex (0,1,8),true,(24097/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(24097/200000)⟩, ⟨areaIndex (1,2,7),true,(143793/1000000)⟩, ⟨areaIndex (3,7,8),true,(101673/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(60251/500000)⟩, ⟨areaIndex (4,7,8),true,(62731/500000)⟩, ⟨areaIndex (2,5,7),false,(62001/100000)⟩,
   ⟨areaIndex (0,7,8),true,(3239/31250)⟩, ⟨areaIndex (0,8,9),true,(126001/1000000)⟩, ⟨areaIndex (1,2,5),true,(327629/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(327629/1000000)⟩, ⟨areaIndex (0,3,9),true,(329449/1000000)⟩, ⟨areaIndex (2,4,8),true,(1081/8000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 112, 3, 122, 128, 120, 119],⟨areaIndex (3,4,8),true,(120899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 113, 4, 123, 27, 18],⟨areaIndex (3,5,8),true,(131509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[76, 113, 116, 6, 29, 9],⟨areaIndex (0,7,9),true,(58901/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 114],⟨areaIndex (0,4,9),true,(351749/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 116],⟨areaIndex (2,3,5),true,(701523/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 146, 136],⟨areaIndex (0,1,4),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 3, 123],⟨areaIndex (0,3,9),true,(164741/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 139, 133],⟨areaIndex (1,2,3),true,(329793/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[130, 11, 120],⟨areaIndex (2,5,7),true,(153251/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 123, 120],⟨areaIndex (4,8,9),true,(155731/500000)⟩⟩,
   .regular ⟨.polynomial 1,[158, 6, 4, 25, 118],⟨areaIndex (0,1,9),true,(56219/500000)⟩⟩, .regular ⟨.polynomial 2,[154, 7, 4, 152, 117],⟨areaIndex (0,8,9),true,(31543/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(31543/250000)⟩, ⟨areaIndex (0,1,9),true,(56219/500000)⟩, ⟨areaIndex (4,8,9),true,(155731/500000)⟩,
   ⟨areaIndex (2,5,7),true,(153251/500000)⟩, ⟨areaIndex (1,2,3),true,(329793/1000000)⟩, ⟨areaIndex (0,3,9),true,(164741/500000)⟩,
   ⟨areaIndex (0,1,4),true,(61297/200000)⟩, ⟨areaIndex (2,3,5),true,(701523/1000000)⟩, ⟨areaIndex (0,4,9),true,(351749/500000)⟩,
   ⟨areaIndex (0,7,9),true,(58901/500000)⟩, ⟨areaIndex (3,5,8),true,(131509/1000000)⟩, ⟨areaIndex (3,4,8),true,(120899/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[4, 3, 20, 138, 89],⟨areaIndex (1,2,7),true,(1813/12500)⟩⟩, .regular ⟨.polynomial 26,[21, 11, 146, 135, 90],⟨areaIndex (1,5,8),true,(109647/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 138, 10, 148, 112],⟨areaIndex (0,2,9),true,(110283/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 126, 3, 129, 89],⟨areaIndex (0,7,9),true,(118021/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 155, 11, 16, 24, 159, 117],⟨areaIndex (0,2,8),true,(147109/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 134, 13, 149, 6, 136, 115],⟨areaIndex (0,3,7),true,(11893/100000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 133, 13, 149, 26, 17, 119],⟨areaIndex (2,4,8),true,(136867/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 3, 136],⟨areaIndex (0,3,9),true,(329951/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 152, 146],⟨areaIndex (1,2,3),true,(2069/6250)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(2069/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[128, 21, 163, 165, 2, 18],⟨areaIndex (0,8,9),true,(126229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[125, 149, 155, 10, 23, 6, 166],⟨areaIndex (0,7,8),true,(51967/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(51967/500000)⟩, ⟨areaIndex (0,8,9),true,(126229/1000000)⟩, ⟨areaIndex (1,2,5),true,(2069/6250)⟩,
   ⟨areaIndex (1,2,3),true,(2069/6250)⟩, ⟨areaIndex (0,3,9),true,(329951/1000000)⟩, ⟨areaIndex (2,4,8),true,(136867/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(11893/100000)⟩, ⟨areaIndex (0,2,8),true,(147109/1000000)⟩, ⟨areaIndex (0,7,9),true,(118021/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(110283/1000000)⟩, ⟨areaIndex (1,5,8),true,(109647/1000000)⟩, ⟨areaIndex (1,2,7),true,(1813/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[126, 150, 156, 11, 2, 101],⟨areaIndex (2,5,7),false,(619553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[125, 142, 154, 157, 156, 24, 15],⟨areaIndex (4,7,8),true,(125547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[125, 141, 12, 157, 13, 151, 17],⟨areaIndex (2,7,8),true,(30253/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[104, 44, 18, 153, 6, 5],⟨areaIndex (1,2,7),true,(145811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[108, 143, 150, 9, 176, 22, 174],⟨areaIndex (0,1,8),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 141, 2, 151, 157, 149, 148],⟨areaIndex (3,4,8),true,(3023/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 142, 3, 152, 25, 47],⟨areaIndex (3,5,8),true,(65803/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[105, 142, 145, 5, 27, 8],⟨areaIndex (0,7,9),true,(11803/100000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 143],⟨areaIndex (0,4,9),true,(87973/125000)⟩⟩, .regular ⟨.polynomial 20,[4, 174, 164],⟨areaIndex (0,1,4),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 2, 151],⟨areaIndex (0,3,9),true,(8249/25000)⟩⟩, .regular ⟨.polynomial 22,[7, 167, 161],⟨areaIndex (1,2,3),true,(331811/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(331811/1000000)⟩, ⟨areaIndex (0,3,9),true,(8249/25000)⟩, ⟨areaIndex (0,1,4),true,(38317/125000)⟩,
   ⟨areaIndex (0,4,9),true,(87973/125000)⟩, ⟨areaIndex (0,7,9),true,(11803/100000)⟩, ⟨areaIndex (3,5,8),true,(65803/500000)⟩,
   ⟨areaIndex (3,4,8),true,(3023/25000)⟩, ⟨areaIndex (0,1,8),true,(15067/125000)⟩, ⟨areaIndex (1,2,7),true,(145811/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(30253/250000)⟩, ⟨areaIndex (4,7,8),true,(125547/1000000)⟩, ⟨areaIndex (2,5,7),false,(619553/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[158, 9, 148],⟨areaIndex (2,5,7),true,(76753/250000)⟩⟩, .regular ⟨.polynomial 24,[11, 151, 148],⟨areaIndex (4,8,9),true,(311547/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[186, 5, 4, 23, 146],⟨areaIndex (0,1,9),true,(11259/100000)⟩⟩, .regular ⟨.polynomial 2,[182, 6, 4, 180, 145],⟨areaIndex (0,8,9),true,(25253/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 3, 18, 166, 117],⟨areaIndex (1,2,7),true,(73129/500000)⟩⟩, .regular ⟨.polynomial 26,[19, 10, 174, 163, 118],⟨areaIndex (1,5,8),true,(3443/31250)⟩⟩,
   .regular ⟨.polynomial 7,[3, 166, 9, 176, 140],⟨areaIndex (0,2,9),true,(110361/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 154, 3, 157, 117],⟨areaIndex (0,7,9),true,(4723/40000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 183, 39, 15, 22, 187, 145],⟨areaIndex (0,2,8),true,(29531/200000)⟩⟩, .regular ⟨.polynomial 10,[11, 162, 12, 177, 6, 164, 143],⟨areaIndex (0,3,7),true,(59491/500000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 161, 41, 177, 24, 16, 147],⟨areaIndex (2,4,8),true,(3437/25000)⟩⟩, .regular ⟨.polynomial 13,[1, 3, 164],⟨areaIndex (0,3,9),true,(330057/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330057/1000000)⟩, ⟨areaIndex (2,4,8),true,(3437/25000)⟩, ⟨areaIndex (0,3,7),true,(59491/500000)⟩,
   ⟨areaIndex (0,2,8),true,(29531/200000)⟩, ⟨areaIndex (0,7,9),true,(4723/40000)⟩, ⟨areaIndex (0,2,9),true,(110361/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(3443/31250)⟩, ⟨areaIndex (1,2,7),true,(73129/500000)⟩, ⟨areaIndex (0,8,9),true,(25253/200000)⟩,
   ⟨areaIndex (0,1,9),true,(11259/100000)⟩, ⟨areaIndex (4,8,9),true,(311547/1000000)⟩, ⟨areaIndex (2,5,7),true,(76753/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[7, 180, 174],⟨areaIndex (1,2,3),true,(166129/500000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(166129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[156, 20, 191, 193, 2, 17],⟨areaIndex (0,8,9),true,(126277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[153, 177, 183, 10, 22, 6, 194],⟨areaIndex (0,7,8),true,(52007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[154, 178, 184, 11, 2, 129],⟨areaIndex (2,5,7),false,(61939/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[153, 170, 182, 185, 184, 23, 15],⟨areaIndex (4,7,8),true,(125561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[153, 169, 12, 185, 13, 179, 17],⟨areaIndex (2,7,8),true,(24239/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[132, 72, 18, 181, 6, 5],⟨areaIndex (1,2,7),true,(73267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[136, 171, 178, 9, 204, 22, 202],⟨areaIndex (0,1,8),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 169, 2, 179, 185, 177, 176],⟨areaIndex (3,4,8),true,(120927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 170, 3, 180, 53, 75],⟨areaIndex (3,5,8),true,(131641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[133, 170, 173, 5, 26, 8],⟨areaIndex (0,7,9),true,(118077/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(118077/1000000)⟩, ⟨areaIndex (3,5,8),true,(131641/1000000)⟩, ⟨areaIndex (3,4,8),true,(120927/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(120543/1000000)⟩, ⟨areaIndex (1,2,7),true,(73267/500000)⟩, ⟨areaIndex (2,7,8),true,(24239/200000)⟩,
   ⟨areaIndex (4,7,8),true,(125561/1000000)⟩, ⟨areaIndex (2,5,7),false,(61939/100000)⟩, ⟨areaIndex (0,7,8),true,(52007/500000)⟩,
   ⟨areaIndex (0,8,9),true,(126277/1000000)⟩, ⟨areaIndex (1,2,5),true,(166129/500000)⟩, ⟨areaIndex (1,2,3),true,(166129/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[8, 171],⟨areaIndex (0,4,9),true,(87983/125000)⟩⟩, .regular ⟨.polynomial 20,[4, 202, 192],⟨areaIndex (0,1,4),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 2, 179],⟨areaIndex (0,3,9),true,(330059/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 195, 189],⟨areaIndex (1,2,3),true,(166267/500000)⟩⟩,
   .regular ⟨.polynomial 23,[186, 9, 176],⟨areaIndex (2,5,7),true,(61439/200000)⟩⟩, .regular ⟨.polynomial 24,[11, 179, 176],⟨areaIndex (4,8,9),true,(311561/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[214, 5, 4, 23, 174],⟨areaIndex (0,1,9),true,(112627/1000000)⟩⟩, .regular ⟨.polynomial 2,[210, 6, 4, 208, 173],⟨areaIndex (0,8,9),true,(126287/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 3, 18, 194, 145],⟨areaIndex (1,2,7),true,(29339/200000)⟩⟩, .regular ⟨.polynomial 26,[19, 10, 202, 191, 146],⟨areaIndex (1,5,8),true,(55183/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 194, 9, 204, 168],⟨areaIndex (0,2,9),true,(110381/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 182, 3, 185, 145],⟨areaIndex (0,7,9),true,(11809/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(11809/100000)⟩, ⟨areaIndex (0,2,9),true,(110381/1000000)⟩, ⟨areaIndex (1,5,8),true,(55183/500000)⟩,
   ⟨areaIndex (1,2,7),true,(29339/200000)⟩, ⟨areaIndex (0,8,9),true,(126287/1000000)⟩, ⟨areaIndex (0,1,9),true,(112627/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(311561/1000000)⟩, ⟨areaIndex (2,5,7),true,(61439/200000)⟩, ⟨areaIndex (1,2,3),true,(166267/500000)⟩,
   ⟨areaIndex (0,3,9),true,(330059/1000000)⟩, ⟨areaIndex (0,1,4),true,(306543/1000000)⟩, ⟨areaIndex (0,4,9),true,(87983/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[8, 211, 67, 15, 22, 215, 173],⟨areaIndex (0,2,8),true,(73921/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 190, 12, 205, 6, 192, 171],⟨areaIndex (0,3,7),true,(23799/200000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 189, 69, 205, 24, 16, 175],⟨areaIndex (2,4,8),true,(137699/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 3, 192],⟨areaIndex (0,3,9),true,(66017/200000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 208, 202],⟨areaIndex (1,2,3),true,(66539/200000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(66539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[180, 204, 210, 9, 21, 5, 221],⟨areaIndex (0,7,8),true,(2601/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[181, 205, 211, 10, 1, 156],⟨areaIndex (2,5,7),false,(619331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[180, 197, 209, 212, 211, 22, 14],⟨areaIndex (4,7,8),true,(31391/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[180, 196, 11, 212, 12, 206, 16],⟨areaIndex (2,7,8),true,(6063/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[159, 99, 17, 208, 5, 4],⟨areaIndex (1,2,7),true,(73397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[163, 198, 205, 8, 231, 21, 229],⟨areaIndex (0,1,8),true,(3767/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3767/31250)⟩, ⟨areaIndex (1,2,7),true,(73397/500000)⟩, ⟨areaIndex (2,7,8),true,(6063/50000)⟩,
   ⟨areaIndex (4,7,8),true,(31391/250000)⟩, ⟨areaIndex (2,5,7),false,(619331/1000000)⟩, ⟨areaIndex (0,7,8),true,(2601/25000)⟩,
   ⟨areaIndex (1,2,5),true,(66539/200000)⟩, ⟨areaIndex (1,2,3),true,(66539/200000)⟩, ⟨areaIndex (0,3,9),true,(66017/200000)⟩,
   ⟨areaIndex (2,4,8),true,(137699/1000000)⟩, ⟨areaIndex (0,3,7),true,(23799/200000)⟩, ⟨areaIndex (0,2,8),true,(73921/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 196, 2, 206, 212, 204, 203],⟨areaIndex (3,4,8),true,(12093/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 197, 3, 207, 80, 102],⟨areaIndex (3,5,8),true,(131653/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 197],⟨areaIndex (0,4,9),true,(70389/100000)⟩⟩, .regular ⟨.polynomial 20,[3, 228, 218],⟨areaIndex (0,1,4),true,(19159/62500)⟩⟩,
   .regular ⟨.polynomial 22,[5, 220, 214],⟨areaIndex (1,2,3),true,(166397/500000)⟩⟩, .regular ⟨.polynomial 23,[211, 7, 201],⟨areaIndex (2,5,7),true,(15363/50000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 204, 201],⟨areaIndex (4,8,9),true,(77891/250000)⟩⟩, .regular ⟨.polynomial 1,[239, 4, 3, 20, 199],⟨areaIndex (0,1,9),true,(112637/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[235, 5, 16, 233, 198],⟨areaIndex (0,8,9),true,(126293/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 3, 15, 219, 170],⟨areaIndex (1,2,7),true,(36713/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 8, 227, 216, 171],⟨areaIndex (1,5,8),true,(55217/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 219, 8, 229, 193],⟨areaIndex (0,2,9),true,(110387/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(110387/1000000)⟩, ⟨areaIndex (1,5,8),true,(55217/500000)⟩, ⟨areaIndex (1,2,7),true,(36713/250000)⟩,
   ⟨areaIndex (0,8,9),true,(126293/1000000)⟩, ⟨areaIndex (0,1,9),true,(112637/1000000)⟩, ⟨areaIndex (4,8,9),true,(77891/250000)⟩,
   ⟨areaIndex (2,5,7),true,(15363/50000)⟩, ⟨areaIndex (1,2,3),true,(166397/500000)⟩, ⟨areaIndex (0,1,4),true,(19159/62500)⟩,
   ⟨areaIndex (0,4,9),true,(70389/100000)⟩, ⟨areaIndex (3,5,8),true,(131653/1000000)⟩, ⟨areaIndex (3,4,8),true,(12093/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[9, 207, 3, 210, 170],⟨areaIndex (0,7,9),true,(59047/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 236, 92, 13, 19, 240, 198],⟨areaIndex (0,2,8),true,(36977/250000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 215, 11, 230, 6, 217, 196],⟨areaIndex (0,3,7),true,(118999/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 2, 216],⟨areaIndex (0,3,9),true,(330093/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 232, 226],⟨areaIndex (1,2,3),true,(83213/250000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(83213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[208, 17, 243, 245, 2, 15],⟨areaIndex (0,8,9),true,(63147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[205, 229, 235, 9, 19, 5, 246],⟨areaIndex (0,7,8),true,(104049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[204, 221, 233, 236, 235, 19, 13],⟨areaIndex (4,7,8),true,(25113/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[204, 220, 10, 236, 11, 230, 15],⟨areaIndex (2,7,8),true,(121283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[183, 123, 16, 232, 5, 4],⟨areaIndex (1,2,7),true,(146887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[181, 218, 221, 2, 20, 4],⟨areaIndex (0,7,9),true,(23619/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(23619/200000)⟩, ⟨areaIndex (1,2,7),true,(146887/1000000)⟩, ⟨areaIndex (2,7,8),true,(121283/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25113/200000)⟩, ⟨areaIndex (0,7,8),true,(104049/1000000)⟩, ⟨areaIndex (0,8,9),true,(63147/500000)⟩,
   ⟨areaIndex (1,2,5),true,(83213/250000)⟩, ⟨areaIndex (1,2,3),true,(83213/250000)⟩, ⟨areaIndex (0,3,9),true,(330093/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(118999/1000000)⟩, ⟨areaIndex (0,2,8),true,(36977/250000)⟩, ⟨areaIndex (0,7,9),true,(59047/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[4, 219],⟨areaIndex (0,4,9),true,(703899/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 1, 226],⟨areaIndex (0,3,9),true,(165047/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 242, 236],⟨areaIndex (1,2,3),true,(332887/1000000)⟩⟩, .regular ⟨.polynomial 23,[233, 5, 223],⟨areaIndex (2,5,7),true,(307283/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[260, 3, 24, 16, 220],⟨areaIndex (0,1,9),true,(352/3125)⟩⟩, .regular ⟨.polynomial 2,[256, 4, 3, 254, 219],⟨areaIndex (0,8,9),true,(15787/125000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 2, 12, 240, 191],⟨areaIndex (1,2,7),true,(36727/250000)⟩⟩, .regular ⟨.polynomial 27,[4, 254, 110, 31, 13, 258, 216],⟨areaIndex (0,2,8),true,(36983/250000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 233, 7, 248, 3, 235, 214],⟨areaIndex (0,3,7),true,(119/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[219, 243, 249, 2, 33, 1, 260],⟨areaIndex (0,7,8),true,(26013/250000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 229],⟨areaIndex (0,4,9),true,(351951/500000)⟩⟩, .regular ⟨.polynomial 8,[0, 230, 5, 233, 193],⟨areaIndex (0,7,9),true,(118097/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(118097/1000000)⟩, ⟨areaIndex (0,4,9),true,(351951/500000)⟩, ⟨areaIndex (0,7,8),true,(26013/250000)⟩,
   ⟨areaIndex (0,3,7),true,(119/1000)⟩, ⟨areaIndex (0,2,8),true,(36983/250000)⟩, ⟨areaIndex (1,2,7),true,(36727/250000)⟩,
   ⟨areaIndex (0,8,9),true,(15787/125000)⟩, ⟨areaIndex (0,1,9),true,(352/3125)⟩, ⟨areaIndex (2,5,7),true,(307283/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(332887/1000000)⟩, ⟨areaIndex (0,3,9),true,(165047/500000)⟩, ⟨areaIndex (0,4,9),true,(703899/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 13,[3, 0, 237],⟨areaIndex (0,3,9),true,(330097/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330097/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330097/1000000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppStage0
