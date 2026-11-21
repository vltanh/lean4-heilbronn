module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((28043/100000),(907/1000)), ((120139/1000000),(693077/1000000)), ((21133/200000),(788577/1000000)), ((398863/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(171601/250000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(142234073/200000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (171601/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142234073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 1 2 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (1,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def relation17 : Relation := .fan (0,1,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,8,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 7 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 4 3 5 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 41, 11],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 45, 11],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 46, 42],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 32, 27],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 30, 33, 31, 5],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 4,[49, 16, 48, 17, 4],⟨areaIndex (4,8,9),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 15, 1, 22, 2],⟨areaIndex (2,5,8),true,(47613/500000)⟩⟩, .regular ⟨.polynomial 6,[51, 29, 47, 32, 4],⟨areaIndex (0,2,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 16, 49, 2, 6],⟨areaIndex (4,7,9),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 8,[36, 43, 23, 48, 35, 44, 12],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 27, 36, 45, 47, 31, 10],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩, .regular ⟨.polynomial 10,[45, 0, 31],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(26777/250000)⟩, ⟨areaIndex (0,2,8),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(47613/500000)⟩,
   ⟨areaIndex (4,8,9),true,(105441/1000000)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[37, 5, 25],⟨areaIndex (2,4,5),true,(140613/500000)⟩⟩, .regular ⟨.polynomial 12,[60],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 12,[64],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,9),false,(359387/500000)⟩⟩, .regular ⟨.polynomial 15,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,3,4),false,(359387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 53, 65, 67, 3, 4],⟨areaIndex (0,4,7),false,(626751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[26, 45, 64, 12, 27, 56, 22],⟨areaIndex (1,8,9),false,(770833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[6, 40, 65, 66, 7, 24],⟨areaIndex (1,3,8),false,(756597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 34, 64, 66, 65, 13],⟨areaIndex (4,8,9),true,(118871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[27, 0, 63, 67, 27],⟨areaIndex (0,8,9),false,(334133/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(334133/500000)⟩, ⟨areaIndex (4,8,9),true,(118871/1000000)⟩, ⟨areaIndex (1,3,8),false,(756597/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(770833/1000000)⟩, ⟨areaIndex (0,4,7),false,(626751/1000000)⟩, ⟨areaIndex (2,3,4),false,(359387/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(359387/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,5),true,(140613/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[28, 1, 64, 68, 29, 7],⟨areaIndex (2,8,9),false,(638453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 33, 66, 67, 72, 44, 43],⟨areaIndex (3,4,7),true,(29721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 34, 67, 68, 69, 3],⟨areaIndex (4,7,9),true,(28281/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 42, 60, 61, 63, 55, 49],⟨areaIndex (2,7,9),true,(57931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 2, 54, 57, 10, 49],⟨areaIndex (3,5,7),false,(33013/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 46, 19, 58, 80, 79, 78],⟨areaIndex (0,1,7),true,(119699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 38, 2, 53, 61, 49, 48],⟨areaIndex (3,4,7),true,(120093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 40, 46, 47, 81, 80, 1],⟨areaIndex (0,1,8),true,(122959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 41, 47, 48, 62, 22],⟨areaIndex (2,5,8),true,(116091/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 79, 67],⟨areaIndex (0,1,3),true,(305699/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 60, 3],⟨areaIndex (2,3,4),true,(306093/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 2, 51],⟨areaIndex (2,3,8),false,(697909/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(697909/1000000)⟩, ⟨areaIndex (2,3,4),true,(306093/1000000)⟩, ⟨areaIndex (0,1,3),true,(305699/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(116091/1000000)⟩, ⟨areaIndex (0,1,8),true,(122959/1000000)⟩, ⟨areaIndex (3,4,7),true,(120093/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(119699/1000000)⟩, ⟨areaIndex (3,5,7),false,(33013/50000)⟩, ⟨areaIndex (2,7,9),true,(57931/500000)⟩,
   ⟨areaIndex (4,7,9),true,(28281/250000)⟩, ⟨areaIndex (3,4,7),true,(29721/250000)⟩, ⟨areaIndex (2,8,9),false,(638453/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[61, 3, 49],⟨areaIndex (2,4,5),true,(302091/1000000)⟩⟩, .regular ⟨.polynomial 21,[60, 9, 45],⟨areaIndex (2,8,9),true,(150931/500000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 73, 87, 77, 24],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 4,[83, 12, 82, 51, 19],⟨areaIndex (4,8,9),true,(29941/250000)⟩⟩,
   .regular ⟨.polynomial 7,[83, 48, 81, 0, 16],⟨areaIndex (4,7,9),true,(3539/31250)⟩⟩, .regular ⟨.polynomial 23,[80, 55, 76, 67, 2, 10, 23],⟨areaIndex (1,4,7),true,(14151/125000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 0, 11],⟨areaIndex (1,3,4),true,(326301/1000000)⟩⟩, .regular ⟨.polynomial 24,[69, 15, 2],⟨areaIndex (2,4,9),true,(32211/100000)⟩⟩,
   .regular ⟨.polynomial 12,[10],⟨areaIndex (0,3,4),false,(694301/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (0,1,4),false,(673699/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9],⟨areaIndex (2,4,9),false,(697909/1000000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(67789/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(67789/100000)⟩, ⟨areaIndex (2,4,9),false,(697909/1000000)⟩, ⟨areaIndex (0,1,4),false,(673699/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(694301/1000000)⟩, ⟨areaIndex (2,4,9),true,(32211/100000)⟩, ⟨areaIndex (1,3,4),true,(326301/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(14151/125000)⟩, ⟨areaIndex (4,7,9),true,(3539/31250)⟩, ⟨areaIndex (4,8,9),true,(29941/250000)⟩,
   ⟨areaIndex (1,2,5),true,(101513/1000000)⟩, ⟨areaIndex (2,8,9),true,(150931/500000)⟩, ⟨areaIndex (2,4,5),true,(302091/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[11],⟨areaIndex (2,3,4),false,(697909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[35, 83, 95, 19, 3, 4],⟨areaIndex (0,4,7),false,(75261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 69, 94, 95, 36, 53],⟨areaIndex (1,3,8),false,(375651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 63, 93, 95, 94, 10],⟨areaIndex (4,8,9),true,(124689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[56, 0, 92, 96, 56],⟨areaIndex (0,8,9),false,(41403/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[57, 1, 93, 97, 58, 6],⟨areaIndex (2,8,9),false,(124507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 62, 95, 96, 97, 2],⟨areaIndex (4,7,9),true,(57467/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 70, 88, 89, 91, 83, 17],⟨areaIndex (2,7,9),true,(59427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[35, 64, 88, 89, 13, 75, 74],⟨areaIndex (3,4,7),true,(121147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 0, 83, 86, 87, 20],⟨areaIndex (2,5,7),true,(66367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 1, 84, 87, 40, 79],⟨areaIndex (3,5,7),false,(652883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[23, 74, 82, 88, 110, 25, 27],⟨areaIndex (0,1,7),true,(25067/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25067/200000)⟩, ⟨areaIndex (3,5,7),false,(652883/1000000)⟩, ⟨areaIndex (2,5,7),true,(66367/500000)⟩,
   ⟨areaIndex (3,4,7),true,(121147/1000000)⟩, ⟨areaIndex (2,7,9),true,(59427/500000)⟩, ⟨areaIndex (4,7,9),true,(57467/500000)⟩,
   ⟨areaIndex (2,8,9),false,(124507/200000)⟩, ⟨areaIndex (0,8,9),false,(41403/62500)⟩, ⟨areaIndex (4,8,9),true,(124689/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(375651/500000)⟩, ⟨areaIndex (0,4,7),false,(75261/125000)⟩, ⟨areaIndex (2,3,4),false,(697909/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 68, 4, 83, 25, 79, 78],⟨areaIndex (3,4,7),true,(124833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 70, 76, 77, 27, 110, 1],⟨areaIndex (0,1,8),true,(127903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 71, 77, 78, 92, 4],⟨areaIndex (2,5,8),true,(29441/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 109, 97],⟨areaIndex (0,1,3),true,(62267/200000)⟩⟩,
   .regular ⟨.polynomial 18,[93, 90, 3],⟨areaIndex (2,3,4),true,(310833/1000000)⟩⟩, .regular ⟨.polynomial 20,[90, 2, 78],⟨areaIndex (2,4,5),true,(75941/250000)⟩⟩,
   .regular ⟨.polynomial 21,[89, 10, 74],⟨areaIndex (2,8,9),true,(152427/500000)⟩⟩, .regular ⟨.polynomial 3,[97, 93, 96, 1, 18],⟨areaIndex (2,5,7),true,(132957/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[112, 13, 111, 80, 18],⟨areaIndex (4,8,9),true,(124949/1000000)⟩⟩, .regular ⟨.polynomial 5,[99, 78, 1, 85, 10],⟨areaIndex (2,5,8),true,(23559/200000)⟩⟩,
   .regular ⟨.polynomial 7,[113, 78, 111, 1, 17],⟨areaIndex (4,7,9),true,(11497/100000)⟩⟩, .regular ⟨.polynomial 25,[88, 96, 80, 6, 87, 97, 23],⟨areaIndex (3,7,8),true,(46839/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(46839/500000)⟩, ⟨areaIndex (4,7,9),true,(11497/100000)⟩, ⟨areaIndex (2,5,8),true,(23559/200000)⟩,
   ⟨areaIndex (4,8,9),true,(124949/1000000)⟩, ⟨areaIndex (2,5,7),true,(132957/1000000)⟩, ⟨areaIndex (2,8,9),true,(152427/500000)⟩,
   ⟨areaIndex (2,4,5),true,(75941/250000)⟩, ⟨areaIndex (2,3,4),true,(310833/1000000)⟩, ⟨areaIndex (0,1,3),true,(62267/200000)⟩,
   ⟨areaIndex (2,5,8),true,(29441/250000)⟩, ⟨areaIndex (0,1,8),true,(127903/1000000)⟩, ⟨areaIndex (3,4,7),true,(124833/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[111, 86, 107, 98, 33, 11, 54],⟨areaIndex (1,4,7),true,(56869/500000)⟩⟩, .regular ⟨.polynomial 10,[107, 0, 12],⟨areaIndex (1,3,4),true,(331571/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 4, 90],⟨areaIndex (2,3,8),false,(139241/200000)⟩⟩, .regular ⟨.polynomial 11,[100, 5, 88],⟨areaIndex (2,4,5),true,(60759/200000)⟩⟩,
   .regular ⟨.polynomial 24,[102, 20, 5],⟨areaIndex (2,4,9),true,(40853/125000)⟩⟩, .regular ⟨.polynomial 27,[93, 5, 86],⟨areaIndex (3,5,7),true,(139839/500000)⟩⟩,
   .regular ⟨.polynomial 12,[14],⟨areaIndex (0,3,4),false,(137733/200000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(668429/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,9),false,(139241/200000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(84147/125000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (2,3,4),false,(139241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[69, 117, 129, 23, 3, 4],⟨areaIndex (0,4,7),false,(298613/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(298613/500000)⟩, ⟨areaIndex (2,3,4),false,(139241/200000)⟩, ⟨areaIndex (2,4,5),false,(84147/125000)⟩,
   ⟨areaIndex (2,4,9),false,(139241/200000)⟩, ⟨areaIndex (0,1,4),false,(668429/1000000)⟩, ⟨areaIndex (0,3,4),false,(137733/200000)⟩,
   ⟨areaIndex (3,5,7),true,(139839/500000)⟩, ⟨areaIndex (2,4,9),true,(40853/125000)⟩, ⟨areaIndex (2,4,5),true,(60759/200000)⟩,
   ⟨areaIndex (2,3,8),false,(139241/200000)⟩, ⟨areaIndex (1,3,4),true,(331571/1000000)⟩, ⟨areaIndex (1,4,7),true,(56869/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 103, 128, 129, 70, 87],⟨areaIndex (1,3,8),false,(750131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 97, 127, 129, 128, 14],⟨areaIndex (4,8,9),true,(31493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[90, 0, 126, 130, 90],⟨areaIndex (0,8,9),false,(132233/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[91, 1, 127, 131, 92, 6],⟨areaIndex (2,8,9),false,(310619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 96, 129, 130, 131, 2],⟨areaIndex (4,7,9),true,(115337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 17, 122, 123, 125, 117, 22],⟨areaIndex (2,7,9),true,(23853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 29, 116, 119, 120, 14],⟨areaIndex (2,5,7),true,(66643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 30, 117, 120, 73, 112],⟨areaIndex (3,5,7),false,(652261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[17, 20, 115, 121, 143, 28, 30],⟨areaIndex (0,1,7),true,(126827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 101, 3, 116, 28, 112, 111],⟨areaIndex (3,4,7),true,(125609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 103, 22, 110, 30, 143, 1],⟨areaIndex (0,1,8),true,(128953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 104, 23, 111, 125, 4],⟨areaIndex (2,5,8),true,(23591/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23591/200000)⟩, ⟨areaIndex (0,1,8),true,(128953/1000000)⟩, ⟨areaIndex (3,4,7),true,(125609/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126827/1000000)⟩, ⟨areaIndex (3,5,7),false,(652261/1000000)⟩, ⟨areaIndex (2,5,7),true,(66643/500000)⟩,
   ⟨areaIndex (2,7,9),true,(23853/200000)⟩, ⟨areaIndex (4,7,9),true,(115337/1000000)⟩, ⟨areaIndex (2,8,9),false,(310619/500000)⟩,
   ⟨areaIndex (0,8,9),false,(132233/200000)⟩, ⟨areaIndex (4,8,9),true,(31493/250000)⟩, ⟨areaIndex (1,3,8),false,(750131/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[3, 142, 130],⟨areaIndex (0,1,3),true,(312827/1000000)⟩⟩, .regular ⟨.polynomial 18,[126, 123, 3],⟨areaIndex (2,3,4),true,(311609/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[123, 2, 111],⟨areaIndex (2,4,5),true,(60791/200000)⟩⟩, .regular ⟨.polynomial 21,[122, 9, 107],⟨areaIndex (2,8,9),true,(61053/200000)⟩⟩,
   .regular ⟨.polynomial 3,[130, 126, 129, 1, 17],⟨areaIndex (2,5,7),true,(33327/250000)⟩⟩, .regular ⟨.polynomial 4,[145, 12, 144, 113, 17],⟨areaIndex (4,8,9),true,(126029/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[132, 111, 1, 118, 10],⟨areaIndex (2,5,8),true,(58979/500000)⟩⟩, .regular ⟨.polynomial 7,[146, 111, 144, 1, 16],⟨areaIndex (4,7,9),true,(23069/200000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 129, 113, 6, 120, 130, 22],⟨areaIndex (3,7,8),true,(47267/500000)⟩⟩, .regular ⟨.polynomial 23,[144, 119, 140, 131, 66, 11, 87],⟨areaIndex (1,4,7),true,(4553/40000)⟩⟩,
   .regular ⟨.polynomial 10,[140, 0, 12],⟨areaIndex (1,3,4),true,(166217/500000)⟩⟩, .regular ⟨.polynomial 26,[89, 4, 123],⟨areaIndex (2,3,8),false,(348021/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(348021/500000)⟩, ⟨areaIndex (1,3,4),true,(166217/500000)⟩, ⟨areaIndex (1,4,7),true,(4553/40000)⟩,
   ⟨areaIndex (3,7,8),true,(47267/500000)⟩, ⟨areaIndex (4,7,9),true,(23069/200000)⟩, ⟨areaIndex (2,5,8),true,(58979/500000)⟩,
   ⟨areaIndex (4,8,9),true,(126029/1000000)⟩, ⟨areaIndex (2,5,7),true,(33327/250000)⟩, ⟨areaIndex (2,8,9),true,(61053/200000)⟩,
   ⟨areaIndex (2,4,5),true,(60791/200000)⟩, ⟨areaIndex (2,3,4),true,(311609/1000000)⟩, ⟨areaIndex (0,1,3),true,(312827/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[133, 5, 121],⟨areaIndex (2,4,5),true,(151979/500000)⟩⟩, .regular ⟨.polynomial 24,[135, 19, 5],⟨areaIndex (2,4,9),true,(32761/100000)⟩⟩,
   .regular ⟨.polynomial 27,[126, 5, 119],⟨areaIndex (3,5,7),true,(140267/500000)⟩⟩, .regular ⟨.polynomial 12,[14],⟨areaIndex (0,3,4),false,(687173/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(333783/500000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,9),false,(348021/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(67239/100000)⟩⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (2,3,4),false,(348021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[102, 150, 162, 23, 3, 4],⟨areaIndex (0,4,7),false,(74501/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 136, 161, 162, 103, 120],⟨areaIndex (1,3,8),false,(374909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 130, 160, 162, 161, 14],⟨areaIndex (4,8,9),true,(7893/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[123, 0, 159, 163, 123],⟨areaIndex (0,8,9),false,(660849/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(660849/1000000)⟩, ⟨areaIndex (4,8,9),true,(7893/62500)⟩, ⟨areaIndex (1,3,8),false,(374909/500000)⟩,
   ⟨areaIndex (0,4,7),false,(74501/125000)⟩, ⟨areaIndex (2,3,4),false,(348021/500000)⟩, ⟨areaIndex (2,4,5),false,(67239/100000)⟩,
   ⟨areaIndex (2,4,9),false,(348021/500000)⟩, ⟨areaIndex (0,1,4),false,(333783/500000)⟩, ⟨areaIndex (0,3,4),false,(687173/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(140267/500000)⟩, ⟨areaIndex (2,4,9),true,(32761/100000)⟩, ⟨areaIndex (2,4,5),true,(151979/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[124, 1, 160, 164, 125, 6],⟨areaIndex (2,8,9),false,(77639/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 129, 162, 163, 164, 2],⟨areaIndex (4,7,9),true,(115437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 17, 155, 156, 158, 150, 22],⟨areaIndex (2,7,9),true,(119327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 29, 149, 152, 153, 14],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 30, 150, 153, 106, 145],⟨areaIndex (3,5,7),false,(652201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[17, 20, 148, 154, 176, 28, 30],⟨areaIndex (0,1,7),true,(5087/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 134, 3, 149, 28, 145, 144],⟨areaIndex (3,4,7),true,(31433/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 136, 22, 143, 30, 176, 1],⟨areaIndex (0,1,8),true,(129219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 137, 23, 144, 158, 4],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 175, 163],⟨areaIndex (0,1,3),true,(12527/40000)⟩⟩,
   .regular ⟨.polynomial 18,[159, 156, 3],⟨areaIndex (2,3,4),true,(77933/250000)⟩⟩, .regular ⟨.polynomial 19,[113, 2, 147],⟨areaIndex (2,3,8),false,(696027/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(696027/1000000)⟩, ⟨areaIndex (2,3,4),true,(77933/250000)⟩, ⟨areaIndex (0,1,3),true,(12527/40000)⟩,
   ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (0,1,8),true,(129219/1000000)⟩, ⟨areaIndex (3,4,7),true,(31433/250000)⟩,
   ⟨areaIndex (0,1,7),true,(5087/40000)⟩, ⟨areaIndex (3,5,7),false,(652201/1000000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119327/1000000)⟩, ⟨areaIndex (4,7,9),true,(115437/1000000)⟩, ⟨areaIndex (2,8,9),false,(77639/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[157, 3, 145],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩, .regular ⟨.polynomial 21,[156, 10, 141],⟨areaIndex (2,8,9),true,(305327/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[178, 12, 177, 146, 17],⟨areaIndex (4,8,9),true,(126303/1000000)⟩⟩, .regular ⟨.polynomial 7,[178, 143, 176, 0, 15],⟨areaIndex (4,7,9),true,(115439/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 161, 145, 5, 152, 162, 21],⟨areaIndex (3,7,8),true,(4739/50000)⟩⟩, .regular ⟨.polynomial 23,[176, 151, 172, 163, 98, 10, 119],⟨areaIndex (1,4,7),true,(113839/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[172, 0, 11],⟨areaIndex (1,3,4),true,(332571/1000000)⟩⟩, .regular ⟨.polynomial 24,[165, 16, 3],⟨areaIndex (2,4,9),true,(163883/500000)⟩⟩,
   .regular ⟨.polynomial 27,[156, 3, 149],⟨areaIndex (3,5,7),true,(14039/50000)⟩⟩, .regular ⟨.polynomial 12,[11],⟨areaIndex (0,3,4),false,(27473/40000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,4),false,(667429/1000000)⟩⟩, .regular ⟨.polynomial 14,[10],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(696027/1000000)⟩, ⟨areaIndex (0,1,4),false,(667429/1000000)⟩, ⟨areaIndex (0,3,4),false,(27473/40000)⟩,
   ⟨areaIndex (3,5,7),true,(14039/50000)⟩, ⟨areaIndex (2,4,9),true,(163883/500000)⟩, ⟨areaIndex (1,3,4),true,(332571/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(113839/1000000)⟩, ⟨areaIndex (3,7,8),true,(4739/50000)⟩, ⟨areaIndex (4,7,9),true,(115439/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(126303/1000000)⟩, ⟨areaIndex (2,8,9),true,(305327/1000000)⟩, ⟨areaIndex (2,4,5),true,(303973/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(336117/500000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[132, 180, 192, 20, 3, 4],⟨areaIndex (0,4,7),false,(148933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 166, 191, 192, 133, 150],⟨areaIndex (1,3,8),false,(149949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 160, 190, 192, 191, 12],⟨areaIndex (4,8,9),true,(126361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[153, 0, 189, 193, 153],⟨areaIndex (0,8,9),false,(82597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[154, 1, 190, 194, 155, 6],⟨areaIndex (2,8,9),false,(6211/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 159, 192, 193, 194, 2],⟨areaIndex (4,7,9),true,(5773/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 15, 185, 186, 188, 180, 18],⟨areaIndex (2,7,9),true,(119337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 26, 179, 182, 183, 20],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 27, 180, 183, 136, 175],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[23, 18, 178, 184, 206, 25, 27],⟨areaIndex (0,1,7),true,(63629/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(63629/500000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩,
   ⟨areaIndex (2,7,9),true,(119337/1000000)⟩, ⟨areaIndex (4,7,9),true,(5773/50000)⟩, ⟨areaIndex (2,8,9),false,(6211/10000)⟩,
   ⟨areaIndex (0,8,9),false,(82597/125000)⟩, ⟨areaIndex (4,8,9),true,(126361/1000000)⟩, ⟨areaIndex (1,3,8),false,(149949/200000)⟩,
   ⟨areaIndex (0,4,7),false,(148933/250000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,5),false,(336117/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 164, 3, 179, 25, 175, 174],⟨areaIndex (3,4,7),true,(125751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 166, 20, 173, 27, 206, 1],⟨areaIndex (0,1,8),true,(404/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 167, 21, 174, 188, 4],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.polynomial 17,[3, 205, 193],⟨areaIndex (0,1,3),true,(156629/500000)⟩⟩,
   .regular ⟨.polynomial 18,[189, 186, 3],⟨areaIndex (2,3,4),true,(311751/1000000)⟩⟩, .regular ⟨.polynomial 19,[143, 2, 177],⟨areaIndex (2,3,8),false,(27841/40000)⟩⟩,
   .regular ⟨.polynomial 20,[187, 3, 175],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 21,[186, 10, 171],⟨areaIndex (2,8,9),true,(305337/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[208, 12, 207, 176, 17],⟨areaIndex (4,8,9),true,(25273/200000)⟩⟩, .regular ⟨.polynomial 7,[208, 173, 206, 0, 15],⟨areaIndex (4,7,9),true,(115461/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 191, 175, 5, 182, 192, 21],⟨areaIndex (3,7,8),true,(94839/1000000)⟩⟩, .regular ⟨.polynomial 23,[206, 181, 202, 193, 128, 10, 149],⟨areaIndex (1,4,7),true,(113841/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(113841/1000000)⟩, ⟨areaIndex (3,7,8),true,(94839/1000000)⟩, ⟨areaIndex (4,7,9),true,(115461/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(25273/200000)⟩, ⟨areaIndex (2,8,9),true,(305337/1000000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩,
   ⟨areaIndex (2,3,8),false,(27841/40000)⟩, ⟨areaIndex (2,3,4),true,(311751/1000000)⟩, ⟨areaIndex (0,1,3),true,(156629/500000)⟩,
   ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (0,1,8),true,(404/3125)⟩, ⟨areaIndex (3,4,7),true,(125751/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[202, 0, 11],⟨areaIndex (1,3,4),true,(20787/62500)⟩⟩, .regular ⟨.polynomial 24,[195, 16, 3],⟨areaIndex (2,4,9),true,(163899/500000)⟩⟩,
   .regular ⟨.polynomial 27,[186, 3, 179],⟨areaIndex (3,5,7),true,(280839/1000000)⟩⟩, .regular ⟨.polynomial 12,[11],⟨areaIndex (0,3,4),false,(343371/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,4),false,(41713/62500)⟩⟩, .regular ⟨.polynomial 14,[10],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(336101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[161, 209, 221, 19, 2, 3],⟨areaIndex (0,4,7),false,(148917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[4, 195, 220, 221, 162, 179],⟨areaIndex (1,3,8),false,(23429/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 189, 219, 221, 220, 11],⟨areaIndex (4,8,9),true,(63189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[182, 0, 218, 222, 182],⟨areaIndex (0,8,9),false,(660759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[183, 1, 219, 223, 184, 5],⟨areaIndex (2,8,9),false,(310549/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(310549/500000)⟩, ⟨areaIndex (0,8,9),false,(660759/1000000)⟩, ⟨areaIndex (4,8,9),true,(63189/500000)⟩,
   ⟨areaIndex (1,3,8),false,(23429/31250)⟩, ⟨areaIndex (0,4,7),false,(148917/250000)⟩, ⟨areaIndex (2,4,5),false,(336101/500000)⟩,
   ⟨areaIndex (2,4,9),false,(27841/40000)⟩, ⟨areaIndex (0,1,4),false,(41713/62500)⟩, ⟨areaIndex (0,3,4),false,(343371/500000)⟩,
   ⟨areaIndex (3,5,7),true,(280839/1000000)⟩, ⟨areaIndex (2,4,9),true,(163899/500000)⟩, ⟨areaIndex (1,3,4),true,(20787/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 188, 221, 222, 223, 2],⟨areaIndex (4,7,9),true,(23093/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 14, 214, 215, 217, 209, 17],⟨areaIndex (2,7,9),true,(119339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[20, 15, 205, 211, 233, 22, 24],⟨areaIndex (0,1,7),true,(127277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 191, 1, 206, 22, 202, 201],⟨areaIndex (3,4,7),true,(62877/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 230, 218],⟨areaIndex (0,1,3),true,(313277/1000000)⟩⟩, .regular ⟨.polynomial 28,[219, 17, 1],⟨areaIndex (1,3,4),true,(66519/200000)⟩⟩,
   .regular ⟨.polynomial 18,[215, 212, 2],⟨areaIndex (2,3,4),true,(155877/500000)⟩⟩, .regular ⟨.polynomial 4,[231, 6, 230, 199, 11],⟨areaIndex (4,8,9),true,(126379/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[231, 196, 229, 0, 9],⟨areaIndex (4,7,9),true,(57733/500000)⟩⟩, .regular ⟨.polynomial 25,[18, 214, 198, 2, 205, 215, 14],⟨areaIndex (3,7,8),true,(23713/250000)⟩⟩,
   .regular ⟨.polynomial 24,[216, 8, 1],⟨areaIndex (2,4,9),true,(65561/200000)⟩⟩, .regular ⟨.polynomial 27,[207, 1, 200],⟨areaIndex (3,5,7),true,(70213/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(70213/250000)⟩, ⟨areaIndex (2,4,9),true,(65561/200000)⟩, ⟨areaIndex (3,7,8),true,(23713/250000)⟩,
   ⟨areaIndex (4,7,9),true,(57733/500000)⟩, ⟨areaIndex (4,8,9),true,(126379/1000000)⟩, ⟨areaIndex (2,3,4),true,(155877/500000)⟩,
   ⟨areaIndex (1,3,4),true,(66519/200000)⟩, ⟨areaIndex (0,1,3),true,(313277/1000000)⟩, ⟨areaIndex (3,4,7),true,(62877/500000)⟩,
   ⟨areaIndex (0,1,7),true,(127277/1000000)⟩, ⟨areaIndex (2,7,9),true,(119339/1000000)⟩, ⟨areaIndex (4,7,9),true,(23093/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[7],⟨areaIndex (0,3,4),false,(686723/1000000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (0,1,4),false,(133481/200000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(134439/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[181, 229, 241, 12, 1, 2],⟨areaIndex (0,4,7),false,(595653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[0, 208, 238, 240, 239, 7],⟨areaIndex (4,8,9),true,(63191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[201, 0, 237, 241, 201],⟨areaIndex (0,8,9),false,(132151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 206, 239, 240, 241, 1],⟨areaIndex (4,7,9),true,(115467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[19, 207, 17, 222, 12, 218, 217],⟨areaIndex (3,4,7),true,(25151/200000)⟩⟩,
   .regular ⟨.polynomial 18,[229, 226, 0],⟨areaIndex (2,3,4),true,(62351/200000)⟩⟩, .regular ⟨.polynomial 29,[227, 19, 2],⟨areaIndex (2,4,9),true,(163903/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 227, 211, 1, 218, 228, 7],⟨areaIndex (3,7,8),true,(18971/200000)⟩⟩, .regular ⟨.polynomial 27,[219, 0, 212],⟨areaIndex (3,5,7),true,(56171/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56171/200000)⟩, ⟨areaIndex (3,7,8),true,(18971/200000)⟩, ⟨areaIndex (2,4,9),true,(163903/500000)⟩,
   ⟨areaIndex (2,3,4),true,(62351/200000)⟩, ⟨areaIndex (3,4,7),true,(25151/200000)⟩, ⟨areaIndex (4,7,9),true,(115467/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(132151/200000)⟩, ⟨areaIndex (4,8,9),true,(63191/500000)⟩, ⟨areaIndex (0,4,7),false,(595653/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(134439/200000)⟩, ⟨areaIndex (0,1,4),false,(133481/200000)⟩, ⟨areaIndex (0,3,4),false,(686723/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(336097/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 230, 214, 4, 221, 231, 0],⟨areaIndex (3,7,8),true,(11857/125000)⟩⟩,
   .regular ⟨.polynomial 27,[222, 0, 215],⟨areaIndex (3,5,7),true,(35107/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(35107/125000)⟩, ⟨areaIndex (3,7,8),true,(11857/125000)⟩, ⟨areaIndex (2,4,5),false,(336097/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(35107/125000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmStage1
