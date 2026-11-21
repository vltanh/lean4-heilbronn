module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((143301/1000000),(397021/500000)), ((21133/200000),(645551/1000000)), ((269197/1000000),(434453/500000)), ((71/100),(1)), ((119863/1000000),(147893/250000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 1 2 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (4,5,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,1,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,4,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (4,5,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 45, 10],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 45, 10],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 46, 42],⟨areaIndex (4,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 30, 19],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[51, 47, 50, 48, 8],⟨areaIndex (0,8,9),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 40, 53, 41, 10],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 14, 26, 0, 2],⟨areaIndex (3,5,8),true,(95993/1000000)⟩⟩, .regular ⟨.polynomial 6,[52, 14, 49, 17, 6],⟨areaIndex (4,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 17, 52, 21, 6],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[52, 15, 4, 19, 6],⟨areaIndex (0,7,9),true,(1676/15625)⟩⟩,
   .regular ⟨.polynomial 9,[4, 63, 31, 62, 37, 60, 10],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 59, 46],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(286233/1000000)⟩, ⟨areaIndex (0,1,7),true,(100233/1000000)⟩, ⟨areaIndex (0,7,9),true,(1676/15625)⟩,
   ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (4,5,7),true,(51063/500000)⟩, ⟨areaIndex (3,5,8),true,(95993/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (0,8,9),true,(106603/1000000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (4,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 56, 3],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 12,[60, 54, 6],⟨areaIndex (0,3,5),true,(281993/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 4, 28],⟨areaIndex (0,3,9),true,(18329/62500)⟩⟩, .regular ⟨.polynomial 14,[7, 25, 22],⟨areaIndex (4,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (0,1,3),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (0,3,4),false,(713767/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[44],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 17,[42],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,5,9),false,(355937/500000)⟩⟩,
   .regular ⟨.polynomial 19,[41],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 20,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(355937/500000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,3,4),false,(713767/1000000)⟩, ⟨areaIndex (0,1,3),false,(355937/500000)⟩, ⟨areaIndex (4,5,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,3,9),true,(18329/62500)⟩, ⟨areaIndex (0,3,5),true,(281993/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 59, 72, 13, 10, 60],⟨areaIndex (3,5,7),true,(7969/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[7, 16, 69, 72, 10, 68],⟨areaIndex (0,8,9),true,(25727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[8, 17, 70, 73, 9, 7],⟨areaIndex (1,3,8),false,(78219/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[9, 18, 71, 74, 29, 44],⟨areaIndex (4,8,9),false,(319333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 46, 61, 63, 65, 54, 50],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[2, 44, 59, 64, 63, 48, 41],⟨areaIndex (4,5,7),true,(120643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[31, 42, 61, 62, 68, 54, 51],⟨areaIndex (2,7,8),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 6, 52, 58, 84, 19, 81],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 44, 52, 55, 85, 83, 82],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[13, 43, 4, 57, 12, 11],⟨areaIndex (2,5,7),false,(626823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 42, 3, 54, 63, 53, 52],⟨areaIndex (3,4,8),true,(30149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 43, 4, 55, 63, 10],⟨areaIndex (3,5,8),true,(30471/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(30471/250000)⟩, ⟨areaIndex (3,4,8),true,(30149/250000)⟩, ⟨areaIndex (2,5,7),false,(626823/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(116991/1000000)⟩, ⟨areaIndex (0,1,7),true,(152439/1000000)⟩, ⟨areaIndex (2,7,8),true,(112621/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(120643/1000000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (4,8,9),false,(319333/500000)⟩,
   ⟨areaIndex (1,3,8),false,(78219/125000)⟩, ⟨areaIndex (0,8,9),true,(25727/200000)⟩, ⟨areaIndex (3,5,7),true,(7969/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[8, 42, 46, 47, 79, 10],⟨areaIndex (0,7,9),true,(29947/250000)⟩⟩, .regular ⟨.polynomial 21,[5, 85, 72],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 82, 70],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 23,[86, 83, 4],⟨areaIndex (0,3,4),true,(76649/250000)⟩⟩,
   .regular ⟨.polynomial 24,[87, 81, 4],⟨areaIndex (0,3,5),true,(76971/250000)⟩⟩, .regular ⟨.polynomial 25,[89, 4, 55],⟨areaIndex (0,3,9),true,(76447/250000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 13, 52],⟨areaIndex (2,4,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 27,[63, 12, 51],⟨areaIndex (2,5,7),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 54, 51],⟨areaIndex (4,5,9),true,(306643/1000000)⟩⟩, .regular ⟨.polynomial 3,[92, 88, 3, 89, 27],⟨areaIndex (0,8,9),true,(65133/500000)⟩⟩,
   .regular ⟨.polynomial 29,[99, 82, 96, 85, 29],⟨areaIndex (1,2,5),true,(51407/500000)⟩⟩, .regular ⟨.polynomial 30,[0, 73, 84, 75, 25],⟨areaIndex (1,2,3),true,(3253/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3253/31250)⟩, ⟨areaIndex (1,2,5),true,(51407/500000)⟩, ⟨areaIndex (0,8,9),true,(65133/500000)⟩,
   ⟨areaIndex (4,5,9),true,(306643/1000000)⟩, ⟨areaIndex (2,5,7),true,(298621/1000000)⟩, ⟨areaIndex (2,4,9),true,(302991/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(76447/250000)⟩, ⟨areaIndex (0,3,5),true,(76971/250000)⟩, ⟨areaIndex (0,3,4),true,(76649/250000)⟩,
   ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (0,1,3),true,(338439/1000000)⟩, ⟨areaIndex (0,7,9),true,(29947/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[7, 83, 96, 84, 31],⟨areaIndex (3,5,7),true,(130887/1000000)⟩⟩, .regular ⟨.polynomial 5,[77, 57, 69, 0, 15],⟨areaIndex (3,5,8),true,(61193/500000)⟩⟩,
   .regular ⟨.polynomial 8,[93, 56, 4, 60, 22],⟨areaIndex (0,7,9),true,(60013/500000)⟩⟩, .regular ⟨.polynomial 31,[3, 21, 87, 75, 4, 69, 27],⟨areaIndex (1,4,7),true,(23887/250000)⟩⟩,
   .regular ⟨.polynomial 12,[99, 93, 2],⟨areaIndex (0,3,5),true,(154193/500000)⟩⟩, .regular ⟨.polynomial 13,[101, 2, 67],⟨areaIndex (0,3,9),true,(153013/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14],⟨areaIndex (0,1,3),false,(173351/250000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (0,3,4),false,(661561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (1,3,4),false,(697009/1000000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (2,4,5),false,(697009/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (2,5,9),false,(693357/1000000)⟩⟩, .regular ⟨.polynomial 32,[14],⟨areaIndex (3,4,9),false,(286747/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(286747/500000)⟩, ⟨areaIndex (2,5,9),false,(693357/1000000)⟩, ⟨areaIndex (2,4,5),false,(697009/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(697009/1000000)⟩, ⟨areaIndex (0,3,4),false,(661561/1000000)⟩, ⟨areaIndex (0,1,3),false,(173351/250000)⟩,
   ⟨areaIndex (0,3,9),true,(153013/500000)⟩, ⟨areaIndex (0,3,5),true,(154193/500000)⟩, ⟨areaIndex (1,4,7),true,(23887/250000)⟩,
   ⟨areaIndex (0,7,9),true,(60013/500000)⟩, ⟨areaIndex (3,5,8),true,(61193/500000)⟩, ⟨areaIndex (3,5,7),true,(130887/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(3253/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 96, 109, 29, 8, 97],⟨areaIndex (3,5,7),true,(3361/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[6, 27, 106, 109, 8, 105],⟨areaIndex (0,8,9),true,(7029/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[7, 28, 107, 110, 66, 3],⟨areaIndex (3,8,9),false,(646451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[8, 29, 108, 111, 66, 81],⟨areaIndex (4,8,9),false,(619611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[68, 79, 14, 113, 118, 17, 102],⟨areaIndex (1,2,7),true,(94691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 84, 14, 101, 103, 92, 23],⟨areaIndex (2,7,9),true,(60509/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[68, 79, 98, 99, 1, 91, 23],⟨areaIndex (2,7,8),true,(114869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[44, 6, 24, 95, 121, 30, 118],⟨areaIndex (0,1,7),true,(10863/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 81, 89, 92, 122, 30, 119],⟨areaIndex (0,1,8),true,(60509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[50, 80, 3, 94, 12, 11],⟨areaIndex (2,5,7),false,(606633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 79, 3, 91, 100, 90, 89],⟨areaIndex (3,4,8),true,(60757/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(60757/500000)⟩, ⟨areaIndex (2,5,7),false,(606633/1000000)⟩, ⟨areaIndex (0,1,8),true,(60509/500000)⟩,
   ⟨areaIndex (0,1,7),true,(10863/62500)⟩, ⟨areaIndex (2,7,8),true,(114869/1000000)⟩, ⟨areaIndex (2,7,9),true,(60509/500000)⟩,
   ⟨areaIndex (1,2,7),true,(94691/1000000)⟩, ⟨areaIndex (4,8,9),false,(619611/1000000)⟩, ⟨areaIndex (3,8,9),false,(646451/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(7029/50000)⟩, ⟨areaIndex (3,5,7),true,(3361/25000)⟩, ⟨areaIndex (1,2,5),true,(3253/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 80, 4, 92, 100, 10],⟨areaIndex (3,5,8),true,(31751/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[50, 80, 87, 11, 25, 12, 110],⟨areaIndex (1,2,7),true,(95621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[10, 80, 88, 89, 93, 86, 29],⟨areaIndex (4,5,7),true,(24747/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[10, 81, 85, 86, 118, 12],⟨areaIndex (0,7,9),true,(25053/200000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 124, 111],⟨areaIndex (0,1,3),true,(5622/15625)⟩⟩, .regular ⟨.polynomial 22,[7, 121, 109],⟨areaIndex (0,1,4),true,(153509/500000)⟩⟩,
   .regular ⟨.polynomial 23,[125, 122, 6],⟨areaIndex (0,3,4),true,(153757/500000)⟩⟩, .regular ⟨.polynomial 24,[126, 120, 6],⟨areaIndex (0,3,5),true,(78251/250000)⟩⟩,
   .regular ⟨.polynomial 25,[128, 4, 94],⟨areaIndex (0,3,9),true,(62253/200000)⟩⟩, .regular ⟨.polynomial 26,[105, 14, 91],⟨areaIndex (2,4,9),true,(153509/500000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 14, 90],⟨areaIndex (2,5,7),true,(300869/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 93, 90],⟨areaIndex (4,5,9),true,(61947/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(61947/200000)⟩, ⟨areaIndex (2,5,7),true,(300869/1000000)⟩, ⟨areaIndex (2,4,9),true,(153509/500000)⟩,
   ⟨areaIndex (0,3,9),true,(62253/200000)⟩, ⟨areaIndex (0,3,5),true,(78251/250000)⟩, ⟨areaIndex (0,3,4),true,(153757/500000)⟩,
   ⟨areaIndex (0,1,4),true,(153509/500000)⟩, ⟨areaIndex (0,1,3),true,(5622/15625)⟩, ⟨areaIndex (0,7,9),true,(25053/200000)⟩,
   ⟨areaIndex (4,5,7),true,(24747/200000)⟩, ⟨areaIndex (1,2,7),true,(95621/1000000)⟩, ⟨areaIndex (3,5,8),true,(31751/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[131, 127, 3, 128, 28],⟨areaIndex (0,8,9),true,(35329/250000)⟩⟩, .regular ⟨.polynomial 29,[138, 121, 135, 37, 30],⟨areaIndex (1,2,5),true,(107041/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 112, 123, 114, 27],⟨areaIndex (1,2,3),true,(107443/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 122, 135, 123, 32],⟨areaIndex (3,5,7),true,(6753/50000)⟩⟩,
   .regular ⟨.polynomial 5,[116, 96, 108, 0, 17],⟨areaIndex (3,5,8),true,(127099/1000000)⟩⟩, .regular ⟨.polynomial 8,[132, 95, 4, 99, 24],⟨areaIndex (0,7,9),true,(1959/15625)⟩⟩,
   .regular ⟨.polynomial 31,[3, 15, 126, 114, 4, 108, 66],⟨areaIndex (1,4,7),true,(96793/1000000)⟩⟩, .regular ⟨.polynomial 12,[138, 132, 2],⟨areaIndex (0,3,5),true,(313099/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[140, 2, 106],⟨areaIndex (0,3,9),true,(19461/62500)⟩⟩, .regular ⟨.polynomial 15,[14],⟨areaIndex (0,1,3),false,(346243/500000)⟩⟩,
   .regular ⟨.polynomial 15,[17],⟨areaIndex (0,3,4),false,(10003/15625)⟩⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (1,3,4),false,(346491/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(346491/500000)⟩, ⟨areaIndex (0,3,4),false,(10003/15625)⟩, ⟨areaIndex (0,1,3),false,(346243/500000)⟩,
   ⟨areaIndex (0,3,9),true,(19461/62500)⟩, ⟨areaIndex (0,3,5),true,(313099/1000000)⟩, ⟨areaIndex (1,4,7),true,(96793/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(1959/15625)⟩, ⟨areaIndex (3,5,8),true,(127099/1000000)⟩, ⟨areaIndex (3,5,7),true,(6753/50000)⟩,
   ⟨areaIndex (1,2,3),true,(107443/1000000)⟩, ⟨areaIndex (1,2,5),true,(107041/1000000)⟩, ⟨areaIndex (0,8,9),true,(35329/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[14],⟨areaIndex (2,4,5),false,(346491/500000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,5,9),false,(138053/200000)⟩⟩,
   .regular ⟨.polynomial 32,[14],⟨areaIndex (3,4,9),false,(285201/500000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(107443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 135, 148, 31, 8, 136],⟨areaIndex (3,5,7),true,(33813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[6, 29, 145, 148, 8, 144],⟨areaIndex (0,8,9),true,(146049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[7, 30, 146, 149, 105, 3],⟨areaIndex (3,8,9),false,(320653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[8, 31, 147, 150, 105, 120],⟨areaIndex (4,8,9),false,(305457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 122, 13, 139, 141, 130, 22],⟨areaIndex (2,7,9),true,(121721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[106, 117, 136, 137, 31, 129, 22],⟨areaIndex (2,7,8),true,(23041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 5, 23, 133, 159, 29, 156],⟨areaIndex (0,1,7),true,(36301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 119, 127, 130, 160, 29, 157],⟨areaIndex (0,1,8),true,(121721/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(121721/1000000)⟩, ⟨areaIndex (0,1,7),true,(36301/200000)⟩, ⟨areaIndex (2,7,8),true,(23041/200000)⟩,
   ⟨areaIndex (2,7,9),true,(121721/1000000)⟩, ⟨areaIndex (4,8,9),false,(305457/500000)⟩, ⟨areaIndex (3,8,9),false,(320653/500000)⟩,
   ⟨areaIndex (0,8,9),true,(146049/1000000)⟩, ⟨areaIndex (3,5,7),true,(33813/250000)⟩, ⟨areaIndex (1,2,5),true,(107443/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(285201/500000)⟩, ⟨areaIndex (2,5,9),false,(138053/200000)⟩, ⟨areaIndex (2,4,5),false,(346491/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[88, 118, 3, 132, 11, 10],⟨areaIndex (2,5,7),false,(301623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 117, 3, 129, 138, 128, 127],⟨areaIndex (3,4,8),true,(60837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 118, 4, 130, 138, 9],⟨areaIndex (3,5,8),true,(63921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[88, 118, 125, 10, 24, 11, 148],⟨areaIndex (1,2,7),true,(24103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[9, 118, 126, 127, 131, 124, 28],⟨areaIndex (4,5,7),true,(12443/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[9, 119, 123, 124, 156, 11],⟨areaIndex (0,7,9),true,(127881/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 162, 149],⟨areaIndex (0,1,3),true,(73501/200000)⟩⟩, .regular ⟨.polynomial 22,[7, 159, 147],⟨areaIndex (0,1,4),true,(307721/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[163, 160, 6],⟨areaIndex (0,3,4),true,(153837/500000)⟩⟩, .regular ⟨.polynomial 24,[164, 158, 6],⟨areaIndex (0,3,5),true,(156921/500000)⟩⟩,
   .regular ⟨.polynomial 25,[166, 4, 132],⟨areaIndex (0,3,9),true,(313881/1000000)⟩⟩, .regular ⟨.polynomial 26,[143, 14, 129],⟨areaIndex (2,4,9),true,(307721/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(307721/1000000)⟩, ⟨areaIndex (0,3,9),true,(313881/1000000)⟩, ⟨areaIndex (0,3,5),true,(156921/500000)⟩,
   ⟨areaIndex (0,3,4),true,(153837/500000)⟩, ⟨areaIndex (0,1,4),true,(307721/1000000)⟩, ⟨areaIndex (0,1,3),true,(73501/200000)⟩,
   ⟨areaIndex (0,7,9),true,(127881/1000000)⟩, ⟨areaIndex (4,5,7),true,(12443/100000)⟩, ⟨areaIndex (1,2,7),true,(24103/250000)⟩,
   ⟨areaIndex (3,5,8),true,(63921/500000)⟩, ⟨areaIndex (3,4,8),true,(60837/500000)⟩, ⟨areaIndex (2,5,7),false,(301623/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[140, 14, 128],⟨areaIndex (2,5,7),true,(60241/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 131, 128],⟨areaIndex (4,5,9),true,(31043/100000)⟩⟩,
   .regular ⟨.polynomial 3,[169, 165, 3, 166, 27],⟨areaIndex (0,8,9),true,(146413/1000000)⟩⟩, .regular ⟨.polynomial 29,[176, 159, 173, 36, 29],⟨areaIndex (1,2,5),true,(6727/62500)⟩⟩,
   .regular ⟨.polynomial 30,[0, 150, 161, 152, 26],⟨areaIndex (1,2,3),true,(27001/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 160, 173, 161, 31],⟨areaIndex (3,5,7),true,(135351/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[154, 134, 146, 0, 17],⟨areaIndex (3,5,8),true,(127857/1000000)⟩⟩, .regular ⟨.polynomial 8,[170, 133, 4, 137, 23],⟨areaIndex (0,7,9),true,(1999/15625)⟩⟩,
   .regular ⟨.polynomial 31,[3, 15, 164, 152, 4, 146, 104],⟨areaIndex (1,4,7),true,(24253/250000)⟩⟩, .regular ⟨.polynomial 12,[176, 170, 2],⟨areaIndex (0,3,5),true,(313857/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[178, 2, 144],⟨areaIndex (0,3,9),true,(19621/62500)⟩⟩, .regular ⟨.polynomial 15,[14],⟨areaIndex (0,1,3),false,(346163/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(346163/500000)⟩, ⟨areaIndex (0,3,9),true,(19621/62500)⟩, ⟨areaIndex (0,3,5),true,(313857/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(24253/250000)⟩, ⟨areaIndex (0,7,9),true,(1999/15625)⟩, ⟨areaIndex (3,5,8),true,(127857/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(135351/1000000)⟩, ⟨areaIndex (1,2,3),true,(27001/250000)⟩, ⟨areaIndex (1,2,5),true,(6727/62500)⟩,
   ⟨areaIndex (0,8,9),true,(146413/1000000)⟩, ⟨areaIndex (4,5,9),true,(31043/100000)⟩, ⟨areaIndex (2,5,7),true,(60241/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[17],⟨areaIndex (0,3,4),false,(126499/200000)⟩⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (1,3,4),false,(692279/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14],⟨areaIndex (2,4,5),false,(692279/1000000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,5,9),false,(68957/100000)⟩⟩,
   .regular ⟨.polynomial 32,[14],⟨areaIndex (3,4,9),false,(569707/1000000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(27001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 173, 186, 31, 8, 174],⟨areaIndex (3,5,7),true,(27077/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[6, 29, 183, 186, 8, 182],⟨areaIndex (0,8,9),true,(148203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[7, 30, 184, 187, 143, 3],⟨areaIndex (3,8,9),false,(639429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[8, 31, 185, 188, 143, 158],⟨areaIndex (4,8,9),false,(303819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 160, 13, 177, 179, 168, 22],⟨areaIndex (2,7,9),true,(24369/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[144, 155, 174, 175, 31, 167, 22],⟨areaIndex (2,7,8),true,(28831/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(28831/250000)⟩, ⟨areaIndex (2,7,9),true,(24369/200000)⟩, ⟨areaIndex (4,8,9),false,(303819/500000)⟩,
   ⟨areaIndex (3,8,9),false,(639429/1000000)⟩, ⟨areaIndex (0,8,9),true,(148203/1000000)⟩, ⟨areaIndex (3,5,7),true,(27077/200000)⟩,
   ⟨areaIndex (1,2,5),true,(27001/250000)⟩, ⟨areaIndex (3,4,9),false,(569707/1000000)⟩, ⟨areaIndex (2,5,9),false,(68957/100000)⟩,
   ⟨areaIndex (2,4,5),false,(692279/1000000)⟩, ⟨areaIndex (1,3,4),false,(692279/1000000)⟩, ⟨areaIndex (0,3,4),false,(126499/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 5, 23, 171, 197, 29, 194],⟨areaIndex (0,1,7),true,(1151/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 157, 165, 168, 198, 29, 195],⟨areaIndex (0,1,8),true,(24369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[126, 156, 3, 170, 11, 10],⟨areaIndex (2,5,7),false,(120527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 155, 3, 167, 176, 166, 165],⟨areaIndex (3,4,8),true,(121703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 156, 4, 168, 176, 9],⟨areaIndex (3,5,8),true,(15999/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[126, 156, 163, 10, 24, 11, 186],⟨areaIndex (1,2,7),true,(19309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[9, 156, 164, 165, 169, 162, 28],⟨areaIndex (4,5,7),true,(124623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[9, 157, 161, 162, 194, 11],⟨areaIndex (0,7,9),true,(1289/10000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 200, 187],⟨areaIndex (0,1,3),true,(4627/12500)⟩⟩, .regular ⟨.polynomial 22,[7, 197, 185],⟨areaIndex (0,1,4),true,(61569/200000)⟩⟩,
   .regular ⟨.polynomial 23,[201, 198, 6],⟨areaIndex (0,3,4),true,(307703/1000000)⟩⟩, .regular ⟨.polynomial 24,[202, 196, 6],⟨areaIndex (0,3,5),true,(39249/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(39249/125000)⟩, ⟨areaIndex (0,3,4),true,(307703/1000000)⟩, ⟨areaIndex (0,1,4),true,(61569/200000)⟩,
   ⟨areaIndex (0,1,3),true,(4627/12500)⟩, ⟨areaIndex (0,7,9),true,(1289/10000)⟩, ⟨areaIndex (4,5,7),true,(124623/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19309/200000)⟩, ⟨areaIndex (3,5,8),true,(15999/125000)⟩, ⟨areaIndex (3,4,8),true,(121703/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(120527/200000)⟩, ⟨areaIndex (0,1,8),true,(24369/200000)⟩, ⟨areaIndex (0,1,7),true,(1151/6250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[204, 4, 170],⟨areaIndex (0,3,9),true,(3149/10000)⟩⟩, .regular ⟨.polynomial 26,[181, 14, 167],⟨areaIndex (2,4,9),true,(61569/200000)⟩⟩,
   .regular ⟨.polynomial 27,[178, 14, 166],⟨areaIndex (2,5,7),true,(75331/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 169, 166],⟨areaIndex (4,5,9),true,(310623/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[207, 203, 3, 204, 27],⟨areaIndex (0,8,9),true,(29669/200000)⟩⟩, .regular ⟨.polynomial 30,[23, 187, 198, 189, 25],⟨areaIndex (1,2,3),true,(108163/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 197, 210, 198, 30],⟨areaIndex (3,5,7),true,(135403/1000000)⟩⟩, .regular ⟨.polynomial 5,[191, 171, 183, 0, 16],⟨areaIndex (3,5,8),true,(25599/200000)⟩⟩,
   .regular ⟨.polynomial 8,[207, 170, 3, 174, 22],⟨areaIndex (0,7,9),true,(64461/500000)⟩⟩, .regular ⟨.polynomial 31,[3, 14, 201, 189, 27, 183, 141],⟨areaIndex (1,4,7),true,(19419/200000)⟩⟩,
   .regular ⟨.polynomial 12,[213, 207, 2],⟨areaIndex (0,3,5),true,(62799/200000)⟩⟩, .regular ⟨.polynomial 13,[215, 2, 181],⟨areaIndex (0,3,9),true,(157461/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(157461/500000)⟩, ⟨areaIndex (0,3,5),true,(62799/200000)⟩, ⟨areaIndex (1,4,7),true,(19419/200000)⟩,
   ⟨areaIndex (0,7,9),true,(64461/500000)⟩, ⟨areaIndex (3,5,8),true,(25599/200000)⟩, ⟨areaIndex (3,5,7),true,(135403/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108163/1000000)⟩, ⟨areaIndex (0,8,9),true,(29669/200000)⟩, ⟨areaIndex (4,5,9),true,(310623/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(75331/250000)⟩, ⟨areaIndex (2,4,9),true,(61569/200000)⟩, ⟨areaIndex (0,3,9),true,(3149/10000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[13],⟨areaIndex (0,1,3),false,(692297/1000000)⟩⟩, .regular ⟨.polynomial 15,[16],⟨areaIndex (0,3,4),false,(7873/12500)⟩⟩,
   .regular ⟨.polynomial 16,[16],⟨areaIndex (1,3,4),false,(138431/200000)⟩⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (2,4,5),false,(138431/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (2,5,9),false,(689377/1000000)⟩⟩, .regular ⟨.polynomial 32,[13],⟨areaIndex (3,4,9),false,(284757/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(108163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 210, 223, 30, 8, 211],⟨areaIndex (3,5,7),true,(135409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[6, 28, 220, 223, 8, 219],⟨areaIndex (0,8,9),true,(148973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[7, 29, 221, 224, 180, 3],⟨areaIndex (3,8,9),false,(319389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[8, 30, 222, 225, 180, 195],⟨areaIndex (4,8,9),false,(606489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 197, 13, 214, 216, 205, 21],⟨areaIndex (2,7,9),true,(121867/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(121867/1000000)⟩, ⟨areaIndex (4,8,9),false,(606489/1000000)⟩, ⟨areaIndex (3,8,9),false,(319389/500000)⟩,
   ⟨areaIndex (0,8,9),true,(148973/1000000)⟩, ⟨areaIndex (3,5,7),true,(135409/1000000)⟩, ⟨areaIndex (1,2,5),true,(108163/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(284757/500000)⟩, ⟨areaIndex (2,5,9),false,(689377/1000000)⟩, ⟨areaIndex (2,4,5),false,(138431/200000)⟩,
   ⟨areaIndex (1,3,4),false,(138431/200000)⟩, ⟨areaIndex (0,3,4),false,(7873/12500)⟩, ⟨areaIndex (0,1,3),false,(692297/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[181, 192, 211, 212, 30, 204, 21],⟨areaIndex (2,7,8),true,(2307/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[157, 5, 22, 208, 234, 28, 231],⟨areaIndex (0,1,7),true,(92539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 194, 202, 205, 235, 28, 232],⟨areaIndex (0,1,8),true,(121867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[163, 193, 3, 207, 11, 10],⟨areaIndex (2,5,7),false,(301259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 192, 3, 204, 213, 203, 202],⟨areaIndex (3,4,8),true,(121709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 193, 4, 205, 213, 9],⟨areaIndex (3,5,8),true,(128021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[163, 193, 200, 10, 24, 11, 223],⟨areaIndex (1,2,7),true,(96583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[9, 193, 201, 202, 206, 199, 27],⟨areaIndex (4,5,7),true,(124683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[9, 194, 198, 199, 231, 11],⟨areaIndex (0,7,9),true,(64631/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 237, 224],⟨areaIndex (0,1,3),true,(185539/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 234, 222],⟨areaIndex (0,1,4),true,(307867/1000000)⟩⟩, .regular ⟨.polynomial 23,[238, 235, 6],⟨areaIndex (0,3,4),true,(307709/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(307709/1000000)⟩, ⟨areaIndex (0,1,4),true,(307867/1000000)⟩, ⟨areaIndex (0,1,3),true,(185539/500000)⟩,
   ⟨areaIndex (0,7,9),true,(64631/500000)⟩, ⟨areaIndex (4,5,7),true,(124683/1000000)⟩, ⟨areaIndex (1,2,7),true,(96583/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(128021/1000000)⟩, ⟨areaIndex (3,4,8),true,(121709/1000000)⟩, ⟨areaIndex (2,5,7),false,(301259/500000)⟩,
   ⟨areaIndex (0,1,8),true,(121867/1000000)⟩, ⟨areaIndex (0,1,7),true,(92539/500000)⟩, ⟨areaIndex (2,7,8),true,(2307/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[239, 233, 6],⟨areaIndex (0,3,5),true,(314021/1000000)⟩⟩, .regular ⟨.polynomial 25,[241, 4, 207],⟨areaIndex (0,3,9),true,(157631/500000)⟩⟩,
   .regular ⟨.polynomial 26,[218, 14, 204],⟨areaIndex (2,4,9),true,(307867/1000000)⟩⟩, .regular ⟨.polynomial 27,[215, 14, 203],⟨areaIndex (2,5,7),true,(6027/20000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 206, 203],⟨areaIndex (4,5,9),true,(310683/1000000)⟩⟩, .regular ⟨.polynomial 3,[244, 240, 3, 241, 27],⟨areaIndex (0,8,9),true,(4657/31250)⟩⟩,
   .regular ⟨.polynomial 30,[23, 224, 235, 226, 25],⟨areaIndex (1,2,3),true,(21643/200000)⟩⟩, .regular ⟨.polynomial 8,[242, 205, 1, 209, 20],⟨areaIndex (0,7,9),true,(12927/100000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 12, 236, 224, 25, 218, 176],⟨areaIndex (1,4,7),true,(48563/500000)⟩⟩, .regular ⟨.polynomial 13,[249, 1, 215],⟨areaIndex (0,3,9),true,(31527/100000)⟩⟩,
   .regular ⟨.polynomial 15,[10],⟨areaIndex (0,1,3),false,(692291/1000000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (0,3,4),false,(314461/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(314461/500000)⟩, ⟨areaIndex (0,1,3),false,(692291/1000000)⟩, ⟨areaIndex (0,3,9),true,(31527/100000)⟩,
   ⟨areaIndex (1,4,7),true,(48563/500000)⟩, ⟨areaIndex (0,7,9),true,(12927/100000)⟩, ⟨areaIndex (1,2,3),true,(21643/200000)⟩,
   ⟨areaIndex (0,8,9),true,(4657/31250)⟩, ⟨areaIndex (4,5,9),true,(310683/1000000)⟩, ⟨areaIndex (2,5,7),true,(6027/20000)⟩,
   ⟨areaIndex (2,4,9),true,(307867/1000000)⟩, ⟨areaIndex (0,3,9),true,(157631/500000)⟩, ⟨areaIndex (0,3,5),true,(314021/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[13],⟨areaIndex (1,3,4),false,(692133/1000000)⟩⟩, .regular ⟨.polynomial 17,[10],⟨areaIndex (2,4,5),false,(692133/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,5,9),false,(689317/1000000)⟩⟩, .regular ⟨.polynomial 32,[10],⟨areaIndex (3,4,9),false,(284727/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (1,2,5),true,(21643/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 244, 257, 27, 16, 245],⟨areaIndex (3,5,7),true,(67707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[6, 25, 254, 257, 8, 253],⟨areaIndex (0,8,9),true,(74621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[7, 26, 255, 258, 214, 3],⟨areaIndex (3,8,9),false,(638553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[8, 27, 256, 259, 214, 229],⟨areaIndex (4,8,9),false,(60609/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 231, 12, 248, 250, 239, 18],⟨areaIndex (2,7,9),true,(121871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[215, 226, 245, 246, 27, 238, 18],⟨areaIndex (2,7,8),true,(115357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[191, 5, 19, 242, 268, 25, 265],⟨areaIndex (0,1,7),true,(185391/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(185391/1000000)⟩, ⟨areaIndex (2,7,8),true,(115357/1000000)⟩, ⟨areaIndex (2,7,9),true,(121871/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(60609/100000)⟩, ⟨areaIndex (3,8,9),false,(638553/1000000)⟩, ⟨areaIndex (0,8,9),true,(74621/500000)⟩,
   ⟨areaIndex (3,5,7),true,(67707/500000)⟩, ⟨areaIndex (1,2,5),true,(21643/200000)⟩, ⟨areaIndex (3,4,9),false,(284727/500000)⟩,
   ⟨areaIndex (2,5,9),false,(689317/1000000)⟩, ⟨areaIndex (2,4,5),false,(692133/1000000)⟩, ⟨areaIndex (1,3,4),false,(692133/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[196, 226, 2, 240, 10, 9],⟨areaIndex (2,5,7),false,(301247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 225, 2, 237, 246, 236, 235],⟨areaIndex (3,4,8),true,(12171/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 226, 3, 238, 246, 8],⟨areaIndex (3,5,8),true,(128027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[196, 226, 233, 9, 20, 10, 256],⟨areaIndex (1,2,7),true,(19319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[8, 226, 234, 235, 239, 232, 23],⟨areaIndex (4,5,7),true,(124703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[8, 227, 231, 232, 264, 10],⟨areaIndex (0,7,9),true,(129389/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 270, 257],⟨areaIndex (0,1,3),true,(371391/1000000)⟩⟩, .regular ⟨.polynomial 23,[270, 267, 5],⟨areaIndex (0,3,4),true,(30771/100000)⟩⟩,
   .regular ⟨.polynomial 24,[271, 265, 5],⟨areaIndex (0,3,5),true,(314027/1000000)⟩⟩, .regular ⟨.polynomial 25,[273, 3, 239],⟨areaIndex (0,3,9),true,(315389/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[250, 12, 236],⟨areaIndex (2,4,9),true,(307871/1000000)⟩⟩, .regular ⟨.polynomial 27,[247, 12, 235],⟨areaIndex (2,5,7),true,(301357/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(301357/1000000)⟩, ⟨areaIndex (2,4,9),true,(307871/1000000)⟩, ⟨areaIndex (0,3,9),true,(315389/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(314027/1000000)⟩, ⟨areaIndex (0,3,4),true,(30771/100000)⟩, ⟨areaIndex (0,1,3),true,(371391/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(129389/1000000)⟩, ⟨areaIndex (4,5,7),true,(124703/1000000)⟩, ⟨areaIndex (1,2,7),true,(19319/200000)⟩,
   ⟨areaIndex (3,5,8),true,(128027/1000000)⟩, ⟨areaIndex (3,4,8),true,(12171/100000)⟩, ⟨areaIndex (2,5,7),false,(301247/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[7, 238, 235],⟨areaIndex (4,5,9),true,(310703/1000000)⟩⟩, .regular ⟨.polynomial 3,[276, 272, 3, 273, 25],⟨areaIndex (0,8,9),true,(7463/50000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 256, 267, 258, 23],⟨areaIndex (1,2,3),true,(108231/1000000)⟩⟩, .regular ⟨.polynomial 8,[274, 237, 1, 241, 18],⟨areaIndex (0,7,9),true,(129391/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[280, 0, 246],⟨areaIndex (0,3,9),true,(315391/1000000)⟩⟩, .regular ⟨.polynomial 15,[9],⟨areaIndex (0,1,3),false,(69229/100000)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (0,3,4),false,(628609/1000000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (2,4,5),false,(692129/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,5,9),false,(689297/1000000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (1,2,5),true,(108231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 273, 286, 22, 13, 274],⟨areaIndex (3,5,7),true,(27083/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[4, 21, 283, 286, 6, 282],⟨areaIndex (0,8,9),true,(29867/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(29867/200000)⟩, ⟨areaIndex (3,5,7),true,(27083/200000)⟩, ⟨areaIndex (1,2,5),true,(108231/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(689297/1000000)⟩, ⟨areaIndex (2,4,5),false,(692129/1000000)⟩, ⟨areaIndex (0,3,4),false,(628609/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(69229/100000)⟩, ⟨areaIndex (0,3,9),true,(315391/1000000)⟩, ⟨areaIndex (0,7,9),true,(129391/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108231/1000000)⟩, ⟨areaIndex (0,8,9),true,(7463/50000)⟩, ⟨areaIndex (4,5,9),true,(310703/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[5, 22, 284, 287, 242, 257],⟨areaIndex (4,8,9),false,(302977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[242, 253, 272, 273, 21, 265, 13],⟨areaIndex (2,7,8),true,(115359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[218, 3, 14, 269, 295, 19, 292],⟨areaIndex (0,1,7),true,(185497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[223, 253, 29, 267, 7, 6],⟨areaIndex (2,5,7),false,(75311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 252, 2, 264, 272, 5],⟨areaIndex (3,5,8),true,(32007/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[222, 252, 259, 6, 14, 7, 282],⟨areaIndex (1,2,7),true,(96599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 252, 256, 257, 289, 6],⟨areaIndex (0,7,9),true,(16179/125000)⟩⟩, .regular ⟨.polynomial 21,[4, 295, 282],⟨areaIndex (0,1,3),true,(371497/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[295, 289, 3],⟨areaIndex (0,3,5),true,(78507/250000)⟩⟩, .regular ⟨.polynomial 25,[297, 2, 263],⟨areaIndex (0,3,9),true,(39429/125000)⟩⟩,
   .regular ⟨.polynomial 27,[270, 8, 258],⟨areaIndex (2,5,7),true,(301359/1000000)⟩⟩, .regular ⟨.polynomial 3,[298, 294, 1, 295, 16],⟨areaIndex (0,8,9),true,(149341/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(149341/1000000)⟩, ⟨areaIndex (2,5,7),true,(301359/1000000)⟩, ⟨areaIndex (0,3,9),true,(39429/125000)⟩,
   ⟨areaIndex (0,3,5),true,(78507/250000)⟩, ⟨areaIndex (0,1,3),true,(371497/1000000)⟩, ⟨areaIndex (0,7,9),true,(16179/125000)⟩,
   ⟨areaIndex (1,2,7),true,(96599/1000000)⟩, ⟨areaIndex (3,5,8),true,(32007/250000)⟩, ⟨areaIndex (2,5,7),false,(75311/125000)⟩,
   ⟨areaIndex (0,1,7),true,(185497/1000000)⟩, ⟨areaIndex (2,7,8),true,(115359/1000000)⟩, ⟨areaIndex (4,8,9),false,(302977/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[295, 258, 0, 262, 11],⟨areaIndex (0,7,9),true,(129433/1000000)⟩⟩, .regular ⟨.polynomial 13,[301, 0, 267],⟨areaIndex (0,3,9),true,(315433/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (0,3,4),false,(628503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[0, 37, 299, 302, 1, 298],⟨areaIndex (0,8,9),true,(74683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[1, 38, 300, 303, 258, 273],⟨areaIndex (4,8,9),false,(605907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[258, 269, 288, 289, 11, 281, 6],⟨areaIndex (2,7,8),true,(721/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[234, 19, 7, 285, 311, 10, 308],⟨areaIndex (0,1,7),true,(185533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[2, 265, 269, 270, 302, 3],⟨areaIndex (0,7,9),true,(129447/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 308, 295],⟨areaIndex (0,1,3),true,(371533/1000000)⟩⟩, .regular ⟨.polynomial 25,[309, 1, 275],⟨areaIndex (0,3,9),true,(315447/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[282, 4, 270],⟨areaIndex (2,5,7),true,(3767/12500)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,3,4),false,(628467/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(628467/1000000)⟩, ⟨areaIndex (2,5,7),true,(3767/12500)⟩, ⟨areaIndex (0,3,9),true,(315447/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(371533/1000000)⟩, ⟨areaIndex (0,7,9),true,(129447/1000000)⟩, ⟨areaIndex (0,1,7),true,(185533/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(721/6250)⟩, ⟨areaIndex (4,8,9),false,(605907/1000000)⟩, ⟨areaIndex (0,8,9),true,(74683/500000)⟩,
   ⟨areaIndex (0,3,4),false,(628503/1000000)⟩, ⟨areaIndex (0,3,9),true,(315433/1000000)⟩, ⟨areaIndex (0,7,9),true,(129433/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[0, 46, 308, 311, 2, 307],⟨areaIndex (0,8,9),true,(149377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[1, 47, 309, 312, 267, 282],⟨areaIndex (4,8,9),false,(151473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[242, 27, 3, 293, 319, 5, 316],⟨areaIndex (0,1,7),true,(37109/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 273, 277, 278, 310, 2],⟨areaIndex (0,7,9),true,(32363/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 316, 303],⟨areaIndex (0,1,3),true,(74309/200000)⟩⟩, .regular ⟨.polynomial 25,[317, 1, 283],⟨areaIndex (0,3,9),true,(78863/250000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,3,4),false,(125691/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[0, 53, 315, 318, 1, 314],⟨areaIndex (0,8,9),true,(7469/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[1, 54, 316, 319, 274, 289],⟨areaIndex (4,8,9),false,(302943/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[0, 279, 283, 284, 316, 1],⟨areaIndex (0,7,9),true,(129453/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(129453/1000000)⟩, ⟨areaIndex (4,8,9),false,(302943/500000)⟩, ⟨areaIndex (0,8,9),true,(7469/50000)⟩,
   ⟨areaIndex (0,3,4),false,(125691/200000)⟩, ⟨areaIndex (0,3,9),true,(78863/250000)⟩, ⟨areaIndex (0,1,3),true,(74309/200000)⟩,
   ⟨areaIndex (0,7,9),true,(32363/250000)⟩, ⟨areaIndex (0,1,7),true,(37109/200000)⟩, ⟨areaIndex (4,8,9),false,(151473/250000)⟩,
   ⟨areaIndex (0,8,9),true,(149377/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(78507/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(78863/250000)⟩,
   ⟨areaIndex (0,7,9),true,(129453/1000000)⟩, ⟨areaIndex (0,8,9),true,(7469/50000)⟩, ⟨areaIndex (3,5,8),true,(32007/250000)⟩]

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
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmStage0
