module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((27991/100000),(907/1000)), ((119863/1000000),(694969/1000000)), ((21133/200000),(788577/1000000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(911779913/1226562500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (911779913/1226562500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
  [.regular ⟨.polynomial 0,[4, 42, 12],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 47, 12],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 48, 43],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 33, 28],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 31, 34, 32, 5],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 4,[51, 17, 50, 18, 4],⟨areaIndex (4,8,9),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[37, 16, 1, 23, 2],⟨areaIndex (2,5,8),true,(47613/500000)⟩⟩, .regular ⟨.polynomial 6,[53, 30, 48, 33, 4],⟨areaIndex (0,2,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 17, 50, 2, 6],⟨areaIndex (4,7,9),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 8,[37, 44, 24, 49, 36, 45, 12],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 28, 37, 46, 48, 32, 10],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩, .regular ⟨.polynomial 10,[46, 0, 32],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(26777/250000)⟩, ⟨areaIndex (0,2,8),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(47613/500000)⟩,
   ⟨areaIndex (4,8,9),true,(105441/1000000)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[38, 5, 26],⟨areaIndex (2,4,5),true,(140613/500000)⟩⟩, .regular ⟨.polynomial 12,[63],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 12,[67],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,9),false,(359387/500000)⟩⟩, .regular ⟨.polynomial 15,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (2,3,4),false,(359387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 55, 69, 71, 4, 5],⟨areaIndex (0,4,7),false,(626751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[28, 47, 67, 13, 29, 58, 23],⟨areaIndex (1,8,9),false,(774229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 68, 70, 8, 25],⟨areaIndex (1,3,8),false,(756597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 36, 66, 69, 68, 14],⟨areaIndex (4,8,9),true,(118871/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(118871/1000000)⟩, ⟨areaIndex (1,3,8),false,(756597/1000000)⟩, ⟨areaIndex (1,8,9),false,(774229/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(626751/1000000)⟩, ⟨areaIndex (2,3,4),false,(359387/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(359387/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,5),true,(140613/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[28, 0, 65, 70, 28],⟨areaIndex (0,8,9),false,(334133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[29, 1, 66, 71, 31, 8],⟨areaIndex (2,8,9),false,(639479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 35, 68, 69, 76, 46, 45],⟨areaIndex (3,4,7),true,(29721/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 36, 69, 70, 72, 3],⟨areaIndex (4,7,9),true,(28281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 44, 62, 63, 65, 57, 51],⟨areaIndex (2,7,9),true,(57931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 2, 56, 59, 11, 51],⟨areaIndex (3,5,7),false,(33013/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 48, 20, 60, 84, 83, 82],⟨areaIndex (0,1,7),true,(119699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 40, 2, 55, 63, 51, 50],⟨areaIndex (3,4,7),true,(2401/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 42, 48, 49, 85, 84, 1],⟨areaIndex (0,1,8),true,(122959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 43, 49, 50, 64, 23],⟨areaIndex (2,5,8),true,(116091/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 83, 69],⟨areaIndex (0,1,3),true,(305699/1000000)⟩⟩, .regular ⟨.polynomial 18,[65, 62, 3],⟨areaIndex (2,3,4),true,(6121/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(6121/20000)⟩, ⟨areaIndex (0,1,3),true,(305699/1000000)⟩, ⟨areaIndex (2,5,8),true,(116091/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122959/1000000)⟩, ⟨areaIndex (3,4,7),true,(2401/20000)⟩, ⟨areaIndex (0,1,7),true,(119699/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(33013/50000)⟩, ⟨areaIndex (2,7,9),true,(57931/500000)⟩, ⟨areaIndex (4,7,9),true,(28281/250000)⟩,
   ⟨areaIndex (3,4,7),true,(29721/250000)⟩, ⟨areaIndex (2,8,9),false,(639479/1000000)⟩, ⟨areaIndex (0,8,9),false,(334133/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[18, 2, 53],⟨areaIndex (2,3,8),false,(697909/1000000)⟩⟩, .regular ⟨.polynomial 20,[63, 3, 51],⟨areaIndex (2,4,5),true,(302091/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[62, 9, 47],⟨areaIndex (2,8,9),true,(150931/500000)⟩⟩, .regular ⟨.polynomial 22,[93, 75, 91, 79, 25],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[86, 12, 85, 53, 19],⟨areaIndex (4,8,9),true,(29941/250000)⟩⟩, .regular ⟨.polynomial 7,[86, 50, 83, 0, 16],⟨areaIndex (4,7,9),true,(3539/31250)⟩⟩,
   .regular ⟨.polynomial 23,[82, 57, 78, 69, 2, 10, 24],⟨areaIndex (1,4,7),true,(113203/1000000)⟩⟩, .regular ⟨.polynomial 10,[78, 0, 11],⟨areaIndex (1,3,4),true,(326253/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[71, 15, 2],⟨areaIndex (2,4,9),true,(32211/100000)⟩⟩, .regular ⟨.polynomial 12,[10],⟨areaIndex (0,3,4),false,(694301/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (0,1,4),false,(673747/1000000)⟩⟩, .regular ⟨.polynomial 14,[9],⟨areaIndex (2,4,9),false,(697909/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(697909/1000000)⟩, ⟨areaIndex (0,1,4),false,(673747/1000000)⟩, ⟨areaIndex (0,3,4),false,(694301/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(32211/100000)⟩, ⟨areaIndex (1,3,4),true,(326253/1000000)⟩, ⟨areaIndex (1,4,7),true,(113203/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3539/31250)⟩, ⟨areaIndex (4,8,9),true,(29941/250000)⟩, ⟨areaIndex (1,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(150931/500000)⟩, ⟨areaIndex (2,4,5),true,(302091/1000000)⟩, ⟨areaIndex (2,3,8),false,(697909/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(67789/100000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (2,3,4),false,(697909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[36, 85, 99, 19, 3, 4],⟨areaIndex (0,4,7),false,(301047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 71, 97, 99, 37, 54],⟨areaIndex (1,3,8),false,(375651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[57, 69, 96, 100, 106, 92, 12],⟨areaIndex (1,2,8),true,(93899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 66, 96, 99, 98, 11],⟨areaIndex (4,8,9),true,(7793/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[58, 0, 95, 100, 58],⟨areaIndex (0,8,9),false,(662449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[59, 1, 96, 101, 61, 7],⟨areaIndex (2,8,9),false,(623611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 65, 98, 99, 110, 3, 93],⟨areaIndex (1,2,7),true,(46563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 66, 99, 100, 102, 3],⟨areaIndex (4,7,9),true,(57467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 74, 92, 93, 95, 87, 19],⟨areaIndex (2,7,9),true,(59427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[37, 68, 92, 93, 15, 79, 78],⟨areaIndex (3,4,7),true,(60509/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(60509/500000)⟩, ⟨areaIndex (2,7,9),true,(59427/500000)⟩, ⟨areaIndex (4,7,9),true,(57467/500000)⟩,
   ⟨areaIndex (1,2,7),true,(46563/500000)⟩, ⟨areaIndex (2,8,9),false,(623611/1000000)⟩, ⟨areaIndex (0,8,9),false,(662449/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7793/62500)⟩, ⟨areaIndex (1,2,8),true,(93899/1000000)⟩, ⟨areaIndex (1,3,8),false,(375651/500000)⟩,
   ⟨areaIndex (0,4,7),false,(301047/500000)⟩, ⟨areaIndex (2,3,4),false,(697909/1000000)⟩, ⟨areaIndex (2,4,5),false,(67789/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 0, 87, 90, 91, 22],⟨areaIndex (2,5,7),true,(66367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 1, 88, 91, 43, 83],⟨areaIndex (3,5,7),false,(652883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 2, 89, 92, 13, 43],⟨areaIndex (4,5,7),false,(269001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[26, 79, 87, 93, 117, 28, 30],⟨areaIndex (0,1,7),true,(25067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 73, 5, 88, 28, 84, 83],⟨areaIndex (3,4,7),true,(31193/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 75, 81, 82, 30, 117, 1],⟨areaIndex (0,1,8),true,(127903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 76, 82, 83, 97, 5],⟨areaIndex (2,5,8),true,(29441/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 77, 80, 81, 106, 27, 10],⟨areaIndex (1,2,8),true,(94493/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 117, 103],⟨areaIndex (0,1,3),true,(62267/200000)⟩⟩, .regular ⟨.polynomial 18,[99, 96, 4],⟨areaIndex (2,3,4),true,(77693/250000)⟩⟩,
   .regular ⟨.polynomial 20,[96, 3, 84],⟨areaIndex (2,4,5),true,(75941/250000)⟩⟩, .regular ⟨.polynomial 21,[95, 12, 80],⟨areaIndex (2,8,9),true,(152427/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(152427/500000)⟩, ⟨areaIndex (2,4,5),true,(75941/250000)⟩, ⟨areaIndex (2,3,4),true,(77693/250000)⟩,
   ⟨areaIndex (0,1,3),true,(62267/200000)⟩, ⟨areaIndex (1,2,8),true,(94493/1000000)⟩, ⟨areaIndex (2,5,8),true,(29441/250000)⟩,
   ⟨areaIndex (0,1,8),true,(127903/1000000)⟩, ⟨areaIndex (3,4,7),true,(31193/250000)⟩, ⟨areaIndex (0,1,7),true,(25067/200000)⟩,
   ⟨areaIndex (4,5,7),false,(269001/500000)⟩, ⟨areaIndex (3,5,7),false,(652883/1000000)⟩, ⟨areaIndex (2,5,7),true,(66367/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[103, 99, 102, 1, 22],⟨areaIndex (2,5,7),true,(132957/1000000)⟩⟩, .regular ⟨.polynomial 4,[119, 15, 118, 86, 22],⟨areaIndex (4,8,9),true,(31237/250000)⟩⟩,
   .regular ⟨.polynomial 5,[105, 84, 1, 91, 12],⟨areaIndex (2,5,8),true,(23559/200000)⟩⟩, .regular ⟨.polynomial 7,[120, 84, 117, 1, 20],⟨areaIndex (4,7,9),true,(11497/100000)⟩⟩,
   .regular ⟨.polynomial 25,[94, 102, 86, 6, 93, 103, 27],⟨areaIndex (3,7,8),true,(93669/1000000)⟩⟩, .regular ⟨.polynomial 23,[117, 92, 113, 104, 37, 12, 59],⟨areaIndex (1,4,7),true,(28433/250000)⟩⟩,
   .regular ⟨.polynomial 10,[113, 0, 13],⟨areaIndex (1,3,4),true,(20719/62500)⟩⟩, .regular ⟨.polynomial 26,[61, 4, 96],⟨areaIndex (2,3,8),false,(139241/200000)⟩⟩,
   .regular ⟨.polynomial 11,[106, 5, 94],⟨areaIndex (2,4,5),true,(60759/200000)⟩⟩, .regular ⟨.polynomial 24,[108, 22, 5],⟨areaIndex (2,4,9),true,(40853/125000)⟩⟩,
   .regular ⟨.polynomial 27,[99, 5, 92],⟨areaIndex (3,5,7),true,(279669/1000000)⟩⟩, .regular ⟨.polynomial 12,[14],⟨areaIndex (0,3,4),false,(137733/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(137733/200000)⟩, ⟨areaIndex (3,5,7),true,(279669/1000000)⟩, ⟨areaIndex (2,4,9),true,(40853/125000)⟩,
   ⟨areaIndex (2,4,5),true,(60759/200000)⟩, ⟨areaIndex (2,3,8),false,(139241/200000)⟩, ⟨areaIndex (1,3,4),true,(20719/62500)⟩,
   ⟨areaIndex (1,4,7),true,(28433/250000)⟩, ⟨areaIndex (3,7,8),true,(93669/1000000)⟩, ⟨areaIndex (4,7,9),true,(11497/100000)⟩,
   ⟨areaIndex (2,5,8),true,(23559/200000)⟩, ⟨areaIndex (4,8,9),true,(31237/250000)⟩, ⟨areaIndex (2,5,7),true,(132957/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(41781/62500)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,9),false,(139241/200000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(84147/125000)⟩⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (2,3,4),false,(139241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[74, 123, 137, 24, 3, 4],⟨areaIndex (0,4,7),false,(119447/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 109, 135, 137, 75, 92],⟨areaIndex (1,3,8),false,(750131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 103, 133, 136, 135, 14],⟨areaIndex (4,8,9),true,(12597/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[95, 0, 132, 137, 95],⟨areaIndex (0,8,9),false,(661167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[96, 1, 133, 138, 98, 6],⟨areaIndex (2,8,9),false,(24893/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 102, 135, 136, 147, 25, 130],⟨areaIndex (1,2,7),true,(9321/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 103, 136, 137, 139, 3],⟨areaIndex (4,7,9),true,(115337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 18, 129, 130, 132, 124, 23],⟨areaIndex (2,7,9),true,(23853/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(23853/200000)⟩, ⟨areaIndex (4,7,9),true,(115337/1000000)⟩, ⟨areaIndex (1,2,7),true,(9321/100000)⟩,
   ⟨areaIndex (2,8,9),false,(24893/40000)⟩, ⟨areaIndex (0,8,9),false,(661167/1000000)⟩, ⟨areaIndex (4,8,9),true,(12597/100000)⟩,
   ⟨areaIndex (1,3,8),false,(750131/1000000)⟩, ⟨areaIndex (0,4,7),false,(119447/200000)⟩, ⟨areaIndex (2,3,4),false,(139241/200000)⟩,
   ⟨areaIndex (2,4,5),false,(84147/125000)⟩, ⟨areaIndex (2,4,9),false,(139241/200000)⟩, ⟨areaIndex (0,1,4),false,(41781/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 31, 123, 126, 127, 15],⟨areaIndex (2,5,7),true,(66643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 32, 124, 127, 79, 119],⟨areaIndex (3,5,7),false,(652261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 33, 125, 128, 11, 79],⟨areaIndex (4,5,7),false,(106841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[19, 22, 123, 129, 153, 30, 33],⟨areaIndex (0,1,7),true,(126827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 109, 4, 124, 30, 120, 119],⟨areaIndex (3,4,7),true,(125543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 111, 24, 118, 32, 153, 1],⟨areaIndex (0,1,8),true,(128953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 112, 25, 119, 133, 5],⟨areaIndex (2,5,8),true,(23591/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 113, 116, 117, 142, 63, 9],⟨areaIndex (1,2,8),true,(47259/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 153, 139],⟨areaIndex (0,1,3),true,(312827/1000000)⟩⟩, .regular ⟨.polynomial 18,[135, 132, 4],⟨areaIndex (2,3,4),true,(311543/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[132, 3, 120],⟨areaIndex (2,4,5),true,(60791/200000)⟩⟩, .regular ⟨.polynomial 21,[131, 11, 116],⟨areaIndex (2,8,9),true,(61053/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(61053/200000)⟩, ⟨areaIndex (2,4,5),true,(60791/200000)⟩, ⟨areaIndex (2,3,4),true,(311543/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(312827/1000000)⟩, ⟨areaIndex (1,2,8),true,(47259/500000)⟩, ⟨areaIndex (2,5,8),true,(23591/200000)⟩,
   ⟨areaIndex (0,1,8),true,(128953/1000000)⟩, ⟨areaIndex (3,4,7),true,(125543/1000000)⟩, ⟨areaIndex (0,1,7),true,(126827/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(106841/200000)⟩, ⟨areaIndex (3,5,7),false,(652261/1000000)⟩, ⟨areaIndex (2,5,7),true,(66643/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[139, 135, 138, 1, 20],⟨areaIndex (2,5,7),true,(33327/250000)⟩⟩, .regular ⟨.polynomial 4,[155, 14, 154, 122, 20],⟨areaIndex (4,8,9),true,(31507/250000)⟩⟩,
   .regular ⟨.polynomial 5,[141, 120, 1, 127, 12],⟨areaIndex (2,5,8),true,(58979/500000)⟩⟩, .regular ⟨.polynomial 7,[156, 120, 153, 1, 19],⟨areaIndex (4,7,9),true,(23069/200000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 138, 122, 6, 129, 139, 25],⟨areaIndex (3,7,8),true,(23631/250000)⟩⟩, .regular ⟨.polynomial 23,[153, 128, 149, 140, 73, 12, 95],⟨areaIndex (1,4,7),true,(56909/500000)⟩⟩,
   .regular ⟨.polynomial 10,[149, 0, 13],⟨areaIndex (1,3,4),true,(332361/1000000)⟩⟩, .regular ⟨.polynomial 26,[97, 4, 132],⟨areaIndex (2,3,8),false,(348021/500000)⟩⟩,
   .regular ⟨.polynomial 11,[142, 5, 130],⟨areaIndex (2,4,5),true,(151979/500000)⟩⟩, .regular ⟨.polynomial 24,[144, 21, 5],⟨areaIndex (2,4,9),true,(32761/100000)⟩⟩,
   .regular ⟨.polynomial 27,[135, 5, 128],⟨areaIndex (3,5,7),true,(70131/250000)⟩⟩, .regular ⟨.polynomial 12,[14],⟨areaIndex (0,3,4),false,(687173/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(687173/1000000)⟩, ⟨areaIndex (3,5,7),true,(70131/250000)⟩, ⟨areaIndex (2,4,9),true,(32761/100000)⟩,
   ⟨areaIndex (2,4,5),true,(151979/500000)⟩, ⟨areaIndex (2,3,8),false,(348021/500000)⟩, ⟨areaIndex (1,3,4),true,(332361/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(56909/500000)⟩, ⟨areaIndex (3,7,8),true,(23631/250000)⟩, ⟨areaIndex (4,7,9),true,(23069/200000)⟩,
   ⟨areaIndex (2,5,8),true,(58979/500000)⟩, ⟨areaIndex (4,8,9),true,(31507/250000)⟩, ⟨areaIndex (2,5,7),true,(33327/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(667639/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,9),false,(348021/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(67239/100000)⟩⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (2,3,4),false,(348021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[110, 159, 173, 24, 3, 4],⟨areaIndex (0,4,7),false,(596017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 145, 171, 173, 111, 128],⟨areaIndex (1,3,8),false,(374909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 139, 169, 172, 171, 14],⟨areaIndex (4,8,9),true,(63143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[131, 0, 168, 173, 131],⟨areaIndex (0,8,9),false,(660851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[132, 1, 169, 174, 134, 6],⟨areaIndex (2,8,9),false,(311101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 138, 171, 172, 183, 25, 166],⟨areaIndex (1,2,7),true,(93213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 139, 172, 173, 175, 3],⟨areaIndex (4,7,9),true,(28859/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 18, 165, 166, 168, 160, 23],⟨areaIndex (2,7,9),true,(119327/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(119327/1000000)⟩, ⟨areaIndex (4,7,9),true,(28859/250000)⟩, ⟨areaIndex (1,2,7),true,(93213/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(311101/500000)⟩, ⟨areaIndex (0,8,9),false,(660851/1000000)⟩, ⟨areaIndex (4,8,9),true,(63143/500000)⟩,
   ⟨areaIndex (1,3,8),false,(374909/500000)⟩, ⟨areaIndex (0,4,7),false,(596017/1000000)⟩, ⟨areaIndex (2,3,4),false,(348021/500000)⟩,
   ⟨areaIndex (2,4,5),false,(67239/100000)⟩, ⟨areaIndex (2,4,9),false,(348021/500000)⟩, ⟨areaIndex (0,1,4),false,(667639/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 31, 159, 162, 163, 15],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 32, 160, 163, 115, 155],⟨areaIndex (3,5,7),false,(652201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[18, 21, 158, 164, 188, 29, 32],⟨areaIndex (0,1,7),true,(5087/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 144, 3, 159, 29, 155, 154],⟨areaIndex (3,4,7),true,(25133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 146, 23, 153, 31, 188, 1],⟨areaIndex (0,1,8),true,(129219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 147, 24, 154, 168, 4],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 187, 173],⟨areaIndex (0,1,3),true,(12527/40000)⟩⟩, .regular ⟨.polynomial 18,[169, 166, 3],⟨areaIndex (2,3,4),true,(62333/200000)⟩⟩,
   .regular ⟨.polynomial 19,[122, 2, 157],⟨areaIndex (2,3,8),false,(696027/1000000)⟩⟩, .regular ⟨.polynomial 20,[167, 3, 155],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[166, 10, 151],⟨areaIndex (2,8,9),true,(305327/1000000)⟩⟩, .regular ⟨.polynomial 4,[189, 12, 188, 156, 18],⟨areaIndex (4,8,9),true,(126301/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(126301/1000000)⟩, ⟨areaIndex (2,8,9),true,(305327/1000000)⟩, ⟨areaIndex (2,4,5),true,(303973/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(696027/1000000)⟩, ⟨areaIndex (2,3,4),true,(62333/200000)⟩, ⟨areaIndex (0,1,3),true,(12527/40000)⟩,
   ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (0,1,8),true,(129219/1000000)⟩, ⟨areaIndex (3,4,7),true,(25133/200000)⟩,
   ⟨areaIndex (0,1,7),true,(5087/40000)⟩, ⟨areaIndex (3,5,7),false,(652201/1000000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[189, 153, 186, 0, 16],⟨areaIndex (4,7,9),true,(115439/1000000)⟩⟩, .regular ⟨.polynomial 25,[26, 171, 155, 5, 162, 172, 22],⟨areaIndex (3,7,8),true,(9477/100000)⟩⟩,
   .regular ⟨.polynomial 23,[186, 161, 182, 173, 106, 10, 128],⟨areaIndex (1,4,7),true,(14229/125000)⟩⟩, .regular ⟨.polynomial 10,[182, 0, 11],⟨areaIndex (1,3,4),true,(332497/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[175, 16, 3],⟨areaIndex (2,4,9),true,(163883/500000)⟩⟩, .regular ⟨.polynomial 27,[166, 3, 159],⟨areaIndex (3,5,7),true,(28077/100000)⟩⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (0,3,4),false,(27473/40000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,4),false,(667503/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(336117/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[141, 190, 204, 20, 3, 4],⟨areaIndex (0,4,7),false,(595741/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(595741/1000000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,5),false,(336117/500000)⟩,
   ⟨areaIndex (2,4,9),false,(696027/1000000)⟩, ⟨areaIndex (0,1,4),false,(667503/1000000)⟩, ⟨areaIndex (0,3,4),false,(27473/40000)⟩,
   ⟨areaIndex (3,5,7),true,(28077/100000)⟩, ⟨areaIndex (2,4,9),true,(163883/500000)⟩, ⟨areaIndex (1,3,4),true,(332497/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(14229/125000)⟩, ⟨areaIndex (3,7,8),true,(9477/100000)⟩, ⟨areaIndex (4,7,9),true,(115439/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 176, 202, 204, 142, 159],⟨areaIndex (1,3,8),false,(149949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 170, 200, 203, 202, 12],⟨areaIndex (4,8,9),true,(126359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[162, 0, 199, 204, 162],⟨areaIndex (0,8,9),false,(330389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[163, 1, 200, 205, 165, 6],⟨areaIndex (2,8,9),false,(622191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 169, 202, 203, 205, 2],⟨areaIndex (4,7,9),true,(115459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 15, 195, 196, 198, 190, 18],⟨areaIndex (2,7,9),true,(119337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 26, 189, 192, 193, 20],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 27, 190, 193, 145, 185],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 28, 191, 194, 10, 145],⟨areaIndex (4,5,7),false,(533479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[24, 19, 189, 195, 219, 26, 28],⟨areaIndex (0,1,7),true,(63629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 175, 4, 190, 26, 186, 185],⟨areaIndex (3,4,7),true,(31421/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 177, 21, 184, 28, 219, 1],⟨areaIndex (0,1,8),true,(404/3125)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(404/3125)⟩, ⟨areaIndex (3,4,7),true,(31421/250000)⟩, ⟨areaIndex (0,1,7),true,(63629/500000)⟩,
   ⟨areaIndex (4,5,7),false,(533479/1000000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩,
   ⟨areaIndex (2,7,9),true,(119337/1000000)⟩, ⟨areaIndex (4,7,9),true,(115459/1000000)⟩, ⟨areaIndex (2,8,9),false,(622191/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(330389/500000)⟩, ⟨areaIndex (4,8,9),true,(126359/1000000)⟩, ⟨areaIndex (1,3,8),false,(149949/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 178, 22, 185, 199, 5],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 179, 182, 183, 208, 129, 39],⟨areaIndex (1,2,8),true,(94521/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 219, 205],⟨areaIndex (0,1,3),true,(156629/500000)⟩⟩, .regular ⟨.polynomial 18,[201, 198, 4],⟨areaIndex (2,3,4),true,(77921/250000)⟩⟩,
   .regular ⟨.polynomial 19,[154, 3, 189],⟨areaIndex (2,3,8),false,(27841/40000)⟩⟩, .regular ⟨.polynomial 20,[199, 4, 187],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩,
   .regular ⟨.polynomial 21,[198, 12, 183],⟨areaIndex (2,8,9),true,(305337/1000000)⟩⟩, .regular ⟨.polynomial 4,[221, 14, 220, 188, 19],⟨areaIndex (4,8,9),true,(126363/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[221, 185, 218, 0, 17],⟨areaIndex (4,7,9),true,(5773/50000)⟩⟩, .regular ⟨.polynomial 25,[27, 203, 187, 5, 194, 204, 23],⟨areaIndex (3,7,8),true,(23707/250000)⟩⟩,
   .regular ⟨.polynomial 23,[218, 193, 214, 205, 138, 11, 160],⟨areaIndex (1,4,7),true,(56917/500000)⟩⟩, .regular ⟨.polynomial 10,[214, 0, 12],⟨areaIndex (1,3,4),true,(166259/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(166259/500000)⟩, ⟨areaIndex (1,4,7),true,(56917/500000)⟩, ⟨areaIndex (3,7,8),true,(23707/250000)⟩,
   ⟨areaIndex (4,7,9),true,(5773/50000)⟩, ⟨areaIndex (4,8,9),true,(126363/1000000)⟩, ⟨areaIndex (2,8,9),true,(305337/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(12159/40000)⟩, ⟨areaIndex (2,3,8),false,(27841/40000)⟩, ⟨areaIndex (2,3,4),true,(77921/250000)⟩,
   ⟨areaIndex (0,1,3),true,(156629/500000)⟩, ⟨areaIndex (1,2,8),true,(94521/1000000)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[207, 18, 3],⟨areaIndex (2,4,9),true,(327797/1000000)⟩⟩, .regular ⟨.polynomial 27,[198, 3, 191],⟨areaIndex (3,5,7),true,(70207/250000)⟩⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (0,3,4),false,(343371/500000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,4),false,(333741/500000)⟩⟩,
   .regular ⟨.polynomial 14,[10],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(672203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[172, 221, 235, 20, 2, 3],⟨areaIndex (0,4,7),false,(595677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[4, 207, 233, 235, 173, 190],⟨areaIndex (1,3,8),false,(23429/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 201, 231, 234, 233, 11],⟨areaIndex (4,8,9),true,(15797/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[193, 0, 230, 235, 193],⟨areaIndex (0,8,9),false,(660761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[194, 1, 231, 236, 196, 5],⟨areaIndex (2,8,9),false,(622189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 200, 233, 234, 245, 21, 228],⟨areaIndex (1,2,7),true,(46607/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(46607/500000)⟩, ⟨areaIndex (2,8,9),false,(622189/1000000)⟩, ⟨areaIndex (0,8,9),false,(660761/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(15797/125000)⟩, ⟨areaIndex (1,3,8),false,(23429/31250)⟩, ⟨areaIndex (0,4,7),false,(595677/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(672203/1000000)⟩, ⟨areaIndex (2,4,9),false,(27841/40000)⟩, ⟨areaIndex (0,1,4),false,(333741/500000)⟩,
   ⟨areaIndex (0,3,4),false,(343371/500000)⟩, ⟨areaIndex (3,5,7),true,(70207/250000)⟩, ⟨areaIndex (2,4,9),true,(327797/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 201, 234, 235, 237, 3],⟨areaIndex (4,7,9),true,(23093/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 15, 227, 228, 230, 222, 18],⟨areaIndex (2,7,9),true,(119339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 16, 218, 224, 248, 23, 26],⟨areaIndex (0,1,7),true,(127277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 204, 1, 219, 23, 215, 214],⟨areaIndex (3,4,7),true,(125687/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 245, 231],⟨areaIndex (0,1,3),true,(313277/1000000)⟩⟩, .regular ⟨.polynomial 28,[232, 18, 1],⟨areaIndex (1,3,4),true,(332521/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[228, 225, 2],⟨areaIndex (2,3,4),true,(311687/1000000)⟩⟩, .regular ⟨.polynomial 29,[226, 5, 6],⟨areaIndex (2,4,9),true,(81951/250000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 226, 210, 1, 217, 227, 14],⟨areaIndex (3,7,8),true,(94841/1000000)⟩⟩, .regular ⟨.polynomial 27,[218, 0, 211],⟨areaIndex (3,5,7),true,(280841/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5],⟨areaIndex (0,3,4),false,(686723/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(667479/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(667479/1000000)⟩, ⟨areaIndex (0,3,4),false,(686723/1000000)⟩, ⟨areaIndex (3,5,7),true,(280841/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(94841/1000000)⟩, ⟨areaIndex (2,4,9),true,(81951/250000)⟩, ⟨areaIndex (2,3,4),true,(311687/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(332521/1000000)⟩, ⟨areaIndex (0,1,3),true,(313277/1000000)⟩, ⟨areaIndex (3,4,7),true,(125687/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127277/1000000)⟩, ⟨areaIndex (2,7,9),true,(119339/1000000)⟩, ⟨areaIndex (4,7,9),true,(23093/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(168049/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[191, 240, 254, 10, 1, 2],⟨areaIndex (0,4,7),false,(595663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[0, 219, 249, 252, 251, 13],⟨areaIndex (4,8,9),true,(6319/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[211, 0, 248, 253, 211],⟨areaIndex (0,8,9),false,(660757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 217, 250, 251, 253, 1],⟨areaIndex (4,7,9),true,(57733/500000)⟩⟩, .regular ⟨.polynomial 29,[236, 15, 0],⟨areaIndex (2,4,9),true,(65561/200000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 236, 220, 11, 227, 237, 5],⟨areaIndex (3,7,8),true,(23711/250000)⟩⟩, .regular ⟨.polynomial 27,[228, 0, 221],⟨areaIndex (3,5,7),true,(70211/250000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(134439/200000)⟩⟩, .regular ⟨.polynomial 25,[1, 239, 223, 14, 230, 240, 0],⟨areaIndex (3,7,8),true,(18969/200000)⟩⟩,
   .regular ⟨.polynomial 27,[231, 0, 224],⟨areaIndex (3,5,7),true,(56169/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56169/200000)⟩, ⟨areaIndex (3,7,8),true,(18969/200000)⟩, ⟨areaIndex (2,4,5),false,(134439/200000)⟩,
   ⟨areaIndex (3,5,7),true,(70211/250000)⟩, ⟨areaIndex (3,7,8),true,(23711/250000)⟩, ⟨areaIndex (2,4,9),true,(65561/200000)⟩,
   ⟨areaIndex (4,7,9),true,(57733/500000)⟩, ⟨areaIndex (0,8,9),false,(660757/1000000)⟩, ⟨areaIndex (4,8,9),true,(6319/50000)⟩,
   ⟨areaIndex (0,4,7),false,(595663/1000000)⟩, ⟨areaIndex (2,4,5),false,(168049/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(46607/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(56169/200000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmStage0
