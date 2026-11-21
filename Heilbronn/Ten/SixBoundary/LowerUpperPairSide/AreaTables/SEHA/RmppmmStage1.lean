module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(622987/1000000)), ((21139/200000),(201211/500000)), ((237661/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(880691/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((115039/250000),(881851/1000000)), ((38473/200000),(683183/1000000)), ((21133/200000),(126303/200000)), ((16553/50000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(29369/50000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(365630454963/500000000000)⟩, ⟨areaIndex (2,4,5),false,(440520014977/500000000000)⟩, ⟨areaIndex (2,3,9),false,(206496733443/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(477897527/500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775128734667/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(368640039743/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(188343480119/500000000000)⟩, ⟨areaIndex (0,2,3),true,(87740901439/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (365630454963/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440520014977/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (206496733443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477897527/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775128734667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (368640039743/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (188343480119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (87740901439/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 2 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def terms6 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (1,2,3) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,5,7) 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (3,8,9) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 0 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   clause6_holds S hbox hs,
   clause7_holds S hs,
   clause8_holds S hs,
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 22, 34, 24, 8],⟨areaIndex (1,2,5),true,(2791/25000)⟩⟩, .regular ⟨.polynomial 1,[33, 17, 31, 19, 4],⟨areaIndex (0,2,7),true,(13937/125000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 20, 23, 21, 7],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[22, 13, 18, 0, 3],⟨areaIndex (3,5,8),true,(110417/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 29, 23, 37, 3, 32, 8],⟨areaIndex (0,2,8),true,(6367/62500)⟩⟩, .regular ⟨.polynomial 5,[25, 30, 19, 0, 24, 31, 6],⟨areaIndex (0,3,8),true,(5673/50000)⟩⟩,
   .regular ⟨.polynomial 6,[20],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 7,[31],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 8,[35],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 9,[23],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 10,[30],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[18, 7, 36, 5, 46, 35, 3],⟨areaIndex (1,2,8),true,(136631/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(136631/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(5673/50000)⟩, ⟨areaIndex (0,2,8),true,(6367/62500)⟩, ⟨areaIndex (3,5,8),true,(110417/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (0,2,7),true,(13937/125000)⟩, ⟨areaIndex (1,2,5),true,(2791/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[18, 23, 37, 38, 44, 32, 31],⟨areaIndex (2,3,8),true,(13497/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[19, 24, 38, 39, 11, 30, 29],⟨areaIndex (2,7,8),true,(23507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[20, 25, 39, 40, 43, 27, 11],⟨areaIndex (3,7,8),true,(12843/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[5, 11, 30, 2, 17, 8],⟨areaIndex (3,8,9),false,(8261/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[0, 25, 28, 1, 40, 4, 39],⟨areaIndex (1,2,7),true,(62657/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 27],⟨areaIndex (2,3,5),true,(351297/500000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 39, 36],⟨areaIndex (1,2,3),true,(155657/500000)⟩⟩, .regular ⟨.polynomial 13,[34, 5, 29],⟨areaIndex (2,5,7),true,(60707/200000)⟩⟩,
   .regular ⟨.polynomial 1,[52, 0, 11, 38, 10],⟨areaIndex (0,2,7),true,(7303/50000)⟩⟩, .regular ⟨.polynomial 14,[2, 1, 13, 39, 11],⟨areaIndex (1,2,7),true,(132791/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 40, 43, 4, 27],⟨areaIndex (3,5,7),true,(175367/1000000)⟩⟩, .regular ⟨.polynomial 15,[54, 37, 50, 43, 12],⟨areaIndex (0,3,4),true,(3131/20000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3131/20000)⟩, ⟨areaIndex (3,5,7),true,(175367/1000000)⟩, ⟨areaIndex (1,2,7),true,(132791/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7303/50000)⟩, ⟨areaIndex (2,5,7),true,(60707/200000)⟩, ⟨areaIndex (1,2,3),true,(155657/500000)⟩,
   ⟨areaIndex (2,3,5),true,(351297/500000)⟩, ⟨areaIndex (1,2,7),true,(62657/500000)⟩, ⟨areaIndex (3,8,9),false,(8261/12500)⟩,
   ⟨areaIndex (3,7,8),true,(12843/125000)⟩, ⟨areaIndex (2,7,8),true,(23507/200000)⟩, ⟨areaIndex (2,3,8),true,(13497/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 16,[2, 45, 42],⟨areaIndex (1,2,3),true,(318791/1000000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(318791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[32, 37, 51, 52, 5, 43, 6],⟨areaIndex (2,7,8),true,(62313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[33, 38, 52, 53, 56, 40, 4],⟨areaIndex (3,7,8),true,(51441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[18, 5, 8, 46, 3, 2],⟨areaIndex (1,2,7),true,(139373/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 39],⟨areaIndex (2,3,5),true,(175683/250000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 51, 48],⟨areaIndex (1,2,3),true,(325373/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 4, 41],⟨areaIndex (2,5,7),true,(155313/500000)⟩⟩,
   .regular ⟨.polynomial 1,[64, 0, 23, 50, 22],⟨areaIndex (0,2,7),true,(37201/250000)⟩⟩, .regular ⟨.polynomial 14,[2, 1, 7, 51, 23],⟨areaIndex (1,2,7),true,(3603/25000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 52, 55, 4, 39],⟨areaIndex (3,5,7),true,(35077/200000)⟩⟩, .regular ⟨.polynomial 16,[1, 56, 53],⟨areaIndex (1,2,3),true,(8253/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(8253/25000)⟩, ⟨areaIndex (3,5,7),true,(35077/200000)⟩, ⟨areaIndex (1,2,7),true,(3603/25000)⟩,
   ⟨areaIndex (0,2,7),true,(37201/250000)⟩, ⟨areaIndex (2,5,7),true,(155313/500000)⟩, ⟨areaIndex (1,2,3),true,(325373/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(175683/250000)⟩, ⟨areaIndex (1,2,7),true,(139373/1000000)⟩, ⟨areaIndex (3,7,8),true,(51441/500000)⟩,
   ⟨areaIndex (2,7,8),true,(62313/500000)⟩, ⟨areaIndex (1,2,5),true,(318791/1000000)⟩, ⟨areaIndex (1,2,3),true,(318791/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(8253/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[43, 48, 62, 63, 4, 54, 5],⟨areaIndex (2,7,8),true,(62903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 49, 63, 64, 67, 51, 3],⟨areaIndex (3,7,8),true,(25721/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[29, 4, 7, 57, 3, 2],⟨areaIndex (1,2,7),true,(146907/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 50],⟨areaIndex (2,3,5),true,(351367/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 62, 59],⟨areaIndex (1,2,3),true,(332907/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[57, 4, 52],⟨areaIndex (2,5,7),true,(155903/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 55, 52],⟨areaIndex (3,8,9),true,(72221/250000)⟩⟩,
   .regular ⟨.polynomial 1,[76, 1, 35, 62, 34],⟨areaIndex (0,2,7),true,(7463/50000)⟩⟩, .regular ⟨.polynomial 14,[3, 2, 8, 63, 35],⟨areaIndex (1,2,7),true,(74147/500000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 64, 67, 5, 51],⟨areaIndex (3,5,7),true,(87693/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 68, 65],⟨areaIndex (1,2,3),true,(167147/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(167147/500000)⟩, ⟨areaIndex (3,5,7),true,(87693/500000)⟩, ⟨areaIndex (1,2,7),true,(74147/500000)⟩,
   ⟨areaIndex (0,2,7),true,(7463/50000)⟩, ⟨areaIndex (3,8,9),true,(72221/250000)⟩, ⟨areaIndex (2,5,7),true,(155903/500000)⟩,
   ⟨areaIndex (1,2,3),true,(332907/1000000)⟩, ⟨areaIndex (2,3,5),true,(351367/500000)⟩, ⟨areaIndex (1,2,7),true,(146907/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25721/250000)⟩, ⟨areaIndex (2,7,8),true,(62903/500000)⟩, ⟨areaIndex (1,2,5),true,(8253/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(167147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[55, 60, 74, 75, 4, 66, 6],⟨areaIndex (2,7,8),true,(63001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[40, 3, 7, 68, 2, 1],⟨areaIndex (1,2,7),true,(149199/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 72, 69],⟨areaIndex (1,2,3),true,(335199/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 2, 62],⟨areaIndex (2,5,7),true,(156001/500000)⟩⟩, .regular ⟨.polynomial 1,[85, 0, 44, 71, 43],⟨areaIndex (0,2,7),true,(18667/125000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 1, 5, 72, 44],⟨areaIndex (1,2,7),true,(149583/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 76, 73],⟨areaIndex (1,2,3),true,(335583/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(335583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[63, 68, 82, 83, 3, 74, 4],⟨areaIndex (2,7,8),true,(25207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[48, 11, 5, 76, 2, 1],⟨areaIndex (1,2,7),true,(149847/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 80, 77],⟨areaIndex (1,2,3),true,(335847/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(335847/1000000)⟩, ⟨areaIndex (1,2,7),true,(149847/1000000)⟩, ⟨areaIndex (2,7,8),true,(25207/200000)⟩,
   ⟨areaIndex (1,2,5),true,(335583/1000000)⟩, ⟨areaIndex (1,2,3),true,(335583/1000000)⟩, ⟨areaIndex (1,2,7),true,(149583/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(18667/125000)⟩, ⟨areaIndex (2,5,7),true,(156001/500000)⟩, ⟨areaIndex (1,2,3),true,(335199/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(149199/1000000)⟩, ⟨areaIndex (2,7,8),true,(63001/500000)⟩, ⟨areaIndex (1,2,5),true,(167147/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[75, 2, 70],⟨areaIndex (2,5,7),true,(62407/200000)⟩⟩, .regular ⟨.polynomial 1,[93, 0, 52, 79, 51],⟨areaIndex (0,2,7),true,(149349/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 1, 5, 80, 52],⟨areaIndex (1,2,7),true,(2999/20000)⟩⟩, .regular ⟨.polynomial 16,[0, 84, 81],⟨areaIndex (1,2,3),true,(6719/20000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(6719/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[71, 76, 90, 91, 3, 82, 4],⟨areaIndex (2,7,8),true,(3151/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[56, 19, 5, 84, 2, 1],⟨areaIndex (1,2,7),true,(150023/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 88, 85],⟨areaIndex (1,2,3),true,(336023/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[83, 2, 78],⟨areaIndex (2,5,7),true,(7801/25000)⟩⟩, .regular ⟨.polynomial 1,[101, 0, 60, 87, 59],⟨areaIndex (0,2,7),true,(149351/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 1, 5, 88, 60],⟨areaIndex (1,2,7),true,(3001/20000)⟩⟩, .regular ⟨.polynomial 16,[0, 92, 89],⟨areaIndex (1,2,3),true,(6721/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6721/20000)⟩, ⟨areaIndex (1,2,7),true,(3001/20000)⟩, ⟨areaIndex (0,2,7),true,(149351/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7801/25000)⟩, ⟨areaIndex (1,2,3),true,(336023/1000000)⟩, ⟨areaIndex (1,2,7),true,(150023/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3151/25000)⟩, ⟨areaIndex (1,2,5),true,(6719/20000)⟩, ⟨areaIndex (1,2,3),true,(6719/20000)⟩,
   ⟨areaIndex (1,2,7),true,(2999/20000)⟩, ⟨areaIndex (0,2,7),true,(149349/1000000)⟩, ⟨areaIndex (2,5,7),true,(62407/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(6721/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[79, 84, 98, 99, 3, 90, 4],⟨areaIndex (2,7,8),true,(126041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[79, 92, 95, 3, 1, 64],⟨areaIndex (2,5,7),false,(618881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[65, 28, 6, 93, 3, 2],⟨areaIndex (1,2,7),true,(15007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 86, 2, 91, 96, 90, 89],⟨areaIndex (3,4,8),true,(2419/20000)⟩⟩, .regular ⟨.polynomial 12,[1, 98, 95],⟨areaIndex (1,2,3),true,(33607/100000)⟩⟩,
   .regular ⟨.polynomial 13,[93, 4, 88],⟨areaIndex (2,5,7),true,(312041/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 0, 6, 97, 69],⟨areaIndex (1,2,7),true,(150077/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 95, 3, 71, 106, 39, 69],⟨areaIndex (0,3,8),true,(3941/25000)⟩⟩, .regular ⟨.polynomial 16,[1, 102, 99],⟨areaIndex (1,2,3),true,(336077/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(336077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[73, 36, 4, 101, 1, 0],⟨areaIndex (1,2,7),true,(75041/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(75041/500000)⟩, ⟨areaIndex (1,2,5),true,(336077/1000000)⟩, ⟨areaIndex (1,2,3),true,(336077/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(3941/25000)⟩, ⟨areaIndex (1,2,7),true,(150077/1000000)⟩, ⟨areaIndex (2,5,7),true,(312041/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(33607/100000)⟩, ⟨areaIndex (3,4,8),true,(2419/20000)⟩, ⟨areaIndex (1,2,7),true,(15007/100000)⟩,
   ⟨areaIndex (2,5,7),false,(618881/1000000)⟩, ⟨areaIndex (2,7,8),true,(126041/1000000)⟩, ⟨areaIndex (1,2,5),true,(6721/20000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[0, 105, 102],⟨areaIndex (1,2,3),true,(168041/500000)⟩⟩, .regular ⟨.polynomial 14,[0, 6, 2, 103, 75],⟨areaIndex (1,2,7),true,(37521/250000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 107, 104],⟨areaIndex (1,2,3),true,(84021/250000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(84021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[93, 106, 109, 2, 0, 78],⟨areaIndex (2,5,7),false,(618877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[79, 42, 10, 107, 2, 1],⟨areaIndex (1,2,7),true,(30017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 100, 16, 105, 49, 43],⟨areaIndex (3,5,8),true,(131957/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 116, 0],⟨areaIndex (0,3,5),true,(382597/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 113, 110],⟨areaIndex (1,2,3),true,(67217/200000)⟩⟩, .regular ⟨.polynomial 14,[0, 14, 5, 111, 83],⟨areaIndex (1,2,7),true,(75043/500000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 115, 112],⟨areaIndex (1,2,3),true,(168043/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(168043/500000)⟩, ⟨areaIndex (1,2,7),true,(75043/500000)⟩, ⟨areaIndex (1,2,3),true,(67217/200000)⟩,
   ⟨areaIndex (0,3,5),true,(382597/1000000)⟩, ⟨areaIndex (3,5,8),true,(131957/1000000)⟩, ⟨areaIndex (1,2,7),true,(30017/200000)⟩,
   ⟨areaIndex (2,5,7),false,(618877/1000000)⟩, ⟨areaIndex (1,2,5),true,(84021/250000)⟩, ⟨areaIndex (1,2,3),true,(84021/250000)⟩,
   ⟨areaIndex (1,2,7),true,(37521/250000)⟩, ⟨areaIndex (1,2,3),true,(168041/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(382597/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(168043/500000)⟩,
   ⟨areaIndex (1,2,7),true,(75043/500000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(72221/250000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmStage1
