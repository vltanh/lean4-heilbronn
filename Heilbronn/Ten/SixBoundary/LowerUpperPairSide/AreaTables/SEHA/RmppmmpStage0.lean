module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(617403/1000000)), ((21139/200000),(201211/500000)), ((476241/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(440047/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((460447/1000000),(881851/1000000)), ((193439/1000000),(683183/1000000)), ((21133/200000),(126203/200000)), ((331203/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(116797/200000))]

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
   Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(730969755103/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(880678211537/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(412270087983/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(955709587/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(387301646439/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(366971601967/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(75584531853/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(175705210859/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (730969755103/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880678211537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (412270087983/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955709587/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (387301646439/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (366971601967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (75584531853/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175705210859/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms6 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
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

def relation17 : Relation := .six 2 5 0 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   clause6_holds S hbox hs,
   clause7_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 23, 35, 25, 8],⟨areaIndex (1,2,5),true,(28037/250000)⟩⟩, .regular ⟨.polynomial 1,[34, 17, 32, 20, 4],⟨areaIndex (0,2,7),true,(27909/250000)⟩⟩,
   .regular ⟨.polynomial 2,[25, 21, 24, 22, 7],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[23, 13, 18, 0, 3],⟨areaIndex (3,5,8),true,(110461/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 30, 24, 38, 3, 33, 8],⟨areaIndex (0,2,8),true,(637/6250)⟩⟩, .regular ⟨.polynomial 5,[26, 31, 19, 0, 25, 32, 6],⟨areaIndex (0,3,8),true,(14189/125000)⟩⟩,
   .regular ⟨.polynomial 6,[23],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 7,[21],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 9,[37],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 10,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[18, 7, 37, 5, 47, 36, 2],⟨areaIndex (1,2,8),true,(68321/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(68321/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (0,3,8),true,(14189/125000)⟩, ⟨areaIndex (0,2,8),true,(637/6250)⟩, ⟨areaIndex (3,5,8),true,(110461/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (0,2,7),true,(27909/250000)⟩, ⟨areaIndex (1,2,5),true,(28037/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[18, 23, 38, 39, 45, 33, 32],⟨areaIndex (2,3,8),true,(337519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[19, 24, 39, 40, 11, 31, 29],⟨areaIndex (2,7,8),true,(1837/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[20, 25, 40, 41, 44, 27, 11],⟨areaIndex (3,7,8),true,(411/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[4, 11, 30, 2, 17, 7],⟨areaIndex (3,8,9),false,(330387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[0, 25, 28, 1, 41, 4, 40],⟨areaIndex (1,2,7),true,(3133/25000)⟩⟩, .regular ⟨.polynomial 11,[2, 27],⟨areaIndex (2,3,5),true,(3513/5000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 40, 37],⟨areaIndex (1,2,3),true,(7783/25000)⟩⟩, .regular ⟨.polynomial 13,[34, 5, 29],⟨areaIndex (2,5,7),true,(18973/62500)⟩⟩,
   .regular ⟨.polynomial 1,[53, 0, 10, 39, 9],⟨areaIndex (0,2,7),true,(73111/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 1, 12, 40, 10],⟨areaIndex (1,2,7),true,(33201/250000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 41, 44, 4, 27],⟨areaIndex (3,5,7),true,(21921/125000)⟩⟩, .regular ⟨.polynomial 15,[55, 37, 51, 44, 16],⟨areaIndex (0,3,4),true,(156709/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(156709/1000000)⟩, ⟨areaIndex (3,5,7),true,(21921/125000)⟩, ⟨areaIndex (1,2,7),true,(33201/250000)⟩,
   ⟨areaIndex (0,2,7),true,(73111/500000)⟩, ⟨areaIndex (2,5,7),true,(18973/62500)⟩, ⟨areaIndex (1,2,3),true,(7783/25000)⟩,
   ⟨areaIndex (2,3,5),true,(3513/5000)⟩, ⟨areaIndex (1,2,7),true,(3133/25000)⟩, ⟨areaIndex (3,8,9),false,(330387/500000)⟩,
   ⟨areaIndex (3,7,8),true,(411/4000)⟩, ⟨areaIndex (2,7,8),true,(1837/15625)⟩, ⟨areaIndex (2,3,8),true,(337519/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 16,[2, 46, 43],⟨areaIndex (1,2,3),true,(79701/250000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(79701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[32, 37, 52, 53, 5, 44, 6],⟨areaIndex (2,7,8),true,(124671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[33, 38, 53, 54, 57, 40, 4],⟨areaIndex (3,7,8),true,(102889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[17, 5, 8, 47, 3, 2],⟨areaIndex (1,2,7),true,(13939/100000)⟩⟩, .regular ⟨.polynomial 11,[1, 39],⟨areaIndex (2,3,5),true,(702739/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 52, 49],⟨areaIndex (1,2,3),true,(32539/100000)⟩⟩, .regular ⟨.polynomial 13,[46, 4, 41],⟨areaIndex (2,5,7),true,(310671/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[65, 0, 22, 51, 21],⟨areaIndex (0,2,7),true,(74487/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 1, 7, 52, 22],⟨areaIndex (1,2,7),true,(144143/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 53, 56, 4, 39],⟨areaIndex (3,5,7),true,(87693/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 57, 54],⟨areaIndex (1,2,3),true,(330143/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(330143/1000000)⟩, ⟨areaIndex (3,5,7),true,(87693/500000)⟩, ⟨areaIndex (1,2,7),true,(144143/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(74487/500000)⟩, ⟨areaIndex (2,5,7),true,(310671/1000000)⟩, ⟨areaIndex (1,2,3),true,(32539/100000)⟩,
   ⟨areaIndex (2,3,5),true,(702739/1000000)⟩, ⟨areaIndex (1,2,7),true,(13939/100000)⟩, ⟨areaIndex (3,7,8),true,(102889/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(124671/1000000)⟩, ⟨areaIndex (1,2,5),true,(79701/250000)⟩, ⟨areaIndex (1,2,3),true,(79701/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(330143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[43, 48, 63, 64, 4, 55, 5],⟨areaIndex (2,7,8),true,(62927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 49, 64, 65, 68, 51, 3],⟨areaIndex (3,7,8),true,(102891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[28, 4, 7, 58, 3, 2],⟨areaIndex (1,2,7),true,(73467/500000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 50],⟨areaIndex (2,3,5),true,(702741/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 63, 60],⟨areaIndex (1,2,3),true,(166467/500000)⟩⟩,
   .regular ⟨.polynomial 13,[57, 4, 52],⟨areaIndex (2,5,7),true,(155927/500000)⟩⟩, .regular ⟨.polynomial 1,[76, 0, 33, 62, 32],⟨areaIndex (0,2,7),true,(149433/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 1, 7, 63, 33],⟨areaIndex (1,2,7),true,(37081/250000)⟩⟩, .regular ⟨.polynomial 2,[68, 64, 67, 4, 50],⟨areaIndex (3,5,7),true,(175387/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 68, 65],⟨areaIndex (1,2,3),true,(83581/250000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(83581/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(83581/250000)⟩, ⟨areaIndex (1,2,3),true,(83581/250000)⟩, ⟨areaIndex (3,5,7),true,(175387/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(37081/250000)⟩, ⟨areaIndex (0,2,7),true,(149433/1000000)⟩, ⟨areaIndex (2,5,7),true,(155927/500000)⟩,
   ⟨areaIndex (1,2,3),true,(166467/500000)⟩, ⟨areaIndex (2,3,5),true,(702741/1000000)⟩, ⟨areaIndex (1,2,7),true,(73467/500000)⟩,
   ⟨areaIndex (3,7,8),true,(102891/1000000)⟩, ⟨areaIndex (2,7,8),true,(62927/500000)⟩, ⟨areaIndex (1,2,5),true,(330143/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[54, 59, 74, 75, 4, 66, 5],⟨areaIndex (2,7,8),true,(126051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[38, 3, 6, 68, 2, 1],⟨areaIndex (1,2,7),true,(14923/100000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 72, 69],⟨areaIndex (1,2,3),true,(33523/100000)⟩⟩, .regular ⟨.polynomial 13,[66, 2, 61],⟨areaIndex (2,5,7),true,(312051/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[85, 0, 42, 71, 41],⟨areaIndex (0,2,7),true,(149509/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 1, 5, 72, 42],⟨areaIndex (1,2,7),true,(29923/200000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 76, 73],⟨areaIndex (1,2,3),true,(67123/200000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(67123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[62, 67, 82, 83, 3, 74, 4],⟨areaIndex (2,7,8),true,(31521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[46, 11, 5, 76, 2, 1],⟨areaIndex (1,2,7),true,(3747/25000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 80, 77],⟨areaIndex (1,2,3),true,(8397/25000)⟩⟩, .regular ⟨.polynomial 13,[74, 2, 69],⟨areaIndex (2,5,7),true,(78021/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(78021/250000)⟩, ⟨areaIndex (1,2,3),true,(8397/25000)⟩, ⟨areaIndex (1,2,7),true,(3747/25000)⟩,
   ⟨areaIndex (2,7,8),true,(31521/250000)⟩, ⟨areaIndex (1,2,5),true,(67123/200000)⟩, ⟨areaIndex (1,2,3),true,(67123/200000)⟩,
   ⟨areaIndex (1,2,7),true,(29923/200000)⟩, ⟨areaIndex (0,2,7),true,(149509/1000000)⟩, ⟨areaIndex (2,5,7),true,(312051/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(33523/100000)⟩, ⟨areaIndex (1,2,7),true,(14923/100000)⟩, ⟨areaIndex (2,7,8),true,(126051/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[93, 0, 50, 79, 49],⟨areaIndex (0,2,7),true,(74761/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 1, 5, 80, 50],⟨areaIndex (1,2,7),true,(149983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 84, 81],⟨areaIndex (1,2,3),true,(335983/1000000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(335983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[70, 75, 90, 91, 3, 82, 4],⟨areaIndex (2,7,8),true,(126089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[70, 84, 87, 3, 1, 54],⟨areaIndex (2,5,7),false,(61889/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[55, 20, 6, 85, 3, 2],⟨areaIndex (1,2,7),true,(18757/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 77, 2, 82, 88, 81, 80],⟨areaIndex (3,4,8),true,(2419/20000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 90, 87],⟨areaIndex (1,2,3),true,(42007/125000)⟩⟩, .regular ⟨.polynomial 13,[84, 4, 79],⟨areaIndex (2,5,7),true,(312089/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[103, 0, 60, 89, 59],⟨areaIndex (0,2,7),true,(37381/250000)⟩⟩, .regular ⟨.polynomial 14,[2, 1, 7, 90, 60],⟨areaIndex (1,2,7),true,(150083/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(150083/1000000)⟩, ⟨areaIndex (0,2,7),true,(37381/250000)⟩, ⟨areaIndex (2,5,7),true,(312089/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(42007/125000)⟩, ⟨areaIndex (3,4,8),true,(2419/20000)⟩, ⟨areaIndex (1,2,7),true,(18757/125000)⟩,
   ⟨areaIndex (2,5,7),false,(61889/100000)⟩, ⟨areaIndex (2,7,8),true,(126089/1000000)⟩, ⟨areaIndex (1,2,5),true,(335983/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(335983/1000000)⟩, ⟨areaIndex (1,2,7),true,(149983/1000000)⟩, ⟨areaIndex (0,2,7),true,(74761/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[48, 87, 4, 62, 99, 31, 65],⟨areaIndex (0,3,8),true,(157661/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 95, 92],⟨areaIndex (1,2,3),true,(336083/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(336083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[81, 86, 101, 102, 4, 93, 5],⟨areaIndex (2,7,8),true,(12609/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[65, 30, 6, 95, 2, 1],⟨areaIndex (1,2,7),true,(150103/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 99, 96],⟨areaIndex (1,2,3),true,(336103/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[93, 2, 88],⟨areaIndex (2,5,7),true,(31209/100000)⟩⟩, .regular ⟨.polynomial 14,[1, 0, 4, 98, 68],⟨areaIndex (1,2,7),true,(15011/100000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 102, 99],⟨areaIndex (1,2,3),true,(33611/100000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(33611/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[87, 101, 104, 2, 0, 71],⟨areaIndex (2,5,7),false,(618873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[72, 37, 4, 102, 2, 1],⟨areaIndex (1,2,7),true,(30023/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30023/200000)⟩, ⟨areaIndex (2,5,7),false,(618873/1000000)⟩, ⟨areaIndex (1,2,5),true,(33611/100000)⟩,
   ⟨areaIndex (1,2,3),true,(33611/100000)⟩, ⟨areaIndex (1,2,7),true,(15011/100000)⟩, ⟨areaIndex (2,5,7),true,(31209/100000)⟩,
   ⟨areaIndex (1,2,3),true,(336103/1000000)⟩, ⟨areaIndex (1,2,7),true,(150103/1000000)⟩, ⟨areaIndex (2,7,8),true,(12609/100000)⟩,
   ⟨areaIndex (1,2,5),true,(336083/1000000)⟩, ⟨areaIndex (1,2,3),true,(336083/1000000)⟩, ⟨areaIndex (0,3,8),true,(157661/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 94, 8, 99, 43, 38],⟨areaIndex (3,5,8),true,(131959/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 111, 0],⟨areaIndex (0,3,5),true,(19131/50000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 108, 105],⟨areaIndex (1,2,3),true,(67223/200000)⟩⟩, .regular ⟨.polynomial 14,[0, 8, 5, 106, 76],⟨areaIndex (1,2,7),true,(150117/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 110, 107],⟨areaIndex (1,2,3),true,(336117/1000000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(336117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[79, 44, 11, 109, 1, 0],⟨areaIndex (1,2,7),true,(75059/500000)⟩⟩, .regular ⟨.polynomial 12,[0, 113, 110],⟨areaIndex (1,2,3),true,(168059/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 13, 2, 111, 81],⟨areaIndex (1,2,7),true,(150119/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 115, 112],⟨areaIndex (1,2,3),true,(336119/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(336119/1000000)⟩, ⟨areaIndex (1,2,7),true,(150119/1000000)⟩, ⟨areaIndex (1,2,3),true,(168059/500000)⟩,
   ⟨areaIndex (1,2,7),true,(75059/500000)⟩, ⟨areaIndex (1,2,5),true,(336117/1000000)⟩, ⟨areaIndex (1,2,3),true,(336117/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150117/1000000)⟩, ⟨areaIndex (1,2,3),true,(67223/200000)⟩, ⟨areaIndex (0,3,5),true,(19131/50000)⟩,
   ⟨areaIndex (3,5,8),true,(131959/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19131/50000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(336119/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150119/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpStage0
