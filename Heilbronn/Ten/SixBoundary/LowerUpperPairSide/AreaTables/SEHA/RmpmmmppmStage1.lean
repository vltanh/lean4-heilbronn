module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(133973/200000)), ((21139/200000),(201211/500000)), ((127169/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((15381/62500),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((518749/1000000),(881851/1000000)), ((237459/1000000),(683183/1000000)), ((21133/200000),(68379/125000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(508803/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,4),false,(36474203/50000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(117647572389/200000000000)⟩, ⟨areaIndex (0,1,3),false,(76529334097/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(3327828483/10000000000)⟩,
   ⟨areaIndex (0,2,3),true,(45897531731/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (36474203/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (117647572389/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (76529334097/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3327828483/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (45897531731/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 3 5 2 4 7 9

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 4 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 7 9 0 2 3 4

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 7 9 2 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (2,3,4,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,1,4) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (1,2,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,5,7) 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 8 1 2 3 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,5,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hbox hs,
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 26, 37, 29, 7],⟨areaIndex (1,2,5),true,(53777/500000)⟩⟩, .regular ⟨.polynomial 1,[27, 21, 26, 22, 5],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 25, 33, 29, 8],⟨areaIndex (3,4,8),true,(98809/1000000)⟩⟩, .regular ⟨.polynomial 3,[12, 24, 17, 16, 20, 1, 3],⟨areaIndex (2,4,7),true,(27451/250000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 14, 25, 27, 3, 1, 7],⟨areaIndex (2,4,8),true,(2553/25000)⟩⟩, .regular ⟨.polynomial 5,[41, 14, 39, 19, 40, 16, 6],⟨areaIndex (0,7,9),true,(24961/200000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 20, 24, 17, 27, 15, 7],⟨areaIndex (5,7,9),true,(135901/1000000)⟩⟩, .regular ⟨.polynomial 7,[27, 3, 19],⟨areaIndex (2,3,4),true,(73951/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 23, 18],⟨areaIndex (2,4,5),true,(7203/25000)⟩⟩, .regular ⟨.polynomial 9,[22],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 11,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(7203/25000)⟩, ⟨areaIndex (2,3,4),true,(73951/250000)⟩, ⟨areaIndex (5,7,9),true,(135901/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(24961/200000)⟩, ⟨areaIndex (2,4,8),true,(2553/25000)⟩, ⟨areaIndex (2,4,7),true,(27451/250000)⟩,
   ⟨areaIndex (3,4,8),true,(98809/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,2,5),true,(53777/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4],⟨areaIndex (2,4,5),false,(176049/250000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (2,3,4),false,(17797/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[19, 25, 8, 47, 53, 43, 42],⟨areaIndex (1,2,7),true,(122491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[19, 35, 40, 0, 4, 3],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[20, 36, 41, 1, 40, 7, 29],⟨areaIndex (4,5,7),true,(18009/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[19, 27, 39, 40, 2, 13, 33],⟨areaIndex (2,7,8),true,(26937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[20, 28, 40, 41, 43, 30, 16],⟨areaIndex (3,7,8),true,(10411/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 29, 34, 14, 58, 57, 56],⟨areaIndex (0,1,8),true,(29391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 28, 2, 35, 12, 33, 32],⟨areaIndex (3,4,8),true,(123103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 29, 3, 36, 42, 19],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[12, 15, 33, 20, 51, 11, 50],⟨areaIndex (1,2,7),true,(147089/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 31],⟨areaIndex (2,3,5),true,(17599/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(17599/25000)⟩, ⟨areaIndex (1,2,7),true,(147089/1000000)⟩, ⟨areaIndex (3,5,8),true,(1031/8000)⟩,
   ⟨areaIndex (3,4,8),true,(123103/1000000)⟩, ⟨areaIndex (0,1,8),true,(29391/250000)⟩, ⟨areaIndex (3,7,8),true,(10411/100000)⟩,
   ⟨areaIndex (2,7,8),true,(26937/200000)⟩, ⟨areaIndex (4,5,7),true,(18009/125000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩,
   ⟨areaIndex (1,2,7),true,(122491/1000000)⟩, ⟨areaIndex (2,3,4),false,(17797/25000)⟩, ⟨areaIndex (2,4,5),false,(176049/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 14,[4, 55, 47],⟨areaIndex (0,1,4),true,(75891/250000)⟩⟩, .regular ⟨.polynomial 15,[2, 50, 45],⟨areaIndex (1,2,3),true,(333089/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 8, 34],⟨areaIndex (2,5,7),true,(64137/200000)⟩⟩, .regular ⟨.polynomial 17,[16, 46, 55, 3, 31],⟨areaIndex (2,5,9),true,(65861/500000)⟩⟩,
   .regular ⟨.polynomial 1,[54, 48, 53, 4, 32],⟨areaIndex (3,5,7),true,(3511/20000)⟩⟩, .regular ⟨.polynomial 18,[18, 7, 55, 44, 17],⟨areaIndex (1,5,8),true,(20357/200000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 39, 2, 42, 49, 13, 20],⟨areaIndex (2,4,7),true,(115757/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 41, 7, 54, 20, 10, 34],⟨areaIndex (2,4,8),true,(132089/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 46, 23, 43, 8, 41, 18],⟨areaIndex (5,7,9),true,(70877/500000)⟩⟩, .regular ⟨.polynomial 20,[56, 3, 43],⟨areaIndex (1,4,5),true,(57557/200000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 3, 46],⟨areaIndex (2,3,4),true,(301757/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 50, 45],⟨areaIndex (2,4,5),true,(318089/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(318089/1000000)⟩, ⟨areaIndex (2,3,4),true,(301757/1000000)⟩, ⟨areaIndex (1,4,5),true,(57557/200000)⟩,
   ⟨areaIndex (5,7,9),true,(70877/500000)⟩, ⟨areaIndex (2,4,8),true,(132089/1000000)⟩, ⟨areaIndex (2,4,7),true,(115757/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(20357/200000)⟩, ⟨areaIndex (3,5,7),true,(3511/20000)⟩, ⟨areaIndex (2,5,9),true,(65861/500000)⟩,
   ⟨areaIndex (2,5,7),true,(64137/200000)⟩, ⟨areaIndex (1,2,3),true,(333089/1000000)⟩, ⟨areaIndex (0,1,4),true,(75891/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 10,[10],⟨areaIndex (1,2,5),true,(333089/1000000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(698243/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(681911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[43, 59, 64, 16, 2, 27],⟨areaIndex (2,5,7),false,(309639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[44, 60, 65, 17, 6, 4, 53],⟨areaIndex (4,5,7),true,(29853/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[43, 51, 11, 64, 18, 10, 14],⟨areaIndex (2,7,8),true,(148077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[44, 52, 12, 65, 67, 54, 13],⟨areaIndex (3,7,8),true,(26073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[5, 53, 58, 11, 82, 18, 80],⟨areaIndex (0,1,8),true,(24209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 52, 2, 59, 9, 57, 56],⟨areaIndex (3,4,8),true,(2487/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 53, 3, 60, 21, 16],⟨areaIndex (3,5,8),true,(1651/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[36, 13, 57, 17, 20, 9, 74],⟨areaIndex (1,2,7),true,(164603/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 55],⟨areaIndex (2,3,5),true,(352071/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(352071/500000)⟩, ⟨areaIndex (1,2,7),true,(164603/1000000)⟩, ⟨areaIndex (3,5,8),true,(1651/12500)⟩,
   ⟨areaIndex (3,4,8),true,(2487/20000)⟩, ⟨areaIndex (0,1,8),true,(24209/200000)⟩, ⟨areaIndex (3,7,8),true,(26073/250000)⟩,
   ⟨areaIndex (2,7,8),true,(148077/1000000)⟩, ⟨areaIndex (4,5,7),true,(29853/200000)⟩, ⟨areaIndex (2,5,7),false,(309639/500000)⟩,
   ⟨areaIndex (2,3,4),false,(681911/1000000)⟩, ⟨areaIndex (2,4,5),false,(698243/1000000)⟩, ⟨areaIndex (1,2,5),true,(333089/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[4, 79, 71],⟨areaIndex (0,1,4),true,(61409/200000)⟩⟩, .regular ⟨.polynomial 15,[2, 74, 69],⟨areaIndex (1,2,3),true,(350603/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 8, 58],⟨areaIndex (2,5,7),true,(334077/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 70, 79, 3, 55],⟨areaIndex (2,5,9),true,(69497/500000)⟩⟩,
   .regular ⟨.polynomial 1,[78, 72, 77, 4, 56],⟨areaIndex (3,5,7),true,(87787/500000)⟩⟩, .regular ⟨.polynomial 18,[16, 7, 79, 68, 41],⟨areaIndex (1,5,8),true,(13831/125000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 63, 2, 66, 73, 13, 44],⟨areaIndex (2,4,7),true,(117251/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 65, 7, 78, 18, 10, 58],⟨areaIndex (2,4,8),true,(28179/200000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 70, 20, 67, 8, 65, 17],⟨areaIndex (5,7,9),true,(4753/31250)⟩⟩, .regular ⟨.polynomial 20,[80, 3, 67],⟨areaIndex (1,4,5),true,(37081/125000)⟩⟩,
   .regular ⟨.polynomial 7,[78, 3, 70],⟨areaIndex (2,3,4),true,(303251/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 74, 69],⟨areaIndex (2,4,5),true,(65379/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(65379/200000)⟩, ⟨areaIndex (2,3,4),true,(303251/1000000)⟩, ⟨areaIndex (1,4,5),true,(37081/125000)⟩,
   ⟨areaIndex (5,7,9),true,(4753/31250)⟩, ⟨areaIndex (2,4,8),true,(28179/200000)⟩, ⟨areaIndex (2,4,7),true,(117251/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13831/125000)⟩, ⟨areaIndex (3,5,7),true,(87787/500000)⟩, ⟨areaIndex (2,5,9),true,(69497/500000)⟩,
   ⟨areaIndex (2,5,7),true,(334077/1000000)⟩, ⟨areaIndex (1,2,3),true,(350603/1000000)⟩, ⟨areaIndex (0,1,4),true,(61409/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[10],⟨areaIndex (1,2,5),true,(350603/1000000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(696749/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(134621/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[67, 83, 88, 16, 2, 51],⟨areaIndex (2,5,7),false,(616931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[68, 84, 89, 17, 6, 4, 77],⟨areaIndex (4,5,7),true,(151633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[67, 75, 11, 88, 18, 10, 14],⟨areaIndex (2,7,8),true,(153391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[68, 76, 12, 89, 91, 78, 13],⟨areaIndex (3,7,8),true,(13037/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[5, 77, 82, 11, 106, 18, 104],⟨areaIndex (0,1,8),true,(12157/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 76, 2, 83, 9, 81, 80],⟨areaIndex (3,4,8),true,(62347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 77, 3, 84, 21, 16],⟨areaIndex (3,5,8),true,(132613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[60, 13, 81, 17, 20, 9, 98],⟨areaIndex (1,2,7),true,(173211/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 79],⟨areaIndex (2,3,5),true,(352073/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(352073/500000)⟩, ⟨areaIndex (1,2,7),true,(173211/1000000)⟩, ⟨areaIndex (3,5,8),true,(132613/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(62347/500000)⟩, ⟨areaIndex (0,1,8),true,(12157/100000)⟩, ⟨areaIndex (3,7,8),true,(13037/125000)⟩,
   ⟨areaIndex (2,7,8),true,(153391/1000000)⟩, ⟨areaIndex (4,5,7),true,(151633/1000000)⟩, ⟨areaIndex (2,5,7),false,(616931/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(134621/200000)⟩, ⟨areaIndex (2,4,5),false,(696749/1000000)⟩, ⟨areaIndex (1,2,5),true,(350603/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[4, 103, 95],⟨areaIndex (0,1,4),true,(30757/100000)⟩⟩, .regular ⟨.polynomial 15,[2, 98, 93],⟨areaIndex (1,2,3),true,(359211/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[89, 8, 82],⟨areaIndex (2,5,7),true,(339391/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 94, 103, 3, 79],⟨areaIndex (2,5,9),true,(70671/500000)⟩⟩,
   .regular ⟨.polynomial 1,[102, 96, 101, 4, 80],⟨areaIndex (3,5,7),true,(7023/40000)⟩⟩, .regular ⟨.polynomial 18,[16, 7, 103, 92, 65],⟨areaIndex (1,5,8),true,(28351/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 87, 2, 90, 97, 13, 68],⟨areaIndex (2,4,7),true,(117809/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 89, 7, 102, 18, 10, 82],⟨areaIndex (2,4,8),true,(72013/500000)⟩⟩,
   .regular ⟨.polynomial 6,[93, 94, 20, 91, 8, 89, 17],⟨areaIndex (5,7,9),true,(155303/1000000)⟩⟩, .regular ⟨.polynomial 20,[104, 3, 91],⟨areaIndex (1,4,5),true,(74851/250000)⟩⟩,
   .regular ⟨.polynomial 7,[102, 3, 94],⟨areaIndex (2,3,4),true,(303809/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 98, 93],⟨areaIndex (2,4,5),true,(165013/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(165013/500000)⟩, ⟨areaIndex (2,3,4),true,(303809/1000000)⟩, ⟨areaIndex (1,4,5),true,(74851/250000)⟩,
   ⟨areaIndex (5,7,9),true,(155303/1000000)⟩, ⟨areaIndex (2,4,8),true,(72013/500000)⟩, ⟨areaIndex (2,4,7),true,(117809/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28351/250000)⟩, ⟨areaIndex (3,5,7),true,(7023/40000)⟩, ⟨areaIndex (2,5,9),true,(70671/500000)⟩,
   ⟨areaIndex (2,5,7),true,(339391/1000000)⟩, ⟨areaIndex (1,2,3),true,(359211/1000000)⟩, ⟨areaIndex (0,1,4),true,(30757/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[10],⟨areaIndex (1,2,5),true,(359211/1000000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(696191/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(334987/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[91, 107, 112, 16, 2, 75],⟨areaIndex (2,5,7),false,(307889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[92, 108, 113, 17, 6, 4, 101],⟨areaIndex (4,5,7),true,(76211/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[91, 99, 11, 112, 18, 10, 14],⟨areaIndex (2,7,8),true,(1557/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 100, 105, 10, 129, 17, 127],⟨areaIndex (0,1,8),true,(121663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 99, 1, 106, 8, 104, 103],⟨areaIndex (3,4,8),true,(62419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 100, 2, 107, 20, 15],⟨areaIndex (3,5,8),true,(66431/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[83, 12, 104, 16, 19, 8, 121],⟨areaIndex (1,2,7),true,(11061/62500)⟩⟩,
   .regular ⟨.polynomial 14,[3, 125, 117],⟨areaIndex (0,1,4),true,(307663/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 120, 115],⟨areaIndex (1,2,3),true,(11343/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(11343/31250)⟩, ⟨areaIndex (0,1,4),true,(307663/1000000)⟩, ⟨areaIndex (1,2,7),true,(11061/62500)⟩,
   ⟨areaIndex (3,5,8),true,(66431/500000)⟩, ⟨areaIndex (3,4,8),true,(62419/500000)⟩, ⟨areaIndex (0,1,8),true,(121663/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(1557/10000)⟩, ⟨areaIndex (4,5,7),true,(76211/500000)⟩, ⟨areaIndex (2,5,7),false,(307889/500000)⟩,
   ⟨areaIndex (2,3,4),false,(334987/500000)⟩, ⟨areaIndex (2,4,5),false,(696191/1000000)⟩, ⟨areaIndex (1,2,5),true,(359211/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[111, 6, 104],⟨areaIndex (2,5,7),true,(3417/10000)⟩⟩, .regular ⟨.polynomial 17,[12, 116, 125, 25, 101],⟨areaIndex (2,5,9),true,(28499/200000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 5, 124, 113, 86],⟨areaIndex (1,5,8),true,(57381/500000)⟩⟩, .regular ⟨.polynomial 19,[27, 108, 1, 111, 118, 10, 89],⟨areaIndex (2,4,7),true,(59019/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 110, 28, 123, 15, 8, 103],⟨areaIndex (2,4,8),true,(29103/200000)⟩⟩, .regular ⟨.polynomial 6,[114, 115, 17, 112, 29, 110, 14],⟨areaIndex (5,7,9),true,(9779/62500)⟩⟩,
   .regular ⟨.polynomial 20,[125, 3, 112],⟨areaIndex (1,4,5),true,(150381/500000)⟩⟩, .regular ⟨.polynomial 7,[123, 3, 115],⟨areaIndex (2,3,4),true,(152019/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 119, 114],⟨areaIndex (2,4,5),true,(66303/200000)⟩⟩, .regular ⟨.polynomial 10,[9],⟨areaIndex (1,2,5),true,(11343/31250)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(347981/500000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(133697/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(133697/200000)⟩, ⟨areaIndex (2,4,5),false,(347981/500000)⟩, ⟨areaIndex (1,2,5),true,(11343/31250)⟩,
   ⟨areaIndex (2,4,5),true,(66303/200000)⟩, ⟨areaIndex (2,3,4),true,(152019/500000)⟩, ⟨areaIndex (1,4,5),true,(150381/500000)⟩,
   ⟨areaIndex (5,7,9),true,(9779/62500)⟩, ⟨areaIndex (2,4,8),true,(29103/200000)⟩, ⟨areaIndex (2,4,7),true,(59019/500000)⟩,
   ⟨areaIndex (1,5,8),true,(57381/500000)⟩, ⟨areaIndex (2,5,9),true,(28499/200000)⟩, ⟨areaIndex (2,5,7),true,(3417/10000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[112, 128, 133, 14, 2, 96],⟨areaIndex (2,5,7),false,(615273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[113, 129, 134, 15, 6, 4, 122],⟨areaIndex (4,5,7),true,(152803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[112, 120, 11, 133, 16, 10, 13],⟨areaIndex (2,7,8),true,(78349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 121, 126, 10, 150, 16, 148],⟨areaIndex (0,1,8),true,(30421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 120, 1, 127, 8, 125, 124],⟨areaIndex (3,4,8),true,(62449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 121, 2, 128, 41, 36],⟨areaIndex (3,5,8),true,(132971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[104, 12, 125, 37, 18, 8, 142],⟨areaIndex (1,2,7),true,(89281/500000)⟩⟩, .regular ⟨.polynomial 14,[3, 146, 138],⟨areaIndex (0,1,4),true,(76921/250000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 141, 136],⟨areaIndex (1,2,3),true,(182281/500000)⟩⟩, .regular ⟨.polynomial 16,[132, 6, 125],⟨areaIndex (2,5,7),true,(171349/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 137, 146, 46, 122],⟨areaIndex (2,5,9),true,(143/1000)⟩⟩, .regular ⟨.polynomial 18,[13, 5, 145, 134, 107],⟨areaIndex (1,5,8),true,(115357/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(115357/1000000)⟩, ⟨areaIndex (2,5,9),true,(143/1000)⟩, ⟨areaIndex (2,5,7),true,(171349/500000)⟩,
   ⟨areaIndex (1,2,3),true,(182281/500000)⟩, ⟨areaIndex (0,1,4),true,(76921/250000)⟩, ⟨areaIndex (1,2,7),true,(89281/500000)⟩,
   ⟨areaIndex (3,5,8),true,(132971/1000000)⟩, ⟨areaIndex (3,4,8),true,(62449/500000)⟩, ⟨areaIndex (0,1,8),true,(30421/250000)⟩,
   ⟨areaIndex (2,7,8),true,(78349/500000)⟩, ⟨areaIndex (4,5,7),true,(152803/1000000)⟩, ⟨areaIndex (2,5,7),false,(615273/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[48, 129, 1, 132, 139, 10, 110],⟨areaIndex (2,4,7),true,(118143/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 131, 49, 144, 15, 8, 124],⟨areaIndex (2,4,8),true,(146161/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[135, 136, 17, 133, 50, 131, 14],⟨areaIndex (5,7,9),true,(157019/1000000)⟩⟩, .regular ⟨.polynomial 20,[146, 3, 133],⟨areaIndex (1,4,5),true,(301357/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[144, 3, 136],⟨areaIndex (2,3,4),true,(304143/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 140, 135],⟨areaIndex (2,4,5),true,(332161/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9],⟨areaIndex (1,2,5),true,(182281/500000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(695857/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(667839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[133, 149, 154, 14, 2, 117],⟨areaIndex (2,5,7),false,(615061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[134, 150, 155, 15, 6, 4, 143],⟨areaIndex (4,5,7),true,(152969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[133, 141, 11, 154, 16, 10, 13],⟨areaIndex (2,7,8),true,(157127/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(157127/1000000)⟩, ⟨areaIndex (4,5,7),true,(152969/1000000)⟩, ⟨areaIndex (2,5,7),false,(615061/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(667839/1000000)⟩, ⟨areaIndex (2,4,5),false,(695857/1000000)⟩, ⟨areaIndex (1,2,5),true,(182281/500000)⟩,
   ⟨areaIndex (2,4,5),true,(332161/1000000)⟩, ⟨areaIndex (2,3,4),true,(304143/1000000)⟩, ⟨areaIndex (1,4,5),true,(301357/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(157019/1000000)⟩, ⟨areaIndex (2,4,8),true,(146161/1000000)⟩, ⟨areaIndex (2,4,7),true,(118143/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 142, 147, 10, 171, 16, 169],⟨areaIndex (0,1,8),true,(30423/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 141, 1, 148, 8, 146, 145],⟨areaIndex (3,4,8),true,(4997/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 142, 2, 149, 62, 57],⟨areaIndex (3,5,8),true,(133017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 12, 146, 58, 18, 8, 163],⟨areaIndex (1,2,7),true,(22407/125000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 167, 159],⟨areaIndex (0,1,4),true,(76923/250000)⟩⟩, .regular ⟨.polynomial 15,[1, 162, 157],⟨areaIndex (1,2,3),true,(45657/125000)⟩⟩,
   .regular ⟨.polynomial 16,[153, 6, 146],⟨areaIndex (2,5,7),true,(343127/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 158, 167, 67, 143],⟨areaIndex (2,5,9),true,(143213/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 5, 166, 155, 128],⟨areaIndex (1,5,8),true,(14451/125000)⟩⟩, .regular ⟨.polynomial 19,[69, 150, 1, 153, 160, 10, 131],⟨areaIndex (2,4,7),true,(29547/250000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 152, 70, 165, 15, 8, 145],⟨areaIndex (2,4,8),true,(36609/250000)⟩⟩, .regular ⟨.polynomial 6,[156, 157, 17, 154, 71, 152, 14],⟨areaIndex (5,7,9),true,(157261/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(157261/1000000)⟩, ⟨areaIndex (2,4,8),true,(36609/250000)⟩, ⟨areaIndex (2,4,7),true,(29547/250000)⟩,
   ⟨areaIndex (1,5,8),true,(14451/125000)⟩, ⟨areaIndex (2,5,9),true,(143213/1000000)⟩, ⟨areaIndex (2,5,7),true,(343127/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(45657/125000)⟩, ⟨areaIndex (0,1,4),true,(76923/250000)⟩, ⟨areaIndex (1,2,7),true,(22407/125000)⟩,
   ⟨areaIndex (3,5,8),true,(133017/1000000)⟩, ⟨areaIndex (3,4,8),true,(4997/40000)⟩, ⟨areaIndex (0,1,8),true,(30423/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[167, 3, 154],⟨areaIndex (1,4,5),true,(37701/125000)⟩⟩, .regular ⟨.polynomial 7,[165, 3, 157],⟨areaIndex (2,3,4),true,(76047/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 161, 156],⟨areaIndex (2,4,5),true,(83109/250000)⟩⟩, .regular ⟨.polynomial 10,[9],⟨areaIndex (1,2,5),true,(45657/125000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(173953/250000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(166891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[154, 170, 175, 14, 2, 138],⟨areaIndex (2,5,7),false,(76871/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[155, 171, 176, 15, 6, 4, 164],⟨areaIndex (4,5,7),true,(1913/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[154, 162, 11, 175, 16, 10, 13],⟨areaIndex (2,7,8),true,(78657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 163, 168, 10, 192, 16, 190],⟨areaIndex (0,1,8),true,(24339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 162, 1, 169, 8, 167, 166],⟨areaIndex (3,4,8),true,(124937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 163, 2, 170, 83, 78],⟨areaIndex (3,5,8),true,(133037/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(133037/1000000)⟩, ⟨areaIndex (3,4,8),true,(124937/1000000)⟩, ⟨areaIndex (0,1,8),true,(24339/200000)⟩,
   ⟨areaIndex (2,7,8),true,(78657/500000)⟩, ⟨areaIndex (4,5,7),true,(1913/12500)⟩, ⟨areaIndex (2,5,7),false,(76871/125000)⟩,
   ⟨areaIndex (2,3,4),false,(166891/250000)⟩, ⟨areaIndex (2,4,5),false,(173953/250000)⟩, ⟨areaIndex (1,2,5),true,(45657/125000)⟩,
   ⟨areaIndex (2,4,5),true,(83109/250000)⟩, ⟨areaIndex (2,3,4),true,(76047/250000)⟩, ⟨areaIndex (1,4,5),true,(37701/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[146, 12, 167, 79, 18, 8, 184],⟨areaIndex (1,2,7),true,(4489/25000)⟩⟩, .regular ⟨.polynomial 14,[3, 188, 180],⟨areaIndex (0,1,4),true,(61539/200000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 183, 178],⟨areaIndex (1,2,3),true,(9139/25000)⟩⟩, .regular ⟨.polynomial 16,[174, 6, 167],⟨areaIndex (2,5,7),true,(171657/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 179, 188, 88, 164],⟨areaIndex (2,5,9),true,(71653/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 5, 187, 176, 149],⟨areaIndex (1,5,8),true,(57859/500000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 171, 1, 174, 181, 10, 152],⟨areaIndex (2,4,7),true,(118207/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 173, 91, 186, 15, 8, 166],⟨areaIndex (2,4,8),true,(146557/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[177, 178, 17, 175, 92, 173, 14],⟨areaIndex (5,7,9),true,(39341/250000)⟩⟩, .regular ⟨.polynomial 7,[185, 2, 177],⟨areaIndex (2,3,4),true,(304207/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 181, 176],⟨areaIndex (2,4,5),true,(332557/1000000)⟩⟩, .regular ⟨.polynomial 10,[8],⟨areaIndex (1,2,5),true,(9139/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(9139/25000)⟩, ⟨areaIndex (2,4,5),true,(332557/1000000)⟩, ⟨areaIndex (2,3,4),true,(304207/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(39341/250000)⟩, ⟨areaIndex (2,4,8),true,(146557/1000000)⟩, ⟨areaIndex (2,4,7),true,(118207/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(57859/500000)⟩, ⟨areaIndex (2,5,9),true,(71653/500000)⟩, ⟨areaIndex (2,5,7),true,(171657/500000)⟩,
   ⟨areaIndex (1,2,3),true,(9139/25000)⟩, ⟨areaIndex (0,1,4),true,(61539/200000)⟩, ⟨areaIndex (1,2,7),true,(4489/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(695793/1000000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(667443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[174, 190, 195, 13, 2, 158],⟨areaIndex (2,5,7),false,(614927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[173, 181, 9, 194, 14, 8, 11],⟨areaIndex (2,7,8),true,(31479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[3, 182, 187, 8, 211, 14, 209],⟨areaIndex (0,1,8),true,(3803/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 181, 1, 188, 7, 186, 185],⟨areaIndex (3,4,8),true,(62471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[164, 9, 185, 97, 15, 6, 202],⟨areaIndex (1,2,7),true,(44923/250000)⟩⟩, .regular ⟨.polynomial 14,[2, 206, 198],⟨areaIndex (0,1,4),true,(19231/62500)⟩⟩,
   .regular ⟨.polynomial 15,[1, 201, 196],⟨areaIndex (1,2,3),true,(91423/250000)⟩⟩, .regular ⟨.polynomial 21,[0, 207, 105, 4, 9, 209, 180],⟨areaIndex (0,2,8),true,(155223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 188, 106, 201, 10, 4, 181],⟨areaIndex (2,4,8),true,(146609/1000000)⟩⟩, .regular ⟨.polynomial 6,[192, 193, 12, 190, 107, 188, 9],⟨areaIndex (5,7,9),true,(15741/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(15741/100000)⟩, ⟨areaIndex (2,4,8),true,(146609/1000000)⟩, ⟨areaIndex (0,2,8),true,(155223/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(91423/250000)⟩, ⟨areaIndex (0,1,4),true,(19231/62500)⟩, ⟨areaIndex (1,2,7),true,(44923/250000)⟩,
   ⟨areaIndex (3,4,8),true,(62471/500000)⟩, ⟨areaIndex (0,1,8),true,(3803/31250)⟩, ⟨areaIndex (2,7,8),true,(31479/200000)⟩,
   ⟨areaIndex (2,5,7),false,(614927/1000000)⟩, ⟨areaIndex (2,3,4),false,(667443/1000000)⟩, ⟨areaIndex (2,4,5),false,(695793/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[1, 195, 190],⟨areaIndex (2,4,5),true,(332609/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,3,4),false,(43269/62500)⟩⟩,
   .regular ⟨.polynomial 10,[5],⟨areaIndex (1,2,5),true,(91423/250000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(667391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[188, 204, 209, 9, 11, 6, 216],⟨areaIndex (0,7,8),true,(105183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[175, 5, 196, 108, 8, 2, 213],⟨areaIndex (1,2,7),true,(719/4000)⟩⟩,
   .regular ⟨.polynomial 23,[216, 1, 194],⟨areaIndex (0,5,7),true,(291183/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 212, 207],⟨areaIndex (1,2,3),true,(1463/4000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 8, 214, 202, 5, 199, 176],⟨areaIndex (1,7,9),true,(32623/200000)⟩⟩, .regular ⟨.polynomial 6,[202, 203, 8, 200, 117, 198, 5],⟨areaIndex (5,7,9),true,(157429/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 201, 0],⟨areaIndex (3,5,9),true,(106501/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(106501/250000)⟩, ⟨areaIndex (5,7,9),true,(157429/1000000)⟩, ⟨areaIndex (1,7,9),true,(32623/200000)⟩,
   ⟨areaIndex (1,2,3),true,(1463/4000)⟩, ⟨areaIndex (0,5,7),true,(291183/1000000)⟩, ⟨areaIndex (1,2,7),true,(719/4000)⟩,
   ⟨areaIndex (0,7,8),true,(105183/1000000)⟩, ⟨areaIndex (2,3,4),false,(667391/1000000)⟩, ⟨areaIndex (1,2,5),true,(91423/250000)⟩,
   ⟨areaIndex (1,3,4),false,(43269/62500)⟩, ⟨areaIndex (2,4,5),true,(332609/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(291183/1000000)⟩, ⟨areaIndex (1,2,3),true,(1463/4000)⟩, ⟨areaIndex (1,3,4),false,(43269/62500)⟩,
   ⟨areaIndex (1,7,9),true,(32623/200000)⟩, ⟨areaIndex (3,5,9),true,(106501/250000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmStage1
