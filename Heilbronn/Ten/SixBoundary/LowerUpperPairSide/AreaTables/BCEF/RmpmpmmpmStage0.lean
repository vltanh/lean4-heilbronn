module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((226167/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((117341/500000),(907/1000)), ((370533/1000000),(907/1000)), ((125449/200000),(1)), ((119863/1000000),(737189/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,5,9),false,(440560824563/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (440560824563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 2 4 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (1,2,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,3,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,4,5,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,5,7,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,4,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,1,9) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (1,3,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (2,3,4) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (3,4,7) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 4 1 3 5 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 1 3 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 1 3 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 1 3 5 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 0 1 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,5,7)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((-1),[(1,4,5),(1,5,7)]), ((-1156/625),[(1,4,5)]), ((1156/625),[(4,5,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .fan (1,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 1 3 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,4,7)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,0,4,7,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,1,7,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,4,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[28, 22, 27, 24, 2],⟨areaIndex (2,3,7),true,(93367/1000000)⟩⟩, .regular ⟨.polynomial 1,[35, 18, 34, 19, 5],⟨areaIndex (3,5,7),true,(27261/125000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 16, 36, 18, 2],⟨areaIndex (1,3,8),true,(104471/500000)⟩⟩, .regular ⟨.polynomial 3,[31, 17, 30, 19, 3],⟨areaIndex (2,3,8),true,(104471/500000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 18, 20, 2, 4],⟨areaIndex (3,7,8),true,(117351/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 38, 27, 40, 29, 39, 12],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 3, 26, 40, 27, 39, 13],⟨areaIndex (5,7,8),true,(73301/500000)⟩⟩, .regular ⟨.polynomial 7,[43, 40, 6],⟨areaIndex (1,2,3),true,(279367/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 31, 24],⟨areaIndex (2,3,4),true,(197471/500000)⟩⟩, .regular ⟨.polynomial 9,[33, 31, 3],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 30, 3],⟨areaIndex (2,5,8),true,(166301/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 6, 22],⟨areaIndex (3,4,7),true,(303351/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(303351/1000000)⟩, ⟨areaIndex (2,5,8),true,(166301/500000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩,
   ⟨areaIndex (2,3,4),true,(197471/500000)⟩, ⟨areaIndex (1,2,3),true,(279367/1000000)⟩, ⟨areaIndex (5,7,8),true,(73301/500000)⟩,
   ⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (3,7,8),true,(117351/1000000)⟩, ⟨areaIndex (2,3,8),true,(104471/500000)⟩,
   ⟨areaIndex (1,3,8),true,(104471/500000)⟩, ⟨areaIndex (3,5,7),true,(27261/125000)⟩, ⟨areaIndex (2,3,7),true,(93367/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4],⟨areaIndex (1,2,5),true,(279367/1000000)⟩⟩, .regular ⟨.polynomial 13,[31],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (2,4,5),false,(302529/500000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[23, 15, 49, 52, 47, 6, 34],⟨areaIndex (4,5,7),true,(160583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[22, 37, 47, 53, 49, 43, 30],⟨areaIndex (3,7,9),true,(5879/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 34, 41, 14, 25, 24],⟨areaIndex (1,2,8),false,(13093/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 2, 41, 43, 10, 46],⟨areaIndex (2,3,7),true,(76929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 3, 42, 44, 6, 38],⟨areaIndex (3,5,7),false,(18259/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[22, 31, 40, 43, 65, 63, 62],⟨areaIndex (0,1,7),true,(112631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[22, 34, 36, 38, 13, 49],⟨areaIndex (2,3,8),true,(236313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[23, 35, 37, 39, 11, 21],⟨areaIndex (3,7,8),true,(123099/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123099/1000000)⟩, ⟨areaIndex (2,3,8),true,(236313/1000000)⟩, ⟨areaIndex (0,1,7),true,(112631/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(18259/40000)⟩, ⟨areaIndex (2,3,7),true,(76929/500000)⟩, ⟨areaIndex (1,2,8),false,(13093/20000)⟩,
   ⟨areaIndex (3,7,9),true,(5879/50000)⟩, ⟨areaIndex (4,5,7),true,(160583/1000000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩,
   ⟨areaIndex (2,4,5),false,(302529/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279367/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[2, 61, 53],⟨areaIndex (0,1,9),true,(298631/1000000)⟩⟩, .regular ⟨.polynomial 16,[61, 58, 5],⟨areaIndex (1,2,3),true,(169929/500000)⟩⟩,
   .regular ⟨.polynomial 17,[59, 55, 8],⟨areaIndex (1,3,9),true,(15179/50000)⟩⟩, .regular ⟨.polynomial 18,[4, 50, 43],⟨areaIndex (2,3,4),true,(422313/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[52, 50, 11],⟨areaIndex (2,4,5),true,(346583/1000000)⟩⟩, .regular ⟨.polynomial 20,[45, 5, 40],⟨areaIndex (3,4,7),true,(309099/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 52, 17, 10, 16],⟨areaIndex (1,2,7),true,(103453/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 53, 58, 55, 16],⟨areaIndex (2,3,7),true,(31613/200000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 50, 66, 4, 18],⟨areaIndex (1,3,4),true,(486501/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 3, 66, 51, 37],⟨areaIndex (3,5,7),true,(119243/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 48, 68, 50, 34],⟨areaIndex (1,3,8),true,(32241/125000)⟩⟩, .regular ⟨.polynomial 3,[7, 49, 62, 51, 35],⟨areaIndex (2,3,8),true,(9711/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(9711/40000)⟩, ⟨areaIndex (1,3,8),true,(32241/125000)⟩, ⟨areaIndex (3,5,7),true,(119243/500000)⟩,
   ⟨areaIndex (1,3,4),true,(486501/1000000)⟩, ⟨areaIndex (2,3,7),true,(31613/200000)⟩, ⟨areaIndex (1,2,7),true,(103453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(309099/1000000)⟩, ⟨areaIndex (2,4,5),true,(346583/1000000)⟩, ⟨areaIndex (2,3,4),true,(422313/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(15179/50000)⟩, ⟨areaIndex (1,2,3),true,(169929/500000)⟩, ⟨areaIndex (0,1,9),true,(298631/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[6, 50, 52, 2, 36],⟨areaIndex (3,7,8),true,(16159/125000)⟩⟩, .regular ⟨.polynomial 23,[77, 55, 75, 64, 22],⟨areaIndex (0,3,5),true,(136037/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 4, 72, 60, 24],⟨areaIndex (1,5,7),true,(8529/50000)⟩⟩, .regular ⟨.polynomial 5,[10, 72, 61, 6, 63, 73, 46],⟨areaIndex (4,5,7),true,(192853/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 46, 74, 64, 73, 11, 12],⟨areaIndex (1,5,7),false,(314429/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 63, 11, 28, 74, 12, 27],⟨areaIndex (1,4,7),true,(28403/125000)⟩⟩,
   .regular ⟨.polynomial 27,[75, 31, 5, 29, 7, 64, 28],⟨areaIndex (1,7,8),true,(6313/50000)⟩⟩, .regular ⟨.polynomial 28,[77, 54, 4, 59, 76, 55, 22],⟨areaIndex (1,4,8),true,(22147/125000)⟩⟩,
   .regular ⟨.polynomial 29,[78, 81, 6, 73, 86, 26, 53],⟨areaIndex (5,7,9),true,(9697/100000)⟩⟩, .regular ⟨.polynomial 7,[14, 78, 13],⟨areaIndex (1,2,3),true,(177259/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 4, 70],⟨areaIndex (1,2,4),true,(423677/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 3, 63],⟨areaIndex (1,3,4),true,(66013/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(66013/125000)⟩, ⟨areaIndex (1,2,4),true,(423677/1000000)⟩, ⟨areaIndex (1,2,3),true,(177259/500000)⟩,
   ⟨areaIndex (5,7,9),true,(9697/100000)⟩, ⟨areaIndex (1,4,8),true,(22147/125000)⟩, ⟨areaIndex (1,7,8),true,(6313/50000)⟩,
   ⟨areaIndex (1,4,7),true,(28403/125000)⟩, ⟨areaIndex (1,5,7),false,(314429/500000)⟩, ⟨areaIndex (4,5,7),true,(192853/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(8529/50000)⟩, ⟨areaIndex (0,3,5),true,(136037/1000000)⟩, ⟨areaIndex (3,7,8),true,(16159/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[82, 81, 27],⟨areaIndex (1,5,7),true,(121293/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 72, 65],⟨areaIndex (2,3,4),true,(17151/40000)⟩⟩,
   .regular ⟨.polynomial 9,[74, 72, 10],⟨areaIndex (2,4,5),true,(378853/1000000)⟩⟩, .regular ⟨.polynomial 11,[67, 14, 62],⟨areaIndex (3,4,7),true,(39409/125000)⟩⟩,
   .regular ⟨.polynomial 12,[6],⟨areaIndex (1,2,5),true,(177259/500000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(22849/40000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,4),false,(621147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[36, 75, 12, 24, 28, 81, 68],⟨areaIndex (3,7,9),true,(24583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[1, 72, 79, 20, 63, 62],⟨areaIndex (1,2,8),false,(129491/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 73, 80, 21, 6, 75],⟨areaIndex (4,5,8),true,(19699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[4, 18, 80, 82, 11, 5],⟨areaIndex (1,2,7),true,(15837/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 19, 81, 83, 9, 86],⟨areaIndex (2,3,7),true,(168479/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(168479/1000000)⟩, ⟨areaIndex (1,2,7),true,(15837/125000)⟩, ⟨areaIndex (4,5,8),true,(19699/200000)⟩,
   ⟨areaIndex (1,2,8),false,(129491/200000)⟩, ⟨areaIndex (3,7,9),true,(24583/200000)⟩, ⟨areaIndex (2,3,4),false,(621147/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(22849/40000)⟩, ⟨areaIndex (1,2,5),true,(177259/500000)⟩, ⟨areaIndex (3,4,7),true,(39409/125000)⟩,
   ⟨areaIndex (2,4,5),true,(378853/1000000)⟩, ⟨areaIndex (2,3,4),true,(17151/40000)⟩, ⟨areaIndex (1,5,7),true,(121293/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 20, 82, 84, 46, 78],⟨areaIndex (3,5,7),false,(55101/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 21, 83, 85, 7],⟨areaIndex (4,5,7),false,(15409/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[63, 17, 81, 84, 106, 104, 37],⟨areaIndex (0,1,7),true,(114703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[63, 5, 77, 79, 15, 97],⟨areaIndex (1,3,8),true,(1071/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[64, 6, 78, 80, 97, 22, 15],⟨areaIndex (1,7,8),true,(160001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[65, 7, 79, 81, 15, 92],⟨areaIndex (2,3,8),true,(244301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[66, 8, 80, 82, 14, 32],⟨areaIndex (3,7,8),true,(130729/1000000)⟩⟩, .support 33 ⟨areaIndex (1,4,5), areaIndex (1,5,7), areaIndex (4,5,7), (1156/625)⟩ [5, 26] ⟨areaIndex (1,4,5),false,(72959/125000)⟩,
   .regular ⟨.polynomial 15,[5, 105, 97],⟨areaIndex (0,1,9),true,(300703/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 102, 9],⟨areaIndex (1,2,3),true,(15527/40000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 26, 86],⟨areaIndex (1,3,4),true,(268963/500000)⟩⟩, .regular ⟨.polynomial 17,[104, 100, 15],⟨areaIndex (1,3,9),true,(61783/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(61783/200000)⟩, ⟨areaIndex (1,3,4),true,(268963/500000)⟩, ⟨areaIndex (1,2,3),true,(15527/40000)⟩,
   ⟨areaIndex (0,1,9),true,(300703/1000000)⟩, ⟨areaIndex (1,4,5),false,(72959/125000)⟩, ⟨areaIndex (3,7,8),true,(130729/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(244301/1000000)⟩, ⟨areaIndex (1,7,8),true,(160001/1000000)⟩, ⟨areaIndex (1,3,8),true,(1071/4000)⟩,
   ⟨areaIndex (0,1,7),true,(114703/1000000)⟩, ⟨areaIndex (4,5,7),false,(15409/40000)⟩, ⟨areaIndex (3,5,7),false,(55101/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[6, 95, 88],⟨areaIndex (2,3,4),true,(430301/1000000)⟩⟩, .regular ⟨.polynomial 35,[89, 87, 15],⟨areaIndex (3,4,5),true,(56899/200000)⟩⟩,
   .regular ⟨.polynomial 20,[90, 7, 85],⟨areaIndex (3,4,7),true,(316729/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 97, 22, 15, 61],⟨areaIndex (1,2,7),true,(132911/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 98, 103, 100, 22],⟨areaIndex (2,3,7),true,(21091/125000)⟩⟩, .regular ⟨.polynomial 1,[111, 2, 110, 3, 81],⟨areaIndex (3,5,7),true,(61057/250000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 92, 112, 94, 78],⟨areaIndex (1,3,8),true,(270069/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 93, 106, 95, 79],⟨areaIndex (2,3,8),true,(244661/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 94, 96, 2, 80],⟨areaIndex (3,7,8),true,(132429/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 97, 104, 7, 26],⟨areaIndex (4,5,8),true,(49659/500000)⟩⟩,
   .regular ⟨.polynomial 37,[124, 31, 120, 29, 14],⟨areaIndex (0,2,5),true,(29213/250000)⟩⟩, .regular ⟨.polynomial 23,[0, 9, 121, 110, 29],⟨areaIndex (0,3,5),true,(39217/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(39217/250000)⟩, ⟨areaIndex (0,2,5),true,(29213/250000)⟩, ⟨areaIndex (4,5,8),true,(49659/500000)⟩,
   ⟨areaIndex (3,7,8),true,(132429/1000000)⟩, ⟨areaIndex (2,3,8),true,(244661/1000000)⟩, ⟨areaIndex (1,3,8),true,(270069/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(61057/250000)⟩, ⟨areaIndex (2,3,7),true,(21091/125000)⟩, ⟨areaIndex (1,2,7),true,(132911/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(316729/1000000)⟩, ⟨areaIndex (3,4,5),true,(56899/200000)⟩, ⟨areaIndex (2,3,4),true,(430301/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[33, 117, 106, 13, 108, 118, 91],⟨areaIndex (4,5,7),true,(204069/1000000)⟩⟩, .regular ⟨.polynomial 25,[119, 109, 36, 12, 118, 34, 91],⟨areaIndex (3,5,7),true,(15787/62500)⟩⟩,
   .regular ⟨.polynomial 25,[25, 92, 120, 110, 119, 35, 13],⟨areaIndex (1,5,7),false,(581961/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 109, 12, 34, 120, 36, 73],⟨areaIndex (1,4,7),true,(273989/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[122, 99, 39, 104, 121, 6, 27],⟨areaIndex (1,4,8),true,(99999/500000)⟩⟩, .regular ⟨.polynomial 29,[123, 126, 5, 118, 131, 33, 98],⟨areaIndex (5,7,9),true,(49961/500000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 123, 13],⟨areaIndex (1,2,3),true,(394639/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 3, 115],⟨areaIndex (1,2,4),true,(4999/10000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 3, 108],⟨areaIndex (1,3,4),true,(563067/1000000)⟩⟩, .regular ⟨.polynomial 32,[127, 126, 32],⟨areaIndex (1,5,7),true,(258253/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 117, 110],⟨areaIndex (2,3,4),true,(430661/1000000)⟩⟩, .regular ⟨.polynomial 9,[119, 117, 10],⟨areaIndex (2,4,5),true,(390069/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(390069/1000000)⟩, ⟨areaIndex (2,3,4),true,(430661/1000000)⟩, ⟨areaIndex (1,5,7),true,(258253/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(563067/1000000)⟩, ⟨areaIndex (1,2,4),true,(4999/10000)⟩, ⟨areaIndex (1,2,3),true,(394639/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(49961/500000)⟩, ⟨areaIndex (1,4,8),true,(99999/500000)⟩, ⟨areaIndex (1,4,7),true,(273989/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(581961/1000000)⟩, ⟨areaIndex (3,5,7),true,(15787/62500)⟩, ⟨areaIndex (4,5,7),true,(204069/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[112, 110, 14],⟨areaIndex (3,4,5),true,(142659/500000)⟩⟩, .regular ⟨.polynomial 11,[113, 16, 108],⟨areaIndex (3,4,7),true,(318429/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (1,2,5),true,(394639/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(357341/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (2,4,5),false,(569339/1000000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (2,3,4),false,(609931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[45, 122, 37, 26, 30, 128, 115],⟨areaIndex (3,7,9),true,(124013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[1, 119, 126, 23, 110, 109],⟨areaIndex (1,2,8),false,(322547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 120, 127, 24, 8, 7],⟨areaIndex (4,5,8),true,(5149/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[4, 20, 127, 129, 13, 6],⟨areaIndex (1,2,7),true,(3653/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[5, 21, 128, 130, 112, 137],⟨areaIndex (1,4,7),false,(505141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 22, 129, 131, 5, 107],⟨areaIndex (3,4,7),false,(475019/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(475019/1000000)⟩, ⟨areaIndex (1,4,7),false,(505141/1000000)⟩, ⟨areaIndex (1,2,7),true,(3653/25000)⟩,
   ⟨areaIndex (4,5,8),true,(5149/50000)⟩, ⟨areaIndex (1,2,8),false,(322547/500000)⟩, ⟨areaIndex (3,7,9),true,(124013/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(609931/1000000)⟩, ⟨areaIndex (2,4,5),false,(569339/1000000)⟩, ⟨areaIndex (2,3,5),false,(357341/500000)⟩,
   ⟨areaIndex (1,2,5),true,(394639/1000000)⟩, ⟨areaIndex (3,4,7),true,(318429/1000000)⟩, ⟨areaIndex (3,4,5),true,(142659/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 23, 130, 132, 8, 11],⟨areaIndex (3,5,7),false,(217297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 24, 131, 133, 8],⟨areaIndex (4,5,7),false,(383339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[111, 20, 129, 132, 154, 152, 41],⟨areaIndex (0,1,7),true,(57461/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[111, 6, 125, 127, 18, 145],⟨areaIndex (1,3,8),true,(69001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[112, 7, 126, 128, 145, 24, 18],⟨areaIndex (1,7,8),true,(174739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[113, 8, 127, 129, 18, 140],⟨areaIndex (2,3,8),true,(122373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[114, 9, 128, 130, 16, 28],⟨areaIndex (3,7,8),true,(26961/200000)⟩⟩, .support 33 ⟨areaIndex (1,4,5), areaIndex (1,5,7), areaIndex (4,5,7), (1156/625)⟩ [5, 28] ⟨areaIndex (1,4,5),false,(559327/1000000)⟩,
   .regular ⟨.polynomial 15,[5, 153, 145],⟨areaIndex (0,1,9),true,(150461/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 29, 141],⟨areaIndex (1,2,4),true,(513109/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 29, 134],⟨areaIndex (1,3,4),true,(284501/500000)⟩⟩, .regular ⟨.polynomial 17,[152, 148, 16],⟨areaIndex (1,3,9),true,(310013/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(310013/1000000)⟩, ⟨areaIndex (1,3,4),true,(284501/500000)⟩, ⟨areaIndex (1,2,4),true,(513109/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(150461/500000)⟩, ⟨areaIndex (1,4,5),false,(559327/1000000)⟩, ⟨areaIndex (3,7,8),true,(26961/200000)⟩,
   ⟨areaIndex (2,3,8),true,(122373/500000)⟩, ⟨areaIndex (1,7,8),true,(174739/1000000)⟩, ⟨areaIndex (1,3,8),true,(69001/250000)⟩,
   ⟨areaIndex (0,1,7),true,(57461/500000)⟩, ⟨areaIndex (4,5,7),false,(383339/1000000)⟩, ⟨areaIndex (3,5,7),false,(217297/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[6, 143, 136],⟨areaIndex (2,3,4),true,(215373/500000)⟩⟩, .regular ⟨.polynomial 35,[137, 135, 16],⟨areaIndex (3,4,5),true,(14449/50000)⟩⟩,
   .regular ⟨.polynomial 20,[138, 7, 133],⟨areaIndex (3,4,7),true,(64161/200000)⟩⟩, .regular ⟨.polynomial 40,[5, 145, 24, 147, 22],⟨areaIndex (1,2,7),true,(74139/500000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 146, 151, 148, 23],⟨areaIndex (2,3,7),true,(169359/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 139, 159, 141, 125],⟨areaIndex (1,3,8),true,(55481/200000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 140, 153, 142, 126],⟨areaIndex (2,3,8),true,(122383/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 141, 143, 41, 127],⟨areaIndex (3,7,8),true,(27073/200000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 144, 151, 6, 26],⟨areaIndex (4,5,8),true,(51769/500000)⟩⟩, .regular ⟨.polynomial 37,[171, 33, 167, 30, 13],⟨areaIndex (0,2,5),true,(65237/500000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 8, 168, 157, 29],⟨areaIndex (0,3,5),true,(165223/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 164, 153, 12, 155, 165, 138],⟨areaIndex (4,5,7),true,(26217/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(26217/125000)⟩, ⟨areaIndex (0,3,5),true,(165223/1000000)⟩, ⟨areaIndex (0,2,5),true,(65237/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51769/500000)⟩, ⟨areaIndex (3,7,8),true,(27073/200000)⟩, ⟨areaIndex (2,3,8),true,(122383/500000)⟩,
   ⟨areaIndex (1,3,8),true,(55481/200000)⟩, ⟨areaIndex (2,3,7),true,(169359/1000000)⟩, ⟨areaIndex (1,2,7),true,(74139/500000)⟩,
   ⟨areaIndex (3,4,7),true,(64161/200000)⟩, ⟨areaIndex (3,4,5),true,(14449/50000)⟩, ⟨areaIndex (2,3,4),true,(215373/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[166, 156, 38, 11, 165, 36, 138],⟨areaIndex (3,5,7),true,(262773/1000000)⟩⟩, .regular ⟨.polynomial 25,[24, 139, 167, 157, 166, 37, 12],⟨areaIndex (1,5,7),false,(113549/200000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 156, 11, 35, 167, 38, 34],⟨areaIndex (1,4,7),true,(150973/500000)⟩⟩, .regular ⟨.polynomial 41,[138, 35, 150, 36, 15, 39, 16],⟨areaIndex (2,5,9),false,(846247/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[170, 147, 42, 152, 169, 7, 27],⟨areaIndex (1,4,8),true,(207113/1000000)⟩⟩, .regular ⟨.polynomial 29,[171, 174, 6, 166, 179, 34, 146],⟨areaIndex (5,7,9),true,(25247/250000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 171, 13],⟨areaIndex (1,2,3),true,(410637/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 4, 163],⟨areaIndex (1,2,4),true,(67903/125000)⟩⟩,
   .regular ⟨.polynomial 42,[173, 33, 32],⟨areaIndex (1,3,4),false,(22179/25000)⟩⟩, .regular ⟨.polynomial 31,[15, 4, 157],⟨areaIndex (1,3,4),true,(288759/500000)⟩⟩,
   .regular ⟨.polynomial 32,[175, 8, 33],⟨areaIndex (1,3,5),false,(909339/1000000)⟩⟩, .regular ⟨.polynomial 32,[177, 176, 34],⟨areaIndex (1,5,7),true,(264467/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(264467/1000000)⟩, ⟨areaIndex (1,3,5),false,(909339/1000000)⟩, ⟨areaIndex (1,3,4),true,(288759/500000)⟩,
   ⟨areaIndex (1,3,4),false,(22179/25000)⟩, ⟨areaIndex (1,2,4),true,(67903/125000)⟩, ⟨areaIndex (1,2,3),true,(410637/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(25247/250000)⟩, ⟨areaIndex (1,4,8),true,(207113/1000000)⟩, ⟨areaIndex (2,5,9),false,(846247/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(150973/500000)⟩, ⟨areaIndex (1,5,7),false,(113549/200000)⟩, ⟨areaIndex (3,5,7),true,(262773/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[17, 167, 160],⟨areaIndex (2,3,4),true,(215383/500000)⟩⟩, .regular ⟨.polynomial 9,[169, 167, 13],⟨areaIndex (2,4,5),true,(49467/125000)⟩⟩,
   .regular ⟨.polynomial 43,[168, 165, 8],⟨areaIndex (2,5,9),true,(71747/250000)⟩⟩, .regular ⟨.polynomial 38,[163, 161, 18],⟨areaIndex (3,4,5),true,(144769/500000)⟩⟩,
   .regular ⟨.polynomial 11,[164, 20, 159],⟨areaIndex (3,4,7),true,(64273/200000)⟩⟩, .support 44 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [17, 42] ⟨areaIndex (1,4,5),true,(106171/1000000)⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (1,2,5),true,(410637/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(355231/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7],⟨areaIndex (2,4,5),false,(284617/500000)⟩⟩, .regular ⟨.polynomial 14,[7],⟨areaIndex (2,3,4),false,(75533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[50, 174, 41, 30, 34, 180, 167],⟨areaIndex (3,7,9),true,(24857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[1, 171, 178, 28, 162, 161],⟨areaIndex (1,2,8),false,(643867/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(643867/1000000)⟩, ⟨areaIndex (3,7,9),true,(24857/200000)⟩, ⟨areaIndex (2,3,4),false,(75533/125000)⟩,
   ⟨areaIndex (2,4,5),false,(284617/500000)⟩, ⟨areaIndex (2,3,5),false,(355231/500000)⟩, ⟨areaIndex (1,2,5),true,(410637/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(106171/1000000)⟩, ⟨areaIndex (3,4,7),true,(64273/200000)⟩, ⟨areaIndex (3,4,5),true,(144769/500000)⟩,
   ⟨areaIndex (2,5,9),true,(71747/250000)⟩, ⟨areaIndex (2,4,5),true,(49467/125000)⟩, ⟨areaIndex (2,3,4),true,(215383/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 172, 179, 29, 10, 8],⟨areaIndex (4,5,8),true,(105467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[4, 25, 179, 181, 17, 6],⟨areaIndex (1,2,7),true,(155839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[5, 26, 180, 182, 164, 8],⟨areaIndex (1,4,7),false,(505013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 27, 181, 183, 14, 186],⟨areaIndex (2,3,7),true,(84697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 28, 182, 184, 6, 160],⟨areaIndex (3,4,7),false,(471179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 29, 183, 185, 9, 13],⟨areaIndex (3,5,7),false,(107753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[26, 24, 181, 184, 206, 204, 45],⟨areaIndex (0,1,7),true,(2317/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[163, 6, 177, 179, 21, 197],⟨areaIndex (1,3,8),true,(55883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[164, 7, 178, 180, 197, 29, 20],⟨areaIndex (1,7,8),true,(91403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[165, 8, 179, 181, 20, 192],⟨areaIndex (2,3,8),true,(244771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[166, 9, 180, 182, 17, 33],⟨areaIndex (3,7,8),true,(137901/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 204, 196],⟨areaIndex (0,1,9),true,(6037/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(6037/20000)⟩, ⟨areaIndex (3,7,8),true,(137901/1000000)⟩, ⟨areaIndex (2,3,8),true,(244771/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(91403/500000)⟩, ⟨areaIndex (1,3,8),true,(55883/200000)⟩, ⟨areaIndex (0,1,7),true,(2317/20000)⟩,
   ⟨areaIndex (3,5,7),false,(107753/250000)⟩, ⟨areaIndex (3,4,7),false,(471179/1000000)⟩, ⟨areaIndex (2,3,7),true,(84697/500000)⟩,
   ⟨areaIndex (1,4,7),false,(505013/1000000)⟩, ⟨areaIndex (1,2,7),true,(155839/1000000)⟩, ⟨areaIndex (4,5,8),true,(105467/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[10, 33, 192],⟨areaIndex (1,2,4),true,(110157/200000)⟩⟩, .regular ⟨.polynomial 34,[5, 32, 185],⟨areaIndex (1,3,4),true,(72441/125000)⟩⟩,
   .regular ⟨.polynomial 17,[203, 199, 15],⟨areaIndex (1,3,9),true,(62057/200000)⟩⟩, .regular ⟨.polynomial 18,[5, 194, 187],⟨areaIndex (2,3,4),true,(430771/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[188, 186, 15],⟨areaIndex (3,4,5),true,(291467/1000000)⟩⟩, .regular ⟨.polynomial 20,[189, 6, 184],⟨areaIndex (3,4,7),true,(323901/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 196, 23, 198, 21],⟨areaIndex (1,2,7),true,(78537/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 189, 209, 191, 175],⟨areaIndex (1,3,8),true,(27989/100000)⟩⟩,
   .regular ⟨.polynomial 45,[210, 191, 5, 3, 35],⟨areaIndex (3,5,9),true,(165473/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 191, 204, 193, 177],⟨areaIndex (2,3,8),true,(61193/250000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 192, 194, 45, 178],⟨areaIndex (3,7,8),true,(277/2000)⟩⟩, .regular ⟨.polynomial 36,[33, 195, 202, 6, 25],⟨areaIndex (4,5,8),true,(26441/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(26441/250000)⟩, ⟨areaIndex (3,7,8),true,(277/2000)⟩, ⟨areaIndex (2,3,8),true,(61193/250000)⟩,
   ⟨areaIndex (3,5,9),true,(165473/1000000)⟩, ⟨areaIndex (1,3,8),true,(27989/100000)⟩, ⟨areaIndex (1,2,7),true,(78537/500000)⟩,
   ⟨areaIndex (3,4,7),true,(323901/1000000)⟩, ⟨areaIndex (3,4,5),true,(291467/1000000)⟩, ⟨areaIndex (2,3,4),true,(430771/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(62057/200000)⟩, ⟨areaIndex (1,3,4),true,(72441/125000)⟩, ⟨areaIndex (1,2,4),true,(110157/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[222, 207, 49, 29, 37],⟨areaIndex (0,2,5),true,(68297/500000)⟩⟩, .regular ⟨.polynomial 23,[0, 8, 219, 208, 28],⟨areaIndex (0,3,5),true,(168957/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 215, 204, 12, 206, 216, 189],⟨areaIndex (4,5,7),true,(105953/500000)⟩⟩, .regular ⟨.polynomial 25,[217, 207, 39, 11, 216, 37, 189],⟨areaIndex (3,5,7),true,(266911/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 190, 218, 208, 217, 38, 12],⟨areaIndex (1,5,7),false,(560037/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 207, 11, 34, 218, 39, 33],⟨areaIndex (1,4,7),true,(39359/125000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 210, 39, 12, 212, 3, 34],⟨areaIndex (4,7,9),true,(180237/1000000)⟩⟩, .regular ⟨.polynomial 28,[221, 198, 43, 203, 220, 7, 25],⟨areaIndex (1,4,8),true,(42131/200000)⟩⟩,
   .regular ⟨.polynomial 29,[222, 225, 6, 217, 230, 33, 197],⟨areaIndex (5,7,9),true,(317/3125)⟩⟩, .regular ⟨.polynomial 7,[14, 222, 29],⟨areaIndex (1,2,3),true,(104867/250000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 4, 214],⟨areaIndex (1,2,4),true,(282473/500000)⟩⟩, .regular ⟨.polynomial 42,[224, 32, 30],⟨areaIndex (1,3,4),false,(110399/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(110399/125000)⟩, ⟨areaIndex (1,2,4),true,(282473/500000)⟩, ⟨areaIndex (1,2,3),true,(104867/250000)⟩,
   ⟨areaIndex (5,7,9),true,(317/3125)⟩, ⟨areaIndex (1,4,8),true,(42131/200000)⟩, ⟨areaIndex (4,7,9),true,(180237/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(39359/125000)⟩, ⟨areaIndex (1,5,7),false,(560037/1000000)⟩, ⟨areaIndex (3,5,7),true,(266911/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(105953/500000)⟩, ⟨areaIndex (0,3,5),true,(168957/1000000)⟩, ⟨areaIndex (0,2,5),true,(68297/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[16, 4, 208],⟨areaIndex (1,3,4),true,(116709/200000)⟩⟩, .regular ⟨.polynomial 32,[226, 8, 31],⟨areaIndex (1,3,5),false,(898049/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[228, 227, 32],⟨areaIndex (1,5,7),true,(268049/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 218, 211],⟨areaIndex (2,3,4),true,(107693/250000)⟩⟩,
   .regular ⟨.polynomial 9,[220, 218, 13],⟨areaIndex (2,4,5),true,(198953/500000)⟩⟩, .regular ⟨.polynomial 43,[219, 216, 8],⟨areaIndex (2,5,9),true,(3593/12500)⟩⟩,
   .regular ⟨.polynomial 38,[214, 212, 18],⟨areaIndex (3,4,5),true,(72941/250000)⟩⟩, .regular ⟨.polynomial 11,[215, 20, 210],⟨areaIndex (3,4,7),true,(649/2000)⟩⟩,
   .support 44 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [17, 41] ⟨areaIndex (1,4,5),true,(3353/31250)⟩, .regular ⟨.polynomial 12,[11],⟨areaIndex (1,2,5),true,(104867/250000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(177059/250000)⟩⟩, .regular ⟨.polynomial 14,[7],⟨areaIndex (2,4,5),false,(142307/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(142307/250000)⟩, ⟨areaIndex (2,3,5),false,(177059/250000)⟩, ⟨areaIndex (1,2,5),true,(104867/250000)⟩,
   ⟨areaIndex (1,4,5),true,(3353/31250)⟩, ⟨areaIndex (3,4,7),true,(649/2000)⟩, ⟨areaIndex (3,4,5),true,(72941/250000)⟩,
   ⟨areaIndex (2,5,9),true,(3593/12500)⟩, ⟨areaIndex (2,4,5),true,(198953/500000)⟩, ⟨areaIndex (2,3,4),true,(107693/250000)⟩,
   ⟨areaIndex (1,5,7),true,(268049/1000000)⟩, ⟨areaIndex (1,3,5),false,(898049/1000000)⟩, ⟨areaIndex (1,3,4),true,(116709/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[7],⟨areaIndex (2,3,4),false,(301047/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[49, 225, 40, 30, 34, 231, 218],⟨areaIndex (3,7,9),true,(3887/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[209, 19, 235, 20, 249, 38],⟨areaIndex (0,1,7),true,(29317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 223, 230, 29, 214, 213],⟨areaIndex (1,2,8),false,(643391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 224, 231, 30, 11, 9],⟨areaIndex (4,5,8),true,(106527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 26, 231, 233, 18, 7],⟨areaIndex (1,2,7),true,(2513/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[6, 27, 232, 234, 216, 9],⟨areaIndex (1,4,7),false,(504827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 28, 233, 235, 15, 238],⟨areaIndex (2,3,7),true,(42349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 29, 234, 236, 7, 212],⟨areaIndex (3,4,7),false,(469717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 30, 235, 237, 10, 14],⟨areaIndex (3,5,7),false,(214573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[214, 5, 228, 230, 21, 248],⟨areaIndex (1,3,8),true,(140419/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[215, 6, 229, 231, 248, 29, 20],⟨areaIndex (1,7,8),true,(186703/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(186703/1000000)⟩, ⟨areaIndex (1,3,8),true,(140419/500000)⟩, ⟨areaIndex (3,5,7),false,(214573/500000)⟩,
   ⟨areaIndex (3,4,7),false,(469717/1000000)⟩, ⟨areaIndex (2,3,7),true,(42349/250000)⟩, ⟨areaIndex (1,4,7),false,(504827/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2513/15625)⟩, ⟨areaIndex (4,5,8),true,(106527/1000000)⟩, ⟨areaIndex (1,2,8),false,(643391/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29317/250000)⟩, ⟨areaIndex (3,7,9),true,(3887/31250)⟩, ⟨areaIndex (2,3,4),false,(301047/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[216, 7, 230, 232, 16, 32],⟨areaIndex (3,7,8),true,(69809/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 254, 246],⟨areaIndex (0,1,9),true,(75817/250000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 32, 242],⟨areaIndex (1,2,4),true,(8886/15625)⟩⟩, .regular ⟨.polynomial 34,[4, 31, 235],⟨areaIndex (1,3,4),true,(584493/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[253, 249, 14],⟨areaIndex (1,3,9),true,(19399/62500)⟩⟩, .regular ⟨.polynomial 35,[237, 235, 12],⟨areaIndex (3,4,5),true,(292527/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[238, 5, 233],⟨areaIndex (3,4,7),true,(162809/500000)⟩⟩, .regular ⟨.polynomial 48,[266, 252, 5, 37, 226],⟨areaIndex (0,1,7),true,(117767/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 246, 22, 248, 20],⟨areaIndex (1,2,7),true,(80723/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 239, 259, 241, 225],⟨areaIndex (1,3,8),true,(140531/500000)⟩⟩,
   .regular ⟨.polynomial 45,[260, 241, 5, 4, 34],⟨areaIndex (3,5,9),true,(83311/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 241, 243, 43, 227],⟨areaIndex (3,7,8),true,(69941/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(69941/500000)⟩, ⟨areaIndex (3,5,9),true,(83311/500000)⟩, ⟨areaIndex (1,3,8),true,(140531/500000)⟩,
   ⟨areaIndex (1,2,7),true,(80723/500000)⟩, ⟨areaIndex (0,1,7),true,(117767/1000000)⟩, ⟨areaIndex (3,4,7),true,(162809/500000)⟩,
   ⟨areaIndex (3,4,5),true,(292527/1000000)⟩, ⟨areaIndex (1,3,9),true,(19399/62500)⟩, ⟨areaIndex (1,3,4),true,(584493/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(8886/15625)⟩, ⟨areaIndex (0,1,9),true,(75817/250000)⟩, ⟨areaIndex (3,7,8),true,(69809/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[31, 244, 251, 6, 23],⟨areaIndex (4,5,8),true,(26661/250000)⟩⟩, .regular ⟨.polynomial 46,[271, 256, 47, 27, 35],⟨areaIndex (0,2,5),true,(1771/12500)⟩⟩,
   .regular ⟨.polynomial 23,[0, 8, 268, 257, 26],⟨areaIndex (0,3,5),true,(171827/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 264, 253, 11, 255, 265, 238],⟨areaIndex (4,5,7),true,(106431/500000)⟩⟩,
   .regular ⟨.polynomial 25,[266, 256, 37, 36, 265, 35, 238],⟨areaIndex (3,5,7),true,(6729/25000)⟩⟩, .regular ⟨.polynomial 25,[19, 239, 267, 257, 266, 36, 37],⟨areaIndex (1,5,7),false,(278103/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 256, 11, 32, 267, 37, 31],⟨areaIndex (1,4,7),true,(64371/200000)⟩⟩, .regular ⟨.polynomial 47,[8, 259, 37, 12, 261, 3, 32],⟨areaIndex (4,7,9),true,(5687/31250)⟩⟩,
   .regular ⟨.polynomial 28,[270, 247, 41, 252, 269, 7, 22],⟨areaIndex (1,4,8),true,(106269/500000)⟩⟩, .regular ⟨.polynomial 29,[271, 274, 6, 266, 279, 31, 246],⟨areaIndex (5,7,9),true,(4071/40000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 275, 267],⟨areaIndex (0,1,9),true,(303767/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 272, 27],⟨areaIndex (1,2,3),true,(211921/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(211921/500000)⟩, ⟨areaIndex (0,1,9),true,(303767/1000000)⟩, ⟨areaIndex (5,7,9),true,(4071/40000)⟩,
   ⟨areaIndex (1,4,8),true,(106269/500000)⟩, ⟨areaIndex (4,7,9),true,(5687/31250)⟩, ⟨areaIndex (1,4,7),true,(64371/200000)⟩,
   ⟨areaIndex (1,5,7),false,(278103/500000)⟩, ⟨areaIndex (3,5,7),true,(6729/25000)⟩, ⟨areaIndex (4,5,7),true,(106431/500000)⟩,
   ⟨areaIndex (0,3,5),true,(171827/1000000)⟩, ⟨areaIndex (0,2,5),true,(1771/12500)⟩, ⟨areaIndex (4,5,8),true,(26661/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[15, 5, 264],⟨areaIndex (1,2,4),true,(576301/1000000)⟩⟩, .regular ⟨.polynomial 42,[274, 30, 28],⟨areaIndex (1,3,4),false,(110193/125000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 5, 258],⟨areaIndex (1,3,4),true,(2933/5000)⟩⟩, .regular ⟨.polynomial 32,[276, 9, 29],⟨areaIndex (1,3,5),false,(13943/15625)⟩⟩,
   .regular ⟨.polynomial 32,[278, 277, 30],⟨areaIndex (1,5,7),true,(53983/200000)⟩⟩, .regular ⟨.polynomial 9,[269, 267, 13],⟨areaIndex (2,4,5),true,(199431/500000)⟩⟩,
   .regular ⟨.polynomial 43,[268, 265, 8],⟨areaIndex (2,5,9),true,(11511/40000)⟩⟩, .regular ⟨.polynomial 38,[263, 261, 18],⟨areaIndex (3,4,5),true,(73161/250000)⟩⟩,
   .regular ⟨.polynomial 11,[264, 20, 259],⟨areaIndex (3,4,7),true,(162941/500000)⟩⟩, .support 44 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [17, 38] ⟨areaIndex (1,4,5),true,(107819/1000000)⟩,
   .regular ⟨.polynomial 12,[10],⟨areaIndex (1,2,5),true,(211921/500000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,5),false,(176839/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(176839/250000)⟩, ⟨areaIndex (1,2,5),true,(211921/500000)⟩, ⟨areaIndex (1,4,5),true,(107819/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(162941/500000)⟩, ⟨areaIndex (3,4,5),true,(73161/250000)⟩, ⟨areaIndex (2,5,9),true,(11511/40000)⟩,
   ⟨areaIndex (2,4,5),true,(199431/500000)⟩, ⟨areaIndex (1,5,7),true,(53983/200000)⟩, ⟨areaIndex (1,3,5),false,(13943/15625)⟩,
   ⟨areaIndex (1,3,4),true,(2933/5000)⟩, ⟨areaIndex (1,3,4),false,(110193/125000)⟩, ⟨areaIndex (1,2,4),true,(576301/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[6],⟨areaIndex (2,3,4),false,(300569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[45, 273, 37, 28, 32, 279, 266],⟨areaIndex (3,7,9),true,(62211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[257, 18, 283, 19, 297, 15],⟨areaIndex (0,1,7),true,(24063/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 271, 278, 77, 262, 261],⟨areaIndex (1,2,8),false,(643181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 272, 279, 78, 10, 8],⟨areaIndex (4,5,8),true,(5349/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[53, 25, 279, 281, 16, 6],⟨areaIndex (1,2,7),true,(81701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[54, 26, 280, 282, 264, 8],⟨areaIndex (1,4,7),false,(504741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[55, 27, 281, 283, 6, 259],⟨areaIndex (3,4,7),false,(469073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[56, 28, 282, 284, 8, 12],⟨areaIndex (3,5,7),false,(42841/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[261, 4, 275, 277, 18, 295],⟨areaIndex (1,3,8),true,(7039/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[262, 5, 276, 278, 295, 27, 17],⟨areaIndex (1,7,8),true,(188793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[263, 6, 277, 279, 14, 30],⟨areaIndex (3,7,8),true,(5619/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(5619/40000)⟩, ⟨areaIndex (1,7,8),true,(188793/1000000)⟩, ⟨areaIndex (1,3,8),true,(7039/25000)⟩,
   ⟨areaIndex (3,5,7),false,(42841/100000)⟩, ⟨areaIndex (3,4,7),false,(469073/1000000)⟩, ⟨areaIndex (1,4,7),false,(504741/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(81701/500000)⟩, ⟨areaIndex (4,5,8),true,(5349/50000)⟩, ⟨areaIndex (1,2,8),false,(643181/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24063/200000)⟩, ⟨areaIndex (3,7,9),true,(62211/500000)⟩, ⟨areaIndex (2,3,4),false,(300569/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[9, 301, 293],⟨areaIndex (0,1,9),true,(61263/200000)⟩⟩, .regular ⟨.polynomial 39,[7, 30, 289],⟨areaIndex (1,2,4),true,(578257/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 29, 282],⟨areaIndex (1,3,4),true,(293549/500000)⟩⟩, .regular ⟨.polynomial 17,[300, 296, 13],⟨areaIndex (1,3,9),true,(155211/500000)⟩⟩,
   .regular ⟨.polynomial 35,[284, 282, 11],⟨areaIndex (3,4,5),true,(14649/50000)⟩⟩, .regular ⟨.polynomial 20,[285, 5, 280],⟨areaIndex (3,4,7),true,(13059/40000)⟩⟩,
   .regular ⟨.polynomial 48,[313, 299, 5, 35, 273],⟨areaIndex (0,1,7),true,(7577/62500)⟩⟩, .regular ⟨.polynomial 40,[5, 293, 20, 295, 67],⟨areaIndex (1,2,7),true,(81861/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 286, 306, 288, 272],⟨areaIndex (1,3,8),true,(281677/1000000)⟩⟩, .regular ⟨.polynomial 45,[307, 288, 5, 4, 31],⟨areaIndex (3,5,9),true,(33421/200000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 288, 290, 41, 274],⟨areaIndex (3,7,8),true,(28123/200000)⟩⟩, .regular ⟨.polynomial 50,[318, 29, 313, 9, 283],⟨areaIndex (1,4,5),true,(54411/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(54411/500000)⟩, ⟨areaIndex (3,7,8),true,(28123/200000)⟩, ⟨areaIndex (3,5,9),true,(33421/200000)⟩,
   ⟨areaIndex (1,3,8),true,(281677/1000000)⟩, ⟨areaIndex (1,2,7),true,(81861/500000)⟩, ⟨areaIndex (0,1,7),true,(7577/62500)⟩,
   ⟨areaIndex (3,4,7),true,(13059/40000)⟩, ⟨areaIndex (3,4,5),true,(14649/50000)⟩, ⟨areaIndex (1,3,9),true,(155211/500000)⟩,
   ⟨areaIndex (1,3,4),true,(293549/500000)⟩, ⟨areaIndex (1,2,4),true,(578257/1000000)⟩, ⟨areaIndex (0,1,9),true,(61263/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[30, 292, 299, 7, 23],⟨areaIndex (4,5,8),true,(13379/125000)⟩⟩, .regular ⟨.polynomial 46,[319, 304, 46, 26, 33],⟨areaIndex (0,2,5),true,(18097/125000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 9, 316, 305, 74],⟨areaIndex (0,3,5),true,(173533/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 312, 301, 12, 303, 313, 286],⟨areaIndex (4,5,7),true,(213339/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[314, 304, 35, 84, 313, 34, 286],⟨areaIndex (3,5,7),true,(270311/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 287, 315, 305, 314, 35, 85],⟨areaIndex (1,5,7),false,(277337/500000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 304, 12, 31, 315, 36, 30],⟨areaIndex (1,4,7),true,(1301/4000)⟩⟩, .regular ⟨.polynomial 47,[9, 307, 36, 13, 309, 3, 31],⟨areaIndex (4,7,9),true,(182839/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[318, 295, 39, 300, 317, 7, 23],⟨areaIndex (1,4,8),true,(213393/1000000)⟩⟩, .regular ⟨.polynomial 29,[319, 322, 6, 314, 327, 31, 294],⟨areaIndex (5,7,9),true,(25493/250000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 323, 315],⟨areaIndex (0,1,9),true,(9601/31250)⟩⟩, .regular ⟨.polynomial 7,[15, 320, 75],⟨areaIndex (1,2,3),true,(213059/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(213059/500000)⟩, ⟨areaIndex (0,1,9),true,(9601/31250)⟩, ⟨areaIndex (5,7,9),true,(25493/250000)⟩,
   ⟨areaIndex (1,4,8),true,(213393/1000000)⟩, ⟨areaIndex (4,7,9),true,(182839/1000000)⟩, ⟨areaIndex (1,4,7),true,(1301/4000)⟩,
   ⟨areaIndex (1,5,7),false,(277337/500000)⟩, ⟨areaIndex (3,5,7),true,(270311/1000000)⟩, ⟨areaIndex (4,5,7),true,(213339/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(173533/1000000)⟩, ⟨areaIndex (0,2,5),true,(18097/125000)⟩, ⟨areaIndex (4,5,8),true,(13379/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[16, 5, 312],⟨areaIndex (1,2,4),true,(145493/250000)⟩⟩, .regular ⟨.polynomial 42,[322, 30, 29],⟨areaIndex (1,3,4),false,(440407/500000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 5, 306],⟨areaIndex (1,3,4),true,(58807/100000)⟩⟩, .regular ⟨.polynomial 32,[324, 9, 30],⟨areaIndex (1,3,5),false,(222521/250000)⟩⟩,
   .regular ⟨.polynomial 32,[326, 325, 31],⟨areaIndex (1,5,7),true,(270651/1000000)⟩⟩, .regular ⟨.polynomial 9,[317, 315, 13],⟨areaIndex (2,4,5),true,(399339/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[316, 313, 8],⟨areaIndex (2,5,9),true,(71993/250000)⟩⟩, .regular ⟨.polynomial 38,[311, 309, 18],⟨areaIndex (3,4,5),true,(36629/125000)⟩⟩,
   .regular ⟨.polynomial 11,[312, 21, 307],⟨areaIndex (3,4,7),true,(65323/200000)⟩⟩, .regular ⟨.polynomial 12,[9],⟨areaIndex (1,2,5),true,(213059/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(88371/125000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (2,3,4),false,(600661/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(600661/1000000)⟩, ⟨areaIndex (2,3,5),false,(88371/125000)⟩, ⟨areaIndex (1,2,5),true,(213059/500000)⟩,
   ⟨areaIndex (3,4,7),true,(65323/200000)⟩, ⟨areaIndex (3,4,5),true,(36629/125000)⟩, ⟨areaIndex (2,5,9),true,(71993/250000)⟩,
   ⟨areaIndex (2,4,5),true,(399339/1000000)⟩, ⟨areaIndex (1,5,7),true,(270651/1000000)⟩, ⟨areaIndex (1,3,5),false,(222521/250000)⟩,
   ⟨areaIndex (1,3,4),true,(58807/100000)⟩, ⟨areaIndex (1,3,4),false,(440407/500000)⟩, ⟨areaIndex (1,2,4),true,(145493/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 320, 37, 28, 32, 326, 313],⟨areaIndex (3,7,9),true,(124437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[304, 17, 330, 18, 344, 14],⟨areaIndex (0,1,7),true,(15341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 318, 325, 124, 309, 308],⟨areaIndex (1,2,8),false,(25723/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 319, 326, 125, 9, 7],⟨areaIndex (4,5,8),true,(107199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[100, 24, 326, 328, 15, 6],⟨areaIndex (1,2,7),true,(1647/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[101, 25, 327, 329, 311, 29],⟨areaIndex (1,4,7),false,(504577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[102, 26, 328, 330, 6, 306],⟨areaIndex (3,4,7),false,(29297/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[103, 27, 329, 331, 8, 11],⟨areaIndex (3,5,7),false,(85617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[308, 4, 322, 324, 17, 342],⟨areaIndex (1,3,8),true,(281907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[309, 5, 323, 325, 342, 26, 16],⟨areaIndex (1,7,8),true,(23721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[310, 6, 324, 326, 13, 29],⟨areaIndex (3,7,8),true,(3523/25000)⟩⟩, .regular ⟨.polynomial 15,[9, 348, 340],⟨areaIndex (0,1,9),true,(38591/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(38591/125000)⟩, ⟨areaIndex (3,7,8),true,(3523/25000)⟩, ⟨areaIndex (1,7,8),true,(23721/125000)⟩,
   ⟨areaIndex (1,3,8),true,(281907/1000000)⟩, ⟨areaIndex (3,5,7),false,(85617/200000)⟩, ⟨areaIndex (3,4,7),false,(29297/62500)⟩,
   ⟨areaIndex (1,4,7),false,(504577/1000000)⟩, ⟨areaIndex (1,2,7),true,(1647/10000)⟩, ⟨areaIndex (4,5,8),true,(107199/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(25723/40000)⟩, ⟨areaIndex (0,1,7),true,(15341/125000)⟩, ⟨areaIndex (3,7,9),true,(124437/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[7, 29, 336],⟨areaIndex (1,2,4),true,(11659/20000)⟩⟩, .regular ⟨.polynomial 34,[4, 28, 329],⟨areaIndex (1,3,4),true,(5883/10000)⟩⟩,
   .regular ⟨.polynomial 17,[347, 343, 13],⟨areaIndex (1,3,9),true,(310437/1000000)⟩⟩, .regular ⟨.polynomial 35,[331, 329, 11],⟨areaIndex (3,4,5),true,(293199/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[332, 5, 327],⟨areaIndex (3,4,7),true,(8173/25000)⟩⟩, .regular ⟨.polynomial 48,[360, 346, 5, 34, 320],⟨areaIndex (0,1,7),true,(15409/125000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 340, 20, 342, 114],⟨areaIndex (1,2,7),true,(8243/50000)⟩⟩, .regular ⟨.polynomial 2,[5, 333, 353, 335, 319],⟨areaIndex (1,3,8),true,(281961/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[354, 335, 5, 4, 30],⟨areaIndex (3,5,9),true,(83663/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 335, 337, 40, 321],⟨areaIndex (3,7,8),true,(2203/15625)⟩⟩,
   .regular ⟨.polynomial 50,[365, 28, 360, 9, 330],⟨areaIndex (1,4,5),true,(7/64)⟩⟩, .regular ⟨.polynomial 36,[29, 339, 346, 7, 23],⟨areaIndex (4,5,8),true,(4289/40000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(4289/40000)⟩, ⟨areaIndex (1,4,5),true,(7/64)⟩, ⟨areaIndex (3,7,8),true,(2203/15625)⟩,
   ⟨areaIndex (3,5,9),true,(83663/500000)⟩, ⟨areaIndex (1,3,8),true,(281961/1000000)⟩, ⟨areaIndex (1,2,7),true,(8243/50000)⟩,
   ⟨areaIndex (0,1,7),true,(15409/125000)⟩, ⟨areaIndex (3,4,7),true,(8173/25000)⟩, ⟨areaIndex (3,4,5),true,(293199/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(310437/1000000)⟩, ⟨areaIndex (1,3,4),true,(5883/10000)⟩, ⟨areaIndex (1,2,4),true,(11659/20000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 46,[366, 351, 45, 26, 32],⟨areaIndex (0,2,5),true,(146401/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 9, 363, 352, 121],⟨areaIndex (0,3,5),true,(87213/500000)⟩⟩,
   .regular ⟨.polynomial 5,[32, 359, 348, 12, 350, 360, 333],⟨areaIndex (4,5,7),true,(53391/250000)⟩⟩, .regular ⟨.polynomial 25,[361, 351, 34, 131, 360, 33, 333],⟨areaIndex (3,5,7),true,(270777/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 334, 362, 352, 361, 34, 132],⟨areaIndex (1,5,7),false,(276993/500000)⟩⟩, .regular ⟨.polynomial 26,[15, 351, 12, 31, 362, 35, 30],⟨areaIndex (1,4,7),true,(326969/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 354, 35, 13, 356, 3, 31],⟨areaIndex (4,7,9),true,(18327/100000)⟩⟩, .regular ⟨.polynomial 28,[365, 342, 38, 347, 364, 7, 23],⟨areaIndex (1,4,8),true,(53439/250000)⟩⟩,
   .regular ⟨.polynomial 29,[366, 369, 6, 361, 374, 31, 341],⟨areaIndex (5,7,9),true,(51037/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 370, 362],⟨areaIndex (0,1,9),true,(38659/125000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 367, 122],⟨areaIndex (1,2,3),true,(53407/125000)⟩⟩, .regular ⟨.polynomial 30,[16, 5, 359],⟨areaIndex (1,2,4),true,(584829/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(584829/1000000)⟩, ⟨areaIndex (1,2,3),true,(53407/125000)⟩, ⟨areaIndex (0,1,9),true,(38659/125000)⟩,
   ⟨areaIndex (5,7,9),true,(51037/500000)⟩, ⟨areaIndex (1,4,8),true,(53439/250000)⟩, ⟨areaIndex (4,7,9),true,(18327/100000)⟩,
   ⟨areaIndex (1,4,7),true,(326969/1000000)⟩, ⟨areaIndex (1,5,7),false,(276993/500000)⟩, ⟨areaIndex (3,5,7),true,(270777/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(53391/250000)⟩, ⟨areaIndex (0,3,5),true,(87213/500000)⟩, ⟨areaIndex (0,2,5),true,(146401/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[369, 30, 29],⟨areaIndex (1,3,4),false,(880329/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 5, 353],⟨areaIndex (1,3,4),true,(588717/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[371, 9, 30],⟨areaIndex (1,3,5),false,(889071/1000000)⟩⟩, .regular ⟨.polynomial 32,[373, 372, 31],⟨areaIndex (1,5,7),true,(4234/15625)⟩⟩,
   .regular ⟨.polynomial 9,[364, 362, 13],⟨areaIndex (2,4,5),true,(99891/250000)⟩⟩, .regular ⟨.polynomial 43,[363, 360, 8],⟨areaIndex (2,5,9),true,(144037/500000)⟩⟩,
   .regular ⟨.polynomial 38,[358, 356, 18],⟨areaIndex (3,4,5),true,(11729/40000)⟩⟩, .regular ⟨.polynomial 11,[359, 21, 354],⟨areaIndex (3,4,7),true,(20437/62500)⟩⟩,
   .regular ⟨.polynomial 12,[9],⟨areaIndex (1,2,5),true,(53407/125000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(28271/40000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (2,3,4),false,(150109/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 367, 37, 28, 32, 373, 360],⟨areaIndex (3,7,9),true,(24889/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(24889/200000)⟩, ⟨areaIndex (2,3,4),false,(150109/250000)⟩, ⟨areaIndex (2,3,5),false,(28271/40000)⟩,
   ⟨areaIndex (1,2,5),true,(53407/125000)⟩, ⟨areaIndex (3,4,7),true,(20437/62500)⟩, ⟨areaIndex (3,4,5),true,(11729/40000)⟩,
   ⟨areaIndex (2,5,9),true,(144037/500000)⟩, ⟨areaIndex (2,4,5),true,(99891/250000)⟩, ⟨areaIndex (1,5,7),true,(4234/15625)⟩,
   ⟨areaIndex (1,3,5),false,(889071/1000000)⟩, ⟨areaIndex (1,3,4),true,(588717/1000000)⟩, ⟨areaIndex (1,3,4),false,(880329/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[351, 17, 377, 18, 391, 14],⟨areaIndex (0,1,7),true,(24813/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 365, 372, 171, 356, 355],⟨areaIndex (1,2,8),false,(321513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 366, 373, 172, 9, 7],⟨areaIndex (4,5,8),true,(13413/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[147, 24, 373, 375, 15, 6],⟨areaIndex (1,2,7),true,(165353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[148, 25, 374, 376, 358, 29],⟨areaIndex (1,4,7),false,(504487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[149, 26, 375, 377, 6, 353],⟨areaIndex (3,4,7),false,(2343/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[150, 27, 376, 378, 8, 11],⟨areaIndex (3,5,7),false,(106981/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[355, 4, 369, 371, 17, 389],⟨areaIndex (1,3,8),true,(282059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[356, 5, 370, 372, 389, 26, 16],⟨areaIndex (1,7,8),true,(761/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[357, 6, 371, 373, 13, 29],⟨areaIndex (3,7,8),true,(141119/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 395, 387],⟨areaIndex (0,1,9),true,(62013/200000)⟩⟩, .regular ⟨.polynomial 39,[7, 29, 383],⟨areaIndex (1,2,4),true,(292661/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(292661/500000)⟩, ⟨areaIndex (0,1,9),true,(62013/200000)⟩, ⟨areaIndex (3,7,8),true,(141119/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(761/4000)⟩, ⟨areaIndex (1,3,8),true,(282059/1000000)⟩, ⟨areaIndex (3,5,7),false,(106981/250000)⟩,
   ⟨areaIndex (3,4,7),false,(2343/5000)⟩, ⟨areaIndex (1,4,7),false,(504487/1000000)⟩, ⟨areaIndex (1,2,7),true,(165353/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(13413/125000)⟩, ⟨areaIndex (1,2,8),false,(321513/500000)⟩, ⟨areaIndex (0,1,7),true,(24813/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 34,[4, 28, 376],⟨areaIndex (1,3,4),true,(117763/200000)⟩⟩, .regular ⟨.polynomial 17,[394, 390, 13],⟨areaIndex (1,3,9),true,(62089/200000)⟩⟩,
   .regular ⟨.polynomial 35,[378, 376, 11],⟨areaIndex (3,4,5),true,(36663/125000)⟩⟩, .regular ⟨.polynomial 20,[379, 5, 374],⟨areaIndex (3,4,7),true,(327119/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[407, 393, 5, 34, 367],⟨areaIndex (0,1,7),true,(62177/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 387, 20, 389, 161],⟨areaIndex (1,2,7),true,(82717/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 380, 400, 382, 366],⟨areaIndex (1,3,8),true,(141041/500000)⟩⟩, .regular ⟨.polynomial 45,[401, 382, 5, 4, 30],⟨areaIndex (3,5,9),true,(83729/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 382, 384, 40, 368],⟨areaIndex (3,7,8),true,(141149/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 385, 392, 6, 22],⟨areaIndex (4,5,8),true,(26829/250000)⟩⟩,
   .regular ⟨.polynomial 46,[412, 397, 44, 25, 31],⟨areaIndex (0,2,5),true,(147219/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 8, 409, 398, 167],⟨areaIndex (0,3,5),true,(87437/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(87437/500000)⟩, ⟨areaIndex (0,2,5),true,(147219/1000000)⟩, ⟨areaIndex (4,5,8),true,(26829/250000)⟩,
   ⟨areaIndex (3,7,8),true,(141149/1000000)⟩, ⟨areaIndex (3,5,9),true,(83729/500000)⟩, ⟨areaIndex (1,3,8),true,(141041/500000)⟩,
   ⟨areaIndex (1,2,7),true,(82717/500000)⟩, ⟨areaIndex (0,1,7),true,(62177/500000)⟩, ⟨areaIndex (3,4,7),true,(327119/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(36663/125000)⟩, ⟨areaIndex (1,3,9),true,(62089/200000)⟩, ⟨areaIndex (1,3,4),true,(117763/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 5,[31, 405, 394, 11, 396, 406, 379],⟨areaIndex (4,5,7),true,(6677/31250)⟩⟩, .regular ⟨.polynomial 25,[407, 397, 33, 177, 406, 32, 379],⟨areaIndex (3,5,7),true,(33873/125000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 380, 408, 398, 407, 33, 178],⟨areaIndex (1,5,7),false,(553647/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 397, 11, 30, 408, 34, 29],⟨areaIndex (1,4,7),true,(163901/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 400, 34, 12, 402, 3, 30],⟨areaIndex (4,7,9),true,(183479/1000000)⟩⟩, .regular ⟨.polynomial 28,[411, 388, 37, 393, 410, 7, 22],⟨areaIndex (1,4,8),true,(213927/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[412, 415, 6, 407, 420, 30, 387],⟨areaIndex (5,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 416, 408],⟨areaIndex (0,1,9),true,(155177/500000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 413, 168],⟨areaIndex (1,2,3),true,(42783/100000)⟩⟩, .regular ⟨.polynomial 30,[15, 5, 405],⟨areaIndex (1,2,4),true,(146559/250000)⟩⟩,
   .regular ⟨.polynomial 42,[415, 29, 28],⟨areaIndex (1,3,4),false,(880087/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 5, 399],⟨areaIndex (1,3,4),true,(589009/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(589009/1000000)⟩, ⟨areaIndex (1,3,4),false,(880087/1000000)⟩, ⟨areaIndex (1,2,4),true,(146559/250000)⟩,
   ⟨areaIndex (1,2,3),true,(42783/100000)⟩, ⟨areaIndex (0,1,9),true,(155177/500000)⟩, ⟨areaIndex (5,7,9),true,(51063/500000)⟩,
   ⟨areaIndex (1,4,8),true,(213927/1000000)⟩, ⟨areaIndex (4,7,9),true,(183479/1000000)⟩, ⟨areaIndex (1,4,7),true,(163901/500000)⟩,
   ⟨areaIndex (1,5,7),false,(553647/1000000)⟩, ⟨areaIndex (3,5,7),true,(33873/125000)⟩, ⟨areaIndex (4,5,7),true,(6677/31250)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[417, 9, 29],⟨areaIndex (1,3,5),false,(888571/1000000)⟩⟩, .regular ⟨.polynomial 32,[419, 418, 30],⟨areaIndex (1,5,7),true,(271137/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[410, 408, 13],⟨areaIndex (2,4,5),true,(24979/62500)⟩⟩, .regular ⟨.polynomial 43,[409, 406, 8],⟨areaIndex (2,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 38,[404, 402, 18],⟨areaIndex (3,4,5),true,(73329/250000)⟩⟩, .regular ⟨.polynomial 11,[405, 20, 400],⟨areaIndex (3,4,7),true,(327149/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9],⟨areaIndex (1,2,5),true,(42783/100000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(176671/250000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (2,3,4),false,(37521/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 413, 36, 27, 31, 419, 406],⟨areaIndex (3,7,9),true,(3889/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[397, 17, 423, 18, 437, 14],⟨areaIndex (0,1,7),true,(124749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 411, 418, 217, 8, 6],⟨areaIndex (4,5,8),true,(107351/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(107351/1000000)⟩, ⟨areaIndex (0,1,7),true,(124749/1000000)⟩, ⟨areaIndex (3,7,9),true,(3889/31250)⟩,
   ⟨areaIndex (2,3,4),false,(37521/62500)⟩, ⟨areaIndex (2,3,5),false,(176671/250000)⟩, ⟨areaIndex (1,2,5),true,(42783/100000)⟩,
   ⟨areaIndex (3,4,7),true,(327149/1000000)⟩, ⟨areaIndex (3,4,5),true,(73329/250000)⟩, ⟨areaIndex (2,5,9),true,(144063/500000)⟩,
   ⟨areaIndex (2,4,5),true,(24979/62500)⟩, ⟨areaIndex (1,5,7),true,(271137/1000000)⟩, ⟨areaIndex (1,3,5),false,(888571/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[192, 23, 418, 420, 14, 5],⟨areaIndex (1,2,7),true,(165677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[193, 24, 419, 421, 5, 8],⟨areaIndex (3,5,7),false,(53481/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[398, 2, 412, 414, 14, 432],⟨areaIndex (1,3,8),true,(17633/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[399, 3, 413, 415, 9, 25],⟨areaIndex (3,7,8),true,(28241/200000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 437, 429],⟨areaIndex (0,1,9),true,(310749/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 25, 425],⟨areaIndex (1,2,4),true,(586479/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 24, 418],⟨areaIndex (1,3,4),true,(117811/200000)⟩⟩, .regular ⟨.polynomial 17,[436, 432, 9],⟨areaIndex (1,3,9),true,(19403/62500)⟩⟩,
   .regular ⟨.polynomial 35,[420, 418, 8],⟨areaIndex (3,4,5),true,(293351/1000000)⟩⟩, .regular ⟨.polynomial 20,[421, 5, 416],⟨areaIndex (3,4,7),true,(65441/200000)⟩⟩,
   .regular ⟨.polynomial 48,[449, 435, 5, 30, 409],⟨areaIndex (0,1,7),true,(62447/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 429, 16, 431, 203],⟨areaIndex (1,2,7),true,(41429/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(41429/250000)⟩, ⟨areaIndex (0,1,7),true,(62447/500000)⟩, ⟨areaIndex (3,4,7),true,(65441/200000)⟩,
   ⟨areaIndex (3,4,5),true,(293351/1000000)⟩, ⟨areaIndex (1,3,9),true,(19403/62500)⟩, ⟨areaIndex (1,3,4),true,(117811/200000)⟩,
   ⟨areaIndex (1,2,4),true,(586479/1000000)⟩, ⟨areaIndex (0,1,9),true,(310749/1000000)⟩, ⟨areaIndex (3,7,8),true,(28241/200000)⟩,
   ⟨areaIndex (1,3,8),true,(17633/62500)⟩, ⟨areaIndex (3,5,7),false,(53481/125000)⟩, ⟨areaIndex (1,2,7),true,(165677/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 2,[5, 422, 442, 424, 408],⟨areaIndex (1,3,8),true,(282139/1000000)⟩⟩, .regular ⟨.polynomial 45,[443, 424, 5, 4, 26],⟨areaIndex (3,5,9),true,(167521/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 424, 426, 36, 410],⟨areaIndex (3,7,8),true,(70609/500000)⟩⟩, .regular ⟨.polynomial 36,[24, 427, 434, 6, 18],⟨areaIndex (4,5,8),true,(107357/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[454, 439, 40, 21, 27],⟨areaIndex (0,2,5),true,(14763/100000)⟩⟩, .regular ⟨.polynomial 23,[0, 8, 451, 440, 209],⟨areaIndex (0,3,5),true,(87549/500000)⟩⟩,
   .regular ⟨.polynomial 5,[27, 447, 436, 11, 438, 448, 421],⟨areaIndex (4,5,7),true,(213709/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 437, 9, 24, 448, 28, 23],⟨areaIndex (1,4,7),true,(328207/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 440, 28, 10, 442, 1, 24],⟨areaIndex (4,7,9),true,(22947/125000)⟩⟩, .regular ⟨.polynomial 28,[451, 428, 31, 433, 450, 5, 19],⟨areaIndex (1,4,8),true,(214009/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 455, 447],⟨areaIndex (0,1,9),true,(155447/500000)⟩⟩, .regular ⟨.polynomial 7,[11, 452, 207],⟨areaIndex (1,2,3),true,(26757/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(26757/62500)⟩, ⟨areaIndex (0,1,9),true,(155447/500000)⟩, ⟨areaIndex (1,4,8),true,(214009/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(22947/125000)⟩, ⟨areaIndex (1,4,7),true,(328207/1000000)⟩, ⟨areaIndex (4,5,7),true,(213709/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(87549/500000)⟩, ⟨areaIndex (0,2,5),true,(14763/100000)⟩, ⟨areaIndex (4,5,8),true,(107357/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(70609/500000)⟩, ⟨areaIndex (3,5,9),true,(167521/1000000)⟩, ⟨areaIndex (1,3,8),true,(282139/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[12, 4, 444],⟨areaIndex (1,2,4),true,(586923/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 3, 437],⟨areaIndex (1,3,4),true,(147287/250000)⟩⟩,
   .regular ⟨.polynomial 32,[456, 455, 24],⟨areaIndex (1,5,7),true,(271213/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 452, 6],⟨areaIndex (1,4,9),true,(604783/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[448, 446, 9],⟨areaIndex (2,4,5),true,(399709/1000000)⟩⟩, .regular ⟨.polynomial 38,[441, 439, 13],⟨areaIndex (3,4,5),true,(293357/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[442, 15, 437],⟨areaIndex (3,4,7),true,(163609/500000)⟩⟩, .regular ⟨.polynomial 12,[7],⟨areaIndex (1,2,5),true,(26757/62500)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,3,5),false,(706643/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,4),false,(600291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[437, 218, 463, 22, 472, 17, 16],⟨areaIndex (0,5,7),true,(29981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[1, 447, 454, 253, 1],⟨areaIndex (2,3,8),false,(414291/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(414291/1000000)⟩, ⟨areaIndex (0,5,7),true,(29981/250000)⟩, ⟨areaIndex (2,3,4),false,(600291/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(706643/1000000)⟩, ⟨areaIndex (1,2,5),true,(26757/62500)⟩, ⟨areaIndex (3,4,7),true,(163609/500000)⟩,
   ⟨areaIndex (3,4,5),true,(293357/1000000)⟩, ⟨areaIndex (2,4,5),true,(399709/1000000)⟩, ⟨areaIndex (1,4,9),true,(604783/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(271213/1000000)⟩, ⟨areaIndex (1,3,4),true,(147287/250000)⟩, ⟨areaIndex (1,2,4),true,(586923/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 448, 455, 254, 7, 6],⟨areaIndex (4,5,8),true,(107373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[229, 18, 455, 457, 12, 5],⟨areaIndex (1,2,7),true,(33167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[434, 1, 448, 450, 14, 13, 6],⟨areaIndex (1,2,8),true,(465603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[435, 2, 449, 451, 468, 19, 12],⟨areaIndex (1,7,8),true,(190599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[436, 3, 450, 452, 7, 232],⟨areaIndex (2,5,8),false,(507381/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(507381/1000000)⟩, ⟨areaIndex (1,7,8),true,(190599/1000000)⟩, ⟨areaIndex (1,2,8),true,(465603/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33167/200000)⟩, ⟨areaIndex (4,5,8),true,(107373/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(155447/500000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(29981/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(26757/62500)⟩, ⟨areaIndex (1,2,4),true,(586923/1000000)⟩, ⟨areaIndex (1,2,5),true,(26757/62500)⟩,
   ⟨areaIndex (1,2,7),true,(33167/200000)⟩, ⟨areaIndex (1,2,8),true,(465603/1000000)⟩, ⟨areaIndex (1,3,4),true,(147287/250000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(19403/62500)⟩, ⟨areaIndex (1,4,7),true,(328207/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(214009/1000000)⟩, ⟨areaIndex (1,4,9),true,(604783/1000000)⟩, ⟨areaIndex (1,7,8),true,(190599/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(107693/250000)⟩, ⟨areaIndex (2,3,5),false,(706643/1000000)⟩, ⟨areaIndex (2,3,7),true,(42349/250000)⟩,
   ⟨areaIndex (2,3,8),true,(61193/250000)⟩, ⟨areaIndex (2,3,8),false,(414291/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(507381/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(293357/1000000)⟩, ⟨areaIndex (3,4,7),true,(163609/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmpmStage0
