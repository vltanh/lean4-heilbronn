module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(325083307711/500000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119993903/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (325083307711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101174621267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 1 2 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 2 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,3) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 3 0 2 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 8 0 2 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,2,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 0 3 1 2 5 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 4 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,4,5)

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 41, 21],⟨areaIndex (0,3,7),false,(356413/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 42, 19],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 36, 19],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 21, 19],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 41, 44, 43, 10],⟨areaIndex (0,4,8),true,(25803/250000)⟩⟩, .regular ⟨.polynomial 5,[48, 22, 45, 28, 10],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 20, 47, 0, 3],⟨areaIndex (2,3,7),true,(26897/250000)⟩⟩, .regular ⟨.polynomial 7,[49, 21, 48, 24, 4],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 16, 3, 0, 6],⟨areaIndex (2,4,8),true,(54201/500000)⟩⟩, .regular ⟨.polynomial 9,[18, 55, 24, 54, 3, 53, 10],⟨areaIndex (0,1,8),true,(100821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 47, 25, 49, 1, 48, 16],⟨areaIndex (4,5,8),true,(28607/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 48, 19, 54, 25, 50, 10],⟨areaIndex (2,4,8),true,(117471/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(117471/1000000)⟩, ⟨areaIndex (4,5,8),true,(28607/250000)⟩, ⟨areaIndex (0,1,8),true,(100821/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(54201/500000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (2,3,7),true,(26897/250000)⟩,
   ⟨areaIndex (2,3,8),true,(11069/100000)⟩, ⟨areaIndex (0,4,8),true,(25803/250000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩, ⟨areaIndex (0,3,7),false,(356413/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 45, 25, 52, 31, 49, 13],⟨areaIndex (0,4,8),true,(13217/125000)⟩⟩, .regular ⟨.polynomial 13,[29, 38, 27, 40, 28, 39, 17],⟨areaIndex (5,7,8),true,(105591/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 2, 47, 37, 51, 33, 19],⟨areaIndex (3,5,8),true,(98097/1000000)⟩⟩, .regular ⟨.polynomial 15,[37, 23, 0, 7, 30, 27, 11],⟨areaIndex (2,3,8),true,(144931/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 2, 29, 30, 38, 24, 16],⟨areaIndex (3,7,8),true,(48603/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 54, 42],⟨areaIndex (0,1,3),true,(286821/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 59, 10],⟨areaIndex (0,4,7),false,(341677/500000)⟩⟩, .regular ⟨.polynomial 19,[24, 6, 7],⟨areaIndex (0,2,8),false,(65837/100000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 46, 13],⟨areaIndex (1,2,3),true,(73397/250000)⟩⟩, .regular ⟨.polynomial 21,[37, 35, 7],⟨areaIndex (2,5,8),true,(291591/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 30, 8],⟨areaIndex (4,5,7),true,(313019/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (1,2,5),true,(73397/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(73397/250000)⟩, ⟨areaIndex (4,5,7),true,(313019/1000000)⟩, ⟨areaIndex (2,5,8),true,(291591/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(73397/250000)⟩, ⟨areaIndex (0,2,8),false,(65837/100000)⟩, ⟨areaIndex (0,4,7),false,(341677/500000)⟩,
   ⟨areaIndex (0,1,3),true,(286821/1000000)⟩, ⟨areaIndex (3,7,8),true,(48603/500000)⟩, ⟨areaIndex (2,3,8),true,(144931/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(98097/1000000)⟩, ⟨areaIndex (5,7,8),true,(105591/1000000)⟩, ⟨areaIndex (0,4,8),true,(13217/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[32, 10, 63, 66, 61, 45, 39],⟨areaIndex (4,5,8),true,(9699/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[32, 15, 14, 67, 63, 47, 37],⟨areaIndex (3,8,9),true,(14723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[8, 42, 60, 69, 71, 12],⟨areaIndex (2,3,7),true,(23701/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[9, 43, 61, 70, 71, 17],⟨areaIndex (2,4,7),true,(57313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[10, 44, 62, 71, 66, 50, 2],⟨areaIndex (3,7,9),true,(61387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[12, 39, 63, 18, 74, 54, 2],⟨areaIndex (2,3,8),true,(196767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[13, 40, 64, 19, 68, 42, 1],⟨areaIndex (3,8,9),true,(3073/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 18, 11, 1, 79, 15, 77],⟨areaIndex (0,1,8),true,(155311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[34, 11, 50, 4, 40, 73, 72],⟨areaIndex (0,3,7),false,(166093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[35, 12, 51, 5, 40, 70],⟨areaIndex (0,4,7),false,(661859/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(661859/1000000)⟩, ⟨areaIndex (0,3,7),false,(166093/250000)⟩, ⟨areaIndex (0,1,8),true,(155311/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3073/25000)⟩, ⟨areaIndex (2,3,8),true,(196767/1000000)⟩, ⟨areaIndex (3,7,9),true,(61387/500000)⟩,
   ⟨areaIndex (2,4,7),true,(57313/500000)⟩, ⟨areaIndex (2,3,7),true,(23701/200000)⟩, ⟨areaIndex (3,8,9),true,(14723/125000)⟩,
   ⟨areaIndex (4,5,8),true,(9699/62500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[36, 13, 52, 6, 36],⟨areaIndex (4,5,7),false,(673951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[37, 10, 15, 25, 37],⟨areaIndex (2,5,8),false,(304461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 24, 52, 54, 60, 6],⟨areaIndex (2,3,7),true,(27209/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 25, 53, 55, 58, 27],⟨areaIndex (2,4,7),true,(24787/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 26, 48, 13, 63, 62, 1],⟨areaIndex (2,3,8),true,(40381/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[4, 27, 49, 14, 60, 1],⟨areaIndex (2,4,8),true,(124303/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 25],⟨areaIndex (0,2,3),true,(21783/31250)⟩⟩, .regular ⟨.polynomial 27,[57, 26],⟨areaIndex (2,3,5),true,(21783/31250)⟩⟩,
   .regular ⟨.polynomial 28,[10, 81, 69],⟨areaIndex (0,1,3),true,(341311/1000000)⟩⟩, .regular ⟨.polynomial 29,[51, 82, 4],⟨areaIndex (0,2,8),false,(603921/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[83, 77, 13],⟨areaIndex (0,3,9),true,(7723/25000)⟩⟩, .regular ⟨.polynomial 31,[47, 5, 20],⟨areaIndex (2,5,8),false,(60209/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(60209/100000)⟩, ⟨areaIndex (0,3,9),true,(7723/25000)⟩, ⟨areaIndex (0,2,8),false,(603921/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(341311/1000000)⟩, ⟨areaIndex (2,3,5),true,(21783/31250)⟩, ⟨areaIndex (0,2,3),true,(21783/31250)⟩,
   ⟨areaIndex (2,4,8),true,(124303/1000000)⟩, ⟨areaIndex (2,3,8),true,(40381/200000)⟩, ⟨areaIndex (2,4,7),true,(24787/200000)⟩,
   ⟨areaIndex (2,3,7),true,(27209/200000)⟩, ⟨areaIndex (2,5,8),false,(304461/500000)⟩, ⟨areaIndex (4,5,7),false,(673951/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[4, 62, 7, 64, 0],⟨areaIndex (2,3,7),true,(27771/200000)⟩⟩, .regular ⟨.polynomial 33,[68, 63, 7, 65, 1],⟨areaIndex (2,4,7),true,(31599/250000)⟩⟩,
   .regular ⟨.polynomial 34,[94, 69, 85, 26, 52],⟨areaIndex (0,2,5),true,(104183/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 88, 59, 8, 65, 90, 16],⟨areaIndex (2,4,8),true,(12943/100000)⟩⟩,
   .regular ⟨.polynomial 35,[93, 77, 66, 7, 92, 78, 56],⟨areaIndex (0,7,8),true,(95587/1000000)⟩⟩, .regular ⟨.polynomial 13,[69, 78, 67, 80, 31, 79, 57],⟨areaIndex (5,7,8),true,(107279/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[93, 32, 65, 3, 91, 73, 29],⟨areaIndex (0,4,8),true,(1787/15625)⟩⟩, .regular ⟨.polynomial 37,[74, 92, 90, 14, 4, 66, 60],⟨areaIndex (3,5,8),true,(52751/500000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 2, 69, 70, 12, 64, 56],⟨areaIndex (3,7,8),true,(24439/250000)⟩⟩, .regular ⟨.polynomial 38,[98, 4, 71],⟨areaIndex (0,2,8),true,(281587/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 84, 9],⟨areaIndex (1,2,3),true,(64971/200000)⟩⟩, .regular ⟨.polynomial 21,[75, 73, 5],⟨areaIndex (2,5,8),true,(293279/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(293279/1000000)⟩, ⟨areaIndex (1,2,3),true,(64971/200000)⟩, ⟨areaIndex (0,2,8),true,(281587/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24439/250000)⟩, ⟨areaIndex (3,5,8),true,(52751/500000)⟩, ⟨areaIndex (0,4,8),true,(1787/15625)⟩,
   ⟨areaIndex (5,7,8),true,(107279/1000000)⟩, ⟨areaIndex (0,7,8),true,(95587/1000000)⟩, ⟨areaIndex (2,4,8),true,(12943/100000)⟩,
   ⟨areaIndex (0,2,5),true,(104183/1000000)⟩, ⟨areaIndex (2,4,7),true,(31599/250000)⟩, ⟨areaIndex (2,3,7),true,(27771/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[33, 68, 6],⟨areaIndex (4,5,7),true,(355463/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (1,2,5),true,(64971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[68, 21, 99, 4, 11, 37],⟨areaIndex (2,5,8),false,(586011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[68, 11, 8, 5, 16, 83, 73],⟨areaIndex (3,8,9),true,(1247/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[18, 78, 11, 105, 106, 12],⟨areaIndex (2,4,7),true,(63401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 79, 12, 106, 18, 85, 1],⟨areaIndex (3,7,9),true,(131131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[30, 74, 13, 11, 23, 89, 17],⟨areaIndex (2,3,8),true,(203259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[31, 75, 14, 12, 20, 77, 1],⟨areaIndex (3,8,9),true,(16241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[43, 12, 8, 1, 114, 23, 112],⟨areaIndex (0,1,8),true,(173291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[69, 8, 85, 4, 75, 108, 107],⟨areaIndex (0,3,7),false,(650673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[70, 9, 86, 5, 75, 105],⟨areaIndex (0,4,7),false,(648399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[71, 10, 87, 6, 71],⟨areaIndex (4,5,7),false,(26471/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(26471/40000)⟩, ⟨areaIndex (0,4,7),false,(648399/1000000)⟩, ⟨areaIndex (0,3,7),false,(650673/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(173291/1000000)⟩, ⟨areaIndex (3,8,9),true,(16241/125000)⟩, ⟨areaIndex (2,3,8),true,(203259/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(131131/1000000)⟩, ⟨areaIndex (2,4,7),true,(63401/500000)⟩, ⟨areaIndex (3,8,9),true,(1247/10000)⟩,
   ⟨areaIndex (2,5,8),false,(586011/1000000)⟩, ⟨areaIndex (1,2,5),true,(64971/200000)⟩, ⟨areaIndex (4,5,7),true,(355463/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 18, 86, 88, 10, 101],⟨areaIndex (1,2,7),true,(95831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 19, 87, 89, 29, 6],⟨areaIndex (2,3,7),true,(893/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 20, 88, 90, 93, 22],⟨areaIndex (2,4,7),true,(65339/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 21, 83, 48, 98, 31, 1],⟨areaIndex (2,3,8),true,(102737/500000)⟩⟩,
   .regular ⟨.polynomial 26,[90, 19],⟨areaIndex (0,2,3),true,(348803/500000)⟩⟩, .regular ⟨.polynomial 27,[91, 20],⟨areaIndex (2,3,5),true,(348803/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 115, 103],⟨areaIndex (0,1,3),true,(359291/1000000)⟩⟩, .regular ⟨.polynomial 29,[85, 116, 3],⟨areaIndex (0,2,8),false,(18761/31250)⟩⟩,
   .regular ⟨.polynomial 30,[117, 111, 12],⟨areaIndex (0,3,9),true,(39491/125000)⟩⟩, .regular ⟨.polynomial 39,[8, 105, 95],⟨areaIndex (1,2,8),true,(281831/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[82, 7, 98],⟨areaIndex (4,5,7),false,(657899/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 97, 1, 99, 20],⟨areaIndex (1,2,7),true,(96281/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96281/1000000)⟩, ⟨areaIndex (4,5,7),false,(657899/1000000)⟩, ⟨areaIndex (1,2,8),true,(281831/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(39491/125000)⟩, ⟨areaIndex (0,2,8),false,(18761/31250)⟩, ⟨areaIndex (0,1,3),true,(359291/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(348803/500000)⟩, ⟨areaIndex (0,2,3),true,(348803/500000)⟩, ⟨areaIndex (2,3,8),true,(102737/500000)⟩,
   ⟨areaIndex (2,4,7),true,(65339/500000)⟩, ⟨areaIndex (2,3,7),true,(893/6250)⟩, ⟨areaIndex (1,2,7),true,(95831/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[6, 98, 8, 100, 21],⟨areaIndex (2,3,7),true,(71659/500000)⟩⟩, .regular ⟨.polynomial 34,[129, 104, 120, 23, 87],⟨areaIndex (0,2,5),true,(107481/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 123, 94, 9, 100, 125, 16],⟨areaIndex (2,4,8),true,(66423/500000)⟩⟩, .regular ⟨.polynomial 35,[128, 112, 101, 8, 29, 113, 91],⟨areaIndex (0,7,8),true,(98343/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[104, 113, 102, 115, 28, 114, 92],⟨areaIndex (5,7,8),true,(21501/200000)⟩⟩, .regular ⟨.polynomial 36,[128, 29, 100, 3, 126, 108, 64],⟨areaIndex (0,4,8),true,(22979/200000)⟩⟩,
   .regular ⟨.polynomial 37,[109, 127, 125, 14, 4, 101, 95],⟨areaIndex (3,5,8),true,(53113/500000)⟩⟩, .regular ⟨.polynomial 16,[114, 2, 104, 105, 13, 99, 91],⟨areaIndex (3,7,8),true,(24461/250000)⟩⟩,
   .regular ⟨.polynomial 38,[133, 4, 106],⟨areaIndex (0,2,8),true,(284343/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 119, 8],⟨areaIndex (1,2,3),true,(332599/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 118, 108],⟨areaIndex (1,2,8),true,(282281/1000000)⟩⟩, .regular ⟨.polynomial 21,[111, 109, 6],⟨areaIndex (2,5,8),true,(58701/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(58701/200000)⟩, ⟨areaIndex (1,2,8),true,(282281/1000000)⟩, ⟨areaIndex (1,2,3),true,(332599/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(284343/1000000)⟩, ⟨areaIndex (3,7,8),true,(24461/250000)⟩, ⟨areaIndex (3,5,8),true,(53113/500000)⟩,
   ⟨areaIndex (0,4,8),true,(22979/200000)⟩, ⟨areaIndex (5,7,8),true,(21501/200000)⟩, ⟨areaIndex (0,7,8),true,(98343/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(66423/500000)⟩, ⟨areaIndex (0,2,5),true,(107481/1000000)⟩, ⟨areaIndex (2,3,7),true,(71659/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[69, 104, 7],⟨areaIndex (4,5,7),true,(355689/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(332599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[104, 22, 135, 5, 12, 73],⟨areaIndex (2,5,8),false,(581241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 113, 11, 140, 18, 119, 31],⟨areaIndex (3,7,9),true,(66627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[29, 108, 12, 10, 23, 123, 15],⟨areaIndex (2,3,8),true,(102953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[30, 109, 13, 11, 20, 111, 1],⟨areaIndex (3,8,9),true,(132107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[77, 11, 6, 1, 148, 23, 146],⟨areaIndex (0,1,8),true,(179171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[103, 6, 119, 28, 109, 142, 141],⟨areaIndex (0,3,7),false,(646313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[104, 7, 120, 29, 109, 139],⟨areaIndex (0,4,7),false,(322057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 16, 119, 121, 7, 10],⟨areaIndex (1,2,7),true,(49191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 17, 120, 122, 28, 5],⟨areaIndex (2,3,7),true,(36141/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 18, 121, 123, 126, 20],⟨areaIndex (2,4,7),true,(132297/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(132297/1000000)⟩, ⟨areaIndex (2,3,7),true,(36141/250000)⟩, ⟨areaIndex (1,2,7),true,(49191/500000)⟩,
   ⟨areaIndex (0,4,7),false,(322057/500000)⟩, ⟨areaIndex (0,3,7),false,(646313/1000000)⟩, ⟨areaIndex (0,1,8),true,(179171/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(132107/1000000)⟩, ⟨areaIndex (2,3,8),true,(102953/500000)⟩, ⟨areaIndex (3,7,9),true,(66627/500000)⟩,
   ⟨areaIndex (2,5,8),false,(581241/1000000)⟩, ⟨areaIndex (1,2,5),true,(332599/1000000)⟩, ⟨areaIndex (4,5,7),true,(355689/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 19, 116, 81, 131, 30, 1],⟨areaIndex (2,3,8),true,(206461/1000000)⟩⟩, .regular ⟨.polynomial 26,[123, 17],⟨areaIndex (0,2,3),true,(348847/500000)⟩⟩,
   .regular ⟨.polynomial 27,[124, 18],⟨areaIndex (2,3,5),true,(348847/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 148, 136],⟨areaIndex (0,1,3),true,(365171/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[118, 149, 3],⟨areaIndex (0,2,8),false,(119873/200000)⟩⟩, .regular ⟨.polynomial 30,[150, 144, 11],⟨areaIndex (0,3,9),true,(318107/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 138, 128],⟨areaIndex (1,2,8),true,(142191/500000)⟩⟩, .regular ⟨.polynomial 3,[115, 7, 131],⟨areaIndex (4,5,7),false,(16407/25000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 130, 1, 132, 17],⟨areaIndex (1,2,7),true,(49359/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 131, 8, 133, 18],⟨areaIndex (2,3,7),true,(144667/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[162, 137, 153, 20, 120],⟨areaIndex (0,2,5),true,(54149/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 156, 127, 9, 133, 158, 15],⟨areaIndex (2,4,8),true,(33497/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(33497/250000)⟩, ⟨areaIndex (0,2,5),true,(54149/500000)⟩, ⟨areaIndex (2,3,7),true,(144667/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(49359/500000)⟩, ⟨areaIndex (4,5,7),false,(16407/25000)⟩, ⟨areaIndex (1,2,8),true,(142191/500000)⟩,
   ⟨areaIndex (0,3,9),true,(318107/1000000)⟩, ⟨areaIndex (0,2,8),false,(119873/200000)⟩, ⟨areaIndex (0,1,3),true,(365171/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(348847/500000)⟩, ⟨areaIndex (0,2,3),true,(348847/500000)⟩, ⟨areaIndex (2,3,8),true,(206461/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[161, 145, 134, 8, 27, 146, 124],⟨areaIndex (0,7,8),true,(99501/1000000)⟩⟩, .regular ⟨.polynomial 13,[137, 146, 135, 148, 25, 147, 125],⟨areaIndex (5,7,8),true,(21507/200000)⟩⟩,
   .regular ⟨.polynomial 36,[161, 26, 133, 3, 159, 141, 97],⟨areaIndex (0,4,8),true,(28751/250000)⟩⟩, .regular ⟨.polynomial 37,[142, 160, 158, 14, 4, 134, 128],⟨areaIndex (3,5,8),true,(6651/62500)⟩⟩,
   .regular ⟨.polynomial 16,[147, 2, 137, 138, 13, 132, 124],⟨areaIndex (3,7,8),true,(97857/1000000)⟩⟩, .regular ⟨.polynomial 38,[166, 4, 139],⟨areaIndex (0,2,8),true,(285501/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 152, 8],⟨areaIndex (1,2,3),true,(67277/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 151, 141],⟨areaIndex (1,2,8),true,(142359/500000)⟩⟩,
   .regular ⟨.polynomial 21,[144, 142, 6],⟨areaIndex (2,5,8),true,(58707/200000)⟩⟩, .regular ⟨.polynomial 22,[102, 137, 7],⟨areaIndex (4,5,7),true,(355719/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(67277/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[137, 22, 168, 5, 12, 106],⟨areaIndex (2,5,8),false,(28997/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(28997/50000)⟩, ⟨areaIndex (1,2,5),true,(67277/200000)⟩, ⟨areaIndex (4,5,7),true,(355719/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58707/200000)⟩, ⟨areaIndex (1,2,8),true,(142359/500000)⟩, ⟨areaIndex (1,2,3),true,(67277/200000)⟩,
   ⟨areaIndex (0,2,8),true,(285501/1000000)⟩, ⟨areaIndex (3,7,8),true,(97857/1000000)⟩, ⟨areaIndex (3,5,8),true,(6651/62500)⟩,
   ⟨areaIndex (0,4,8),true,(28751/250000)⟩, ⟨areaIndex (5,7,8),true,(21507/200000)⟩, ⟨areaIndex (0,7,8),true,(99501/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 146, 11, 173, 18, 152, 30],⟨areaIndex (3,7,9),true,(33499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[28, 141, 12, 10, 23, 156, 15],⟨areaIndex (2,3,8),true,(103373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[29, 142, 13, 11, 20, 144, 1],⟨areaIndex (3,8,9),true,(132821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[110, 11, 6, 1, 181, 23, 179],⟨areaIndex (0,1,8),true,(181083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[136, 6, 152, 28, 142, 175, 174],⟨areaIndex (0,3,7),false,(644491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[137, 7, 153, 29, 142, 172],⟨areaIndex (0,4,7),false,(160581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 16, 152, 154, 7, 10],⟨areaIndex (1,2,7),true,(249/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 17, 153, 155, 28, 5],⟨areaIndex (2,3,7),true,(145037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 18, 154, 156, 159, 20],⟨areaIndex (2,4,7),true,(132777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 19, 149, 114, 164, 30, 1],⟨areaIndex (2,3,8),true,(206803/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[156, 17],⟨areaIndex (0,2,3),true,(697707/1000000)⟩⟩, .regular ⟨.polynomial 27,[157, 18],⟨areaIndex (2,3,5),true,(697707/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(697707/1000000)⟩, ⟨areaIndex (0,2,3),true,(697707/1000000)⟩, ⟨areaIndex (2,3,8),true,(206803/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(132777/1000000)⟩, ⟨areaIndex (2,3,7),true,(145037/1000000)⟩, ⟨areaIndex (1,2,7),true,(249/2500)⟩,
   ⟨areaIndex (0,4,7),false,(160581/250000)⟩, ⟨areaIndex (0,3,7),false,(644491/1000000)⟩, ⟨areaIndex (0,1,8),true,(181083/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(132821/1000000)⟩, ⟨areaIndex (2,3,8),true,(103373/500000)⟩, ⟨areaIndex (3,7,9),true,(33499/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[8, 181, 169],⟨areaIndex (0,1,3),true,(367083/1000000)⟩⟩, .regular ⟨.polynomial 29,[151, 182, 3],⟨areaIndex (0,2,8),false,(599023/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[183, 177, 11],⟨areaIndex (0,3,9),true,(318821/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 171, 161],⟨areaIndex (1,2,8),true,(357/1250)⟩⟩,
   .regular ⟨.polynomial 40,[17, 162, 0, 164, 16],⟨areaIndex (1,2,7),true,(49871/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 163, 7, 165, 17],⟨areaIndex (2,3,7),true,(18131/125000)⟩⟩,
   .regular ⟨.polynomial 34,[194, 169, 185, 19, 152],⟨areaIndex (0,2,5),true,(54349/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 188, 159, 8, 165, 190, 14],⟨areaIndex (2,4,8),true,(67219/500000)⟩⟩,
   .regular ⟨.polynomial 35,[193, 177, 166, 7, 26, 178, 156],⟨areaIndex (0,7,8),true,(12489/125000)⟩⟩, .regular ⟨.polynomial 13,[169, 178, 167, 180, 24, 179, 157],⟨areaIndex (5,7,8),true,(107539/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[193, 25, 165, 3, 191, 173, 129],⟨areaIndex (0,4,8),true,(14381/125000)⟩⟩, .regular ⟨.polynomial 37,[174, 192, 190, 13, 4, 166, 160],⟨areaIndex (3,5,8),true,(21299/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(21299/200000)⟩, ⟨areaIndex (0,4,8),true,(14381/125000)⟩, ⟨areaIndex (5,7,8),true,(107539/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12489/125000)⟩, ⟨areaIndex (2,4,8),true,(67219/500000)⟩, ⟨areaIndex (0,2,5),true,(54349/500000)⟩,
   ⟨areaIndex (2,3,7),true,(18131/125000)⟩, ⟨areaIndex (1,2,7),true,(49871/500000)⟩, ⟨areaIndex (1,2,8),true,(357/1250)⟩,
   ⟨areaIndex (0,3,9),true,(318821/1000000)⟩, ⟨areaIndex (0,2,8),false,(599023/1000000)⟩, ⟨areaIndex (0,1,3),true,(367083/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[179, 2, 169, 170, 12, 164, 156],⟨areaIndex (3,7,8),true,(97859/1000000)⟩⟩, .regular ⟨.polynomial 38,[198, 4, 171],⟨areaIndex (0,2,8),true,(35739/125000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 184, 8],⟨areaIndex (1,2,3),true,(33779/100000)⟩⟩, .regular ⟨.polynomial 41,[10, 183, 173],⟨areaIndex (1,2,8),true,(142871/500000)⟩⟩,
   .regular ⟨.polynomial 21,[176, 174, 6],⟨areaIndex (2,5,8),true,(293539/1000000)⟩⟩, .regular ⟨.polynomial 22,[134, 169, 7],⟨areaIndex (4,5,7),true,(355723/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(33779/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[169, 21, 200, 5, 12, 138],⟨areaIndex (2,5,8),false,(579461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 178, 11, 205, 17, 184, 29],⟨areaIndex (3,7,9),true,(134241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[27, 173, 12, 10, 22, 188, 15],⟨areaIndex (2,3,8),true,(25883/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[28, 174, 13, 11, 19, 176, 1],⟨areaIndex (3,8,9),true,(66541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[142, 11, 6, 1, 213, 22, 211],⟨areaIndex (0,1,8),true,(181703/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(181703/1000000)⟩, ⟨areaIndex (3,8,9),true,(66541/500000)⟩, ⟨areaIndex (2,3,8),true,(25883/125000)⟩,
   ⟨areaIndex (3,7,9),true,(134241/1000000)⟩, ⟨areaIndex (2,5,8),false,(579461/1000000)⟩, ⟨areaIndex (1,2,5),true,(33779/100000)⟩,
   ⟨areaIndex (4,5,7),true,(355723/1000000)⟩, ⟨areaIndex (2,5,8),true,(293539/1000000)⟩, ⟨areaIndex (1,2,8),true,(142871/500000)⟩,
   ⟨areaIndex (1,2,3),true,(33779/100000)⟩, ⟨areaIndex (0,2,8),true,(35739/125000)⟩, ⟨areaIndex (3,7,8),true,(97859/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[168, 6, 184, 27, 174, 207, 206],⟨areaIndex (0,3,7),false,(643951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[169, 7, 185, 28, 174, 204],⟨areaIndex (0,4,7),false,(641793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 16, 184, 186, 7, 10],⟨areaIndex (1,2,7),true,(100073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 17, 185, 187, 27, 5],⟨areaIndex (2,3,7),true,(14521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 18, 186, 188, 191, 20],⟨areaIndex (2,4,7),true,(132959/1000000)⟩⟩, .regular ⟨.polynomial 26,[187, 16],⟨areaIndex (0,2,3),true,(697709/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[188, 17],⟨areaIndex (2,3,5),true,(697709/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 212, 200],⟨areaIndex (0,1,3),true,(367703/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[182, 213, 10],⟨areaIndex (0,2,8),false,(299381/500000)⟩⟩, .regular ⟨.polynomial 30,[214, 208, 10],⟨areaIndex (0,3,9),true,(159541/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 202, 192],⟨areaIndex (1,2,8),true,(286073/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 193, 0, 195, 15],⟨areaIndex (1,2,7),true,(50063/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(50063/500000)⟩, ⟨areaIndex (1,2,8),true,(286073/1000000)⟩, ⟨areaIndex (0,3,9),true,(159541/500000)⟩,
   ⟨areaIndex (0,2,8),false,(299381/500000)⟩, ⟨areaIndex (0,1,3),true,(367703/1000000)⟩, ⟨areaIndex (2,3,5),true,(697709/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(697709/1000000)⟩, ⟨areaIndex (2,4,7),true,(132959/1000000)⟩, ⟨areaIndex (2,3,7),true,(14521/100000)⟩,
   ⟨areaIndex (1,2,7),true,(100073/1000000)⟩, ⟨areaIndex (0,4,7),false,(641793/1000000)⟩, ⟨areaIndex (0,3,7),false,(643951/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[224, 199, 215, 17, 182],⟨areaIndex (0,2,5),true,(54423/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 218, 189, 7, 195, 220, 12],⟨areaIndex (2,4,8),true,(134577/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[223, 207, 196, 6, 24, 208, 186],⟨areaIndex (0,7,8),true,(2001/20000)⟩⟩, .regular ⟨.polynomial 13,[199, 208, 197, 210, 22, 209, 187],⟨areaIndex (5,7,8),true,(5377/50000)⟩⟩,
   .regular ⟨.polynomial 36,[223, 23, 195, 3, 221, 203, 159],⟨areaIndex (0,4,8),true,(14383/125000)⟩⟩, .regular ⟨.polynomial 37,[204, 222, 220, 19, 4, 196, 190],⟨areaIndex (3,5,8),true,(53269/500000)⟩⟩,
   .regular ⟨.polynomial 16,[209, 2, 199, 200, 11, 194, 186],⟨areaIndex (3,7,8),true,(4893/50000)⟩⟩, .regular ⟨.polynomial 38,[228, 4, 201],⟨areaIndex (0,2,8),true,(5721/20000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 214, 16],⟨areaIndex (1,2,3),true,(10573/31250)⟩⟩, .regular ⟨.polynomial 41,[9, 213, 203],⟨areaIndex (1,2,8),true,(143063/500000)⟩⟩,
   .regular ⟨.polynomial 21,[206, 204, 6],⟨areaIndex (2,5,8),true,(14677/50000)⟩⟩, .regular ⟨.polynomial 22,[164, 199, 7],⟨areaIndex (4,5,7),true,(88931/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(88931/250000)⟩, ⟨areaIndex (2,5,8),true,(14677/50000)⟩, ⟨areaIndex (1,2,8),true,(143063/500000)⟩,
   ⟨areaIndex (1,2,3),true,(10573/31250)⟩, ⟨areaIndex (0,2,8),true,(5721/20000)⟩, ⟨areaIndex (3,7,8),true,(4893/50000)⟩,
   ⟨areaIndex (3,5,8),true,(53269/500000)⟩, ⟨areaIndex (0,4,8),true,(14383/125000)⟩, ⟨areaIndex (5,7,8),true,(5377/50000)⟩,
   ⟨areaIndex (0,7,8),true,(2001/20000)⟩, ⟨areaIndex (2,4,8),true,(134577/1000000)⟩, ⟨areaIndex (0,2,5),true,(54423/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(10573/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[199, 27, 230, 5, 12, 168],⟨areaIndex (2,5,8),false,(144783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[17, 208, 11, 235, 16, 214, 27],⟨areaIndex (3,7,9),true,(6717/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[25, 203, 12, 10, 21, 218, 23],⟨areaIndex (2,3,8),true,(207167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 204, 13, 11, 18, 206, 1],⟨areaIndex (3,8,9),true,(33293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[172, 11, 6, 1, 243, 21, 241],⟨areaIndex (0,1,8),true,(11369/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[198, 6, 214, 25, 204, 237, 236],⟨areaIndex (0,3,7),false,(643747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[199, 7, 215, 26, 204, 234],⟨areaIndex (0,4,7),false,(80199/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[200, 173, 9, 18, 200],⟨areaIndex (2,4,8),false,(432853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 17, 215, 217, 8, 11],⟨areaIndex (1,2,7),true,(100279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 18, 216, 218, 27, 6],⟨areaIndex (2,3,7),true,(145309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 19, 217, 219, 222, 21],⟨areaIndex (2,4,7),true,(133057/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(133057/1000000)⟩, ⟨areaIndex (2,3,7),true,(145309/1000000)⟩, ⟨areaIndex (1,2,7),true,(100279/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(432853/1000000)⟩, ⟨areaIndex (0,4,7),false,(80199/125000)⟩, ⟨areaIndex (0,3,7),false,(643747/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(11369/62500)⟩, ⟨areaIndex (3,8,9),true,(33293/250000)⟩, ⟨areaIndex (2,3,8),true,(207167/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6717/50000)⟩, ⟨areaIndex (2,5,8),false,(144783/250000)⟩, ⟨areaIndex (1,2,5),true,(10573/31250)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[218, 17],⟨areaIndex (0,2,3),true,(69771/100000)⟩⟩, .regular ⟨.polynomial 27,[219, 18],⟨areaIndex (2,3,5),true,(69771/100000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 243, 231],⟨areaIndex (0,1,3),true,(11497/31250)⟩⟩, .regular ⟨.polynomial 29,[213, 244, 11],⟨areaIndex (0,2,8),false,(598659/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[245, 239, 11],⟨areaIndex (0,3,9),true,(79793/250000)⟩⟩, .regular ⟨.polynomial 39,[7, 233, 223],⟨areaIndex (1,2,8),true,(286279/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 224, 0, 226, 16],⟨areaIndex (1,2,7),true,(100303/1000000)⟩⟩, .regular ⟨.polynomial 34,[255, 230, 246, 18, 213],⟨areaIndex (0,2,5),true,(108903/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 249, 220, 7, 226, 251, 13],⟨areaIndex (2,4,8),true,(67317/500000)⟩⟩, .regular ⟨.polynomial 35,[254, 238, 227, 6, 25, 239, 217],⟨areaIndex (0,7,8),true,(1564/15625)⟩⟩,
   .regular ⟨.polynomial 36,[253, 23, 225, 2, 251, 233, 189],⟨areaIndex (0,4,8),true,(11507/100000)⟩⟩, .regular ⟨.polynomial 37,[234, 252, 250, 19, 3, 226, 220],⟨areaIndex (3,5,8),true,(21311/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(21311/200000)⟩, ⟨areaIndex (0,4,8),true,(11507/100000)⟩, ⟨areaIndex (0,7,8),true,(1564/15625)⟩,
   ⟨areaIndex (2,4,8),true,(67317/500000)⟩, ⟨areaIndex (0,2,5),true,(108903/1000000)⟩, ⟨areaIndex (1,2,7),true,(100303/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(286279/1000000)⟩, ⟨areaIndex (0,3,9),true,(79793/250000)⟩, ⟨areaIndex (0,2,8),false,(598659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(11497/31250)⟩, ⟨areaIndex (2,3,5),true,(69771/100000)⟩, ⟨areaIndex (0,2,3),true,(69771/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 38,[257, 2, 230],⟨areaIndex (0,2,8),true,(17881/62500)⟩⟩, .regular ⟨.polynomial 20,[6, 243, 14],⟨areaIndex (1,2,3),true,(84653/250000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 242, 232],⟨areaIndex (1,2,8),true,(286303/1000000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (1,2,5),true,(84653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,2, true⟩,[226, 24, 257, 3, 227, 224],⟨areaIndex (1,2,8),false,(61209/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[227, 25, 258, 4, 9, 196],⟨areaIndex (2,5,8),false,(579003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 236, 8, 263, 13, 242, 25],⟨areaIndex (3,7,9),true,(43/320)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[23, 231, 9, 8, 18, 246, 20],⟨areaIndex (2,3,8),true,(207213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[24, 232, 10, 9, 15, 234, 1],⟨areaIndex (3,8,9),true,(33301/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[4, 239, 249, 14, 253, 248, 236],⟨areaIndex (3,4,7),true,(6567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[201, 10, 35, 2, 272, 19, 270],⟨areaIndex (0,1,8),true,(181969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[227, 35, 243, 23, 233, 266, 265],⟨areaIndex (0,3,7),false,(160909/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(160909/250000)⟩, ⟨areaIndex (0,1,8),true,(181969/1000000)⟩, ⟨areaIndex (3,4,7),true,(6567/62500)⟩,
   ⟨areaIndex (3,8,9),true,(33301/250000)⟩, ⟨areaIndex (2,3,8),true,(207213/1000000)⟩, ⟨areaIndex (3,7,9),true,(43/320)⟩,
   ⟨areaIndex (2,5,8),false,(579003/1000000)⟩, ⟨areaIndex (1,2,8),false,(61209/100000)⟩, ⟨areaIndex (1,2,5),true,(84653/250000)⟩,
   ⟨areaIndex (1,2,8),true,(286303/1000000)⟩, ⟨areaIndex (1,2,3),true,(84653/250000)⟩, ⟨areaIndex (0,2,8),true,(17881/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[228, 36, 244, 24, 233, 263],⟨areaIndex (0,4,7),false,(160371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 45, 243, 245, 9, 10],⟨areaIndex (1,2,7),true,(50187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 46, 244, 246, 24, 6],⟨areaIndex (2,3,7),true,(145349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 47, 245, 247, 250, 18],⟨areaIndex (2,4,7),true,(26619/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 269, 257],⟨areaIndex (0,1,3),true,(367969/1000000)⟩⟩, .regular ⟨.polynomial 29,[239, 270, 9],⟨areaIndex (0,2,8),false,(598613/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[271, 265, 9],⟨areaIndex (0,3,9),true,(79801/250000)⟩⟩, .regular ⟨.polynomial 39,[5, 259, 249],⟨areaIndex (1,2,8),true,(143187/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 250, 0, 252, 14],⟨areaIndex (1,2,7),true,(20077/200000)⟩⟩, .regular ⟨.polynomial 34,[281, 256, 272, 17, 239],⟨areaIndex (0,2,5),true,(108933/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 275, 246, 33, 252, 277, 10],⟨areaIndex (2,4,8),true,(134663/1000000)⟩⟩, .regular ⟨.polynomial 35,[280, 264, 253, 6, 22, 265, 243],⟨areaIndex (0,7,8),true,(100111/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(100111/1000000)⟩, ⟨areaIndex (2,4,8),true,(134663/1000000)⟩, ⟨areaIndex (0,2,5),true,(108933/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(20077/200000)⟩, ⟨areaIndex (1,2,8),true,(143187/500000)⟩, ⟨areaIndex (0,3,9),true,(79801/250000)⟩,
   ⟨areaIndex (0,2,8),false,(598613/1000000)⟩, ⟨areaIndex (0,1,3),true,(367969/1000000)⟩, ⟨areaIndex (2,4,7),true,(26619/200000)⟩,
   ⟨areaIndex (2,3,7),true,(145349/1000000)⟩, ⟨areaIndex (1,2,7),true,(50187/500000)⟩, ⟨areaIndex (0,4,7),false,(160371/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[279, 49, 251, 2, 277, 259, 215],⟨areaIndex (0,4,8),true,(115073/1000000)⟩⟩, .regular ⟨.polynomial 37,[260, 278, 276, 17, 3, 252, 246],⟨areaIndex (3,5,8),true,(106563/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[283, 2, 256],⟨areaIndex (0,2,8),true,(286111/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 269, 12],⟨areaIndex (1,2,3),true,(169367/500000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 268, 258],⟨areaIndex (1,2,8),true,(57277/200000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (1,2,5),true,(169367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[252, 22, 283, 3, 8, 221],⟨areaIndex (2,5,8),false,(9046/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[13, 261, 7, 288, 12, 267, 22],⟨areaIndex (3,7,9),true,(33597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[19, 256, 8, 7, 43, 271, 17],⟨areaIndex (2,3,8),true,(51809/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[20, 257, 9, 8, 14, 259, 1],⟨areaIndex (3,8,9),true,(66609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[225, 8, 59, 1, 296, 17, 294],⟨areaIndex (0,1,8),true,(18199/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[251, 59, 267, 19, 257, 290, 289],⟨areaIndex (0,3,7),false,(643593/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(643593/1000000)⟩, ⟨areaIndex (0,1,8),true,(18199/100000)⟩, ⟨areaIndex (3,8,9),true,(66609/500000)⟩,
   ⟨areaIndex (2,3,8),true,(51809/250000)⟩, ⟨areaIndex (3,7,9),true,(33597/250000)⟩, ⟨areaIndex (2,5,8),false,(9046/15625)⟩,
   ⟨areaIndex (1,2,5),true,(169367/500000)⟩, ⟨areaIndex (1,2,8),true,(57277/200000)⟩, ⟨areaIndex (1,2,3),true,(169367/500000)⟩,
   ⟨areaIndex (0,2,8),true,(286111/1000000)⟩, ⟨areaIndex (3,5,8),true,(106563/1000000)⟩, ⟨areaIndex (0,4,8),true,(115073/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[252, 60, 268, 20, 257, 287],⟨areaIndex (0,4,7),false,(320721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 69, 267, 269, 7, 8],⟨areaIndex (1,2,7),true,(100417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 70, 268, 270, 48, 5],⟨areaIndex (2,3,7),true,(18171/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 71, 269, 271, 274, 16],⟨areaIndex (2,4,7),true,(66557/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 293, 281],⟨areaIndex (0,1,3),true,(36799/100000)⟩⟩, .regular ⟨.polynomial 29,[263, 294, 8],⟨areaIndex (0,2,8),false,(59859/100000)⟩⟩,
   .regular ⟨.polynomial 30,[295, 289, 8],⟨areaIndex (0,3,9),true,(159609/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 283, 273],⟨areaIndex (1,2,8),true,(286417/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 274, 0, 276, 13],⟨areaIndex (1,2,7),true,(50211/500000)⟩⟩, .regular ⟨.polynomial 34,[305, 280, 296, 15, 263],⟨areaIndex (0,2,5),true,(21789/200000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 299, 270, 57, 276, 301, 10],⟨areaIndex (2,4,8),true,(67337/500000)⟩⟩, .regular ⟨.polynomial 35,[304, 288, 277, 6, 20, 289, 267],⟨areaIndex (0,7,8),true,(20023/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20023/200000)⟩, ⟨areaIndex (2,4,8),true,(67337/500000)⟩, ⟨areaIndex (0,2,5),true,(21789/200000)⟩,
   ⟨areaIndex (1,2,7),true,(50211/500000)⟩, ⟨areaIndex (1,2,8),true,(286417/1000000)⟩, ⟨areaIndex (0,3,9),true,(159609/500000)⟩,
   ⟨areaIndex (0,2,8),false,(59859/100000)⟩, ⟨areaIndex (0,1,3),true,(36799/100000)⟩, ⟨areaIndex (2,4,7),true,(66557/500000)⟩,
   ⟨areaIndex (2,3,7),true,(18171/125000)⟩, ⟨areaIndex (1,2,7),true,(100417/1000000)⟩, ⟨areaIndex (0,4,7),false,(320721/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[303, 73, 275, 2, 301, 283, 239],⟨areaIndex (0,4,8),true,(57537/500000)⟩⟩, .regular ⟨.polynomial 37,[284, 302, 300, 16, 3, 276, 270],⟨areaIndex (3,5,8),true,(53283/500000)⟩⟩,
   .regular ⟨.polynomial 38,[307, 2, 280],⟨areaIndex (0,2,8),true,(57223/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 293, 12],⟨areaIndex (1,2,3),true,(33879/100000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 292, 282],⟨areaIndex (1,2,8),true,(143211/500000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (1,2,5),true,(33879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[276, 21, 307, 3, 8, 245],⟨areaIndex (2,5,8),false,(115783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[13, 285, 7, 312, 12, 291, 21],⟨areaIndex (3,7,9),true,(67197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[19, 280, 8, 7, 67, 295, 17],⟨areaIndex (2,3,8),true,(41449/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[20, 281, 9, 8, 14, 283, 1],⟨areaIndex (3,8,9),true,(16653/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[249, 8, 83, 1, 320, 17, 318],⟨areaIndex (0,1,8),true,(181997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[275, 83, 291, 19, 281, 314, 313],⟨areaIndex (0,3,7),false,(160893/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(160893/250000)⟩, ⟨areaIndex (0,1,8),true,(181997/1000000)⟩, ⟨areaIndex (3,8,9),true,(16653/125000)⟩,
   ⟨areaIndex (2,3,8),true,(41449/200000)⟩, ⟨areaIndex (3,7,9),true,(67197/500000)⟩, ⟨areaIndex (2,5,8),false,(115783/200000)⟩,
   ⟨areaIndex (1,2,5),true,(33879/100000)⟩, ⟨areaIndex (1,2,8),true,(143211/500000)⟩, ⟨areaIndex (1,2,3),true,(33879/100000)⟩,
   ⟨areaIndex (0,2,8),true,(57223/200000)⟩, ⟨areaIndex (3,5,8),true,(53283/500000)⟩, ⟨areaIndex (0,4,8),true,(57537/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 92, 290, 292, 6, 7],⟨areaIndex (1,2,7),true,(100437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 93, 291, 293, 71, 4],⟨areaIndex (2,3,7),true,(4543/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 94, 292, 294, 297, 15],⟨areaIndex (2,4,7),true,(66561/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 316, 304],⟨areaIndex (0,1,3),true,(367997/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[317, 311, 6],⟨areaIndex (0,3,9),true,(39903/125000)⟩⟩, .regular ⟨.polynomial 39,[4, 305, 295],⟨areaIndex (1,2,8),true,(286437/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 296, 0, 298, 11],⟨areaIndex (1,2,7),true,(100439/1000000)⟩⟩, .regular ⟨.polynomial 34,[327, 302, 318, 13, 285],⟨areaIndex (0,2,5),true,(108951/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 321, 93, 4, 2, 322, 290],⟨areaIndex (1,5,8),true,(23109/125000)⟩⟩, .regular ⟨.polynomial 11,[6, 322, 293, 80, 299, 324, 9],⟨areaIndex (2,4,8),true,(3367/25000)⟩⟩,
   .regular ⟨.polynomial 35,[327, 311, 300, 6, 19, 312, 290],⟨areaIndex (0,7,8),true,(100117/1000000)⟩⟩, .regular ⟨.polynomial 43,[315, 303, 61, 17, 313, 306, 262],⟨areaIndex (1,4,7),true,(125483/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(125483/1000000)⟩, ⟨areaIndex (0,7,8),true,(100117/1000000)⟩, ⟨areaIndex (2,4,8),true,(3367/25000)⟩,
   ⟨areaIndex (1,5,8),true,(23109/125000)⟩, ⟨areaIndex (0,2,5),true,(108951/1000000)⟩, ⟨areaIndex (1,2,7),true,(100439/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(286437/1000000)⟩, ⟨areaIndex (0,3,9),true,(39903/125000)⟩, ⟨areaIndex (0,1,3),true,(367997/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(66561/500000)⟩, ⟨areaIndex (2,3,7),true,(4543/31250)⟩, ⟨areaIndex (1,2,7),true,(100437/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[329, 1, 302],⟨areaIndex (0,2,8),true,(286117/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 315, 11],⟨areaIndex (1,2,3),true,(67763/200000)⟩⟩,
   .regular ⟨.polynomial 44,[293, 20, 309],⟨areaIndex (1,4,5),true,(64227/250000)⟩⟩, .regular ⟨.polynomial 41,[8, 315, 305],⟨areaIndex (1,2,8),true,(286439/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (1,2,5),true,(67763/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[299, 20, 330, 4, 9, 268],⟨areaIndex (2,5,8),false,(72363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[297, 15, 6, 11, 338, 10, 329],⟨areaIndex (0,5,7),true,(95579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[295, 103, 311, 16, 2, 4],⟨areaIndex (1,5,7),true,(20477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 112, 310, 312, 3, 4],⟨areaIndex (1,2,7),true,(50223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 113, 311, 313, 316, 11],⟨areaIndex (2,4,7),true,(66563/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(66563/500000)⟩, ⟨areaIndex (1,2,7),true,(50223/500000)⟩, ⟨areaIndex (1,5,7),true,(20477/125000)⟩,
   ⟨areaIndex (0,5,7),true,(95579/1000000)⟩, ⟨areaIndex (2,5,8),false,(72363/125000)⟩, ⟨areaIndex (1,2,5),true,(67763/200000)⟩,
   ⟨areaIndex (1,2,8),true,(286439/1000000)⟩, ⟨areaIndex (1,4,5),true,(64227/250000)⟩, ⟨areaIndex (1,2,3),true,(67763/200000)⟩,
   ⟨areaIndex (0,2,8),true,(286117/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(69771/100000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(39903/125000)⟩, ⟨areaIndex (0,5,7),true,(95579/1000000)⟩, ⟨areaIndex (1,2,3),true,(67763/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(67763/200000)⟩, ⟨areaIndex (1,2,7),true,(50223/500000)⟩,
   ⟨areaIndex (1,2,8),true,(286439/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(20477/125000)⟩,
   ⟨areaIndex (1,5,8),true,(23109/125000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,4,7),true,(66563/500000)⟩, ⟨areaIndex (2,4,8),true,(3367/25000)⟩, ⟨areaIndex (2,4,8),false,(432853/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(14677/50000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(88931/250000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmStage0
