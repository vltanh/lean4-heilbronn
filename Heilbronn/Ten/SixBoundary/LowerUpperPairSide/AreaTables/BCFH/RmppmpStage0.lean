module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpStage0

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(786373165853/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (786373165853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101174621267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 2 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 2 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 3 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 8 0 1 3 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 3 7 0 1 2 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (1,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (4,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 17, 11],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 20, 12],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[47, 22, 41, 32, 11],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 2,[26, 20, 25, 22, 3],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 3,[26, 20, 0, 22, 2],⟨areaIndex (2,3,7),true,(26897/250000)⟩⟩, .regular ⟨.polynomial 4,[45, 16, 38, 25, 11],⟨areaIndex (2,4,8),true,(134797/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[49, 26, 40, 3, 8],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩, .regular ⟨.polynomial 6,[27, 19, 24, 22, 8],⟨areaIndex (4,5,8),true,(11783/125000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 0, 41, 25, 7],⟨areaIndex (0,5,8),true,(102529/1000000)⟩⟩, .regular ⟨.polynomial 8,[32, 0, 24, 46, 31, 42, 9],⟨areaIndex (0,3,8),true,(116417/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 54, 43, 41, 47, 38, 19],⟨areaIndex (1,3,8),true,(99077/1000000)⟩⟩, .regular ⟨.polynomial 10,[29, 0, 27, 38, 28, 37, 16],⟨areaIndex (5,7,8),true,(53203/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(53203/500000)⟩, ⟨areaIndex (1,3,8),true,(99077/1000000)⟩, ⟨areaIndex (0,3,8),true,(116417/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(102529/1000000)⟩, ⟨areaIndex (4,5,8),true,(11783/125000)⟩, ⟨areaIndex (0,2,5),true,(3303/31250)⟩,
   ⟨areaIndex (2,4,8),true,(134797/1000000)⟩, ⟨areaIndex (2,3,7),true,(26897/250000)⟩, ⟨areaIndex (2,3,8),true,(11069/100000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[32, 54, 46, 41, 5, 37, 21],⟨areaIndex (1,5,7),true,(56897/500000)⟩⟩, .regular ⟨.polynomial 12,[53, 25, 46, 35, 50, 28, 20],⟨areaIndex (2,4,8),true,(29663/200000)⟩⟩,
   .regular ⟨.polynomial 13,[37, 2, 29, 30, 36, 24, 14],⟨areaIndex (3,7,8),true,(24329/250000)⟩⟩, .regular ⟨.polynomial 14,[53, 50, 10],⟨areaIndex (0,2,3),true,(73397/250000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 7, 28],⟨areaIndex (0,3,5),true,(155973/500000)⟩⟩, .regular ⟨.polynomial 16,[50, 8, 9],⟨areaIndex (0,4,5),true,(289793/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[47, 44, 13],⟨areaIndex (1,2,3),true,(73397/250000)⟩⟩, .regular ⟨.polynomial 18,[37, 35, 7],⟨areaIndex (2,5,8),true,(146203/500000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 5, 8],⟨areaIndex (3,5,7),true,(148361/500000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(73397/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,2,5),true,(289793/1000000)⟩⟩, .regular ⟨.polynomial 22,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(289793/1000000)⟩, ⟨areaIndex (1,2,5),true,(73397/250000)⟩,
   ⟨areaIndex (3,5,7),true,(148361/500000)⟩, ⟨areaIndex (2,5,8),true,(146203/500000)⟩, ⟨areaIndex (1,2,3),true,(73397/250000)⟩,
   ⟨areaIndex (0,4,5),true,(289793/1000000)⟩, ⟨areaIndex (0,3,5),true,(155973/500000)⟩, ⟨areaIndex (0,2,3),true,(73397/250000)⟩,
   ⟨areaIndex (3,7,8),true,(24329/250000)⟩, ⟨areaIndex (2,4,8),true,(29663/200000)⟩, ⟨areaIndex (1,5,7),true,(56897/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[32, 40, 56, 62, 60, 47, 38],⟨areaIndex (3,4,7),true,(96973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[32, 37, 16, 15, 67, 51, 12],⟨areaIndex (1,7,8),true,(383/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[32, 18, 17, 59, 70, 54, 53],⟨areaIndex (1,3,8),true,(89883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[33, 19, 18, 60, 11, 50, 49],⟨areaIndex (2,3,8),true,(208691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[34, 20, 19, 61, 63, 3, 7],⟨areaIndex (3,7,8),true,(117943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[34, 24, 55, 58, 70, 66, 19],⟨areaIndex (0,7,8),true,(121063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[35, 25, 56, 59, 54, 16, 44],⟨areaIndex (4,7,8),true,(25103/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[34, 47, 5, 60, 59, 54, 45],⟨areaIndex (3,4,7),true,(103599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 11, 50, 27, 77, 76, 75],⟨areaIndex (0,1,7),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 45, 13, 5, 78, 77, 76],⟨areaIndex (0,1,8),true,(111749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 46, 14, 6, 11, 17],⟨areaIndex (0,5,8),true,(130281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[11, 47, 15, 7, 40, 39],⟨areaIndex (1,2,8),false,(669929/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(669929/1000000)⟩, ⟨areaIndex (0,5,8),true,(130281/1000000)⟩, ⟨areaIndex (0,1,8),true,(111749/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(98963/1000000)⟩, ⟨areaIndex (3,4,7),true,(103599/1000000)⟩, ⟨areaIndex (4,7,8),true,(25103/250000)⟩,
   ⟨areaIndex (0,7,8),true,(121063/1000000)⟩, ⟨areaIndex (3,7,8),true,(117943/1000000)⟩, ⟨areaIndex (2,3,8),true,(208691/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(89883/500000)⟩, ⟨areaIndex (1,7,8),true,(383/4000)⟩, ⟨areaIndex (3,4,7),true,(96973/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[12, 48, 16, 8, 14, 63],⟨areaIndex (1,5,8),true,(32841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 49, 17, 9, 60, 37],⟨areaIndex (2,4,8),false,(117199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[14, 50, 18, 10, 14],⟨areaIndex (2,5,8),false,(605309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 51, 19, 11, 59, 54],⟨areaIndex (4,5,8),true,(101141/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[56, 11],⟨areaIndex (2,3,5),true,(717793/1000000)⟩⟩, .regular ⟨.polynomial 24,[57, 10],⟨areaIndex (2,4,5),true,(350131/500000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 12, 58],⟨areaIndex (0,2,8),true,(307063/1000000)⟩⟩, .regular ⟨.polynomial 26,[76, 8, 3],⟨areaIndex (0,4,5),true,(162211/500000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 18, 60],⟨areaIndex (1,2,8),true,(1127/4000)⟩⟩, .regular ⟨.polynomial 28,[18, 8, 57],⟨areaIndex (1,3,5),true,(436971/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[58, 17, 34],⟨areaIndex (3,5,7),true,(317349/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 63, 19, 65, 8],⟨areaIndex (2,3,7),true,(28469/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(28469/200000)⟩, ⟨areaIndex (3,5,7),true,(317349/1000000)⟩, ⟨areaIndex (1,3,5),true,(436971/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(1127/4000)⟩, ⟨areaIndex (0,4,5),true,(162211/500000)⟩, ⟨areaIndex (0,2,8),true,(307063/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350131/500000)⟩, ⟨areaIndex (2,3,5),true,(717793/1000000)⟩, ⟨areaIndex (4,5,8),true,(101141/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(605309/1000000)⟩, ⟨areaIndex (2,4,8),false,(117199/250000)⟩, ⟨areaIndex (1,5,8),true,(32841/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[88, 62, 81, 71, 10],⟨areaIndex (0,3,4),true,(108921/1000000)⟩⟩, .regular ⟨.polynomial 31,[26, 9, 5, 29, 49],⟨areaIndex (0,5,8),true,(140853/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 3, 4, 68, 26],⟨areaIndex (1,5,7),true,(18441/125000)⟩⟩, .regular ⟨.polynomial 33,[29, 63, 5, 31, 27],⟨areaIndex (1,5,8),true,(170977/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 64, 32, 67, 28],⟨areaIndex (4,5,8),true,(12723/125000)⟩⟩, .regular ⟨.polynomial 10,[71, 26, 69, 7, 33, 79, 58],⟨areaIndex (5,7,8),true,(12183/100000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 34, 68, 31, 87, 13, 54],⟨areaIndex (0,3,8),true,(7121/50000)⟩⟩, .regular ⟨.polynomial 35,[83, 73, 23, 33, 81, 13, 31],⟨areaIndex (1,4,7),true,(120411/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[100, 72, 82, 13, 23, 28, 20],⟨areaIndex (0,3,7),true,(47219/500000)⟩⟩, .regular ⟨.polynomial 12,[97, 69, 90, 16, 14, 72, 64],⟨areaIndex (2,4,8),true,(76897/500000)⟩⟩,
   .regular ⟨.polynomial 14,[96, 1, 10],⟨areaIndex (0,2,3),true,(329783/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 9, 71],⟨areaIndex (0,3,5),true,(376273/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(376273/1000000)⟩, ⟨areaIndex (0,2,3),true,(329783/1000000)⟩, ⟨areaIndex (2,4,8),true,(76897/500000)⟩,
   ⟨areaIndex (0,3,7),true,(47219/500000)⟩, ⟨areaIndex (1,4,7),true,(120411/1000000)⟩, ⟨areaIndex (0,3,8),true,(7121/50000)⟩,
   ⟨areaIndex (5,7,8),true,(12183/100000)⟩, ⟨areaIndex (4,5,8),true,(12723/125000)⟩, ⟨areaIndex (1,5,8),true,(170977/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18441/125000)⟩, ⟨areaIndex (0,5,8),true,(140853/1000000)⟩, ⟨areaIndex (0,3,4),true,(108921/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[93, 10, 7],⟨areaIndex (0,4,5),true,(335637/1000000)⟩⟩, .regular ⟨.polynomial 17,[90, 87, 13],⟨areaIndex (1,2,3),true,(65669/200000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 10, 74],⟨areaIndex (1,3,5),true,(443743/1000000)⟩⟩, .regular ⟨.polynomial 18,[81, 79, 9],⟨areaIndex (2,5,8),true,(30783/100000)⟩⟩,
   .regular ⟨.polynomial 19,[76, 35, 10],⟨areaIndex (3,5,7),true,(332773/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(65669/200000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(335637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[73, 14, 17, 100, 111, 95, 4],⟨areaIndex (1,3,8),true,(36627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[74, 15, 18, 101, 35, 12, 17],⟨areaIndex (1,7,8),true,(108677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[75, 16, 19, 102, 10, 92, 28],⟨areaIndex (2,3,8),true,(217989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[76, 17, 20, 103, 13, 38, 5],⟨areaIndex (3,7,8),true,(124667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[76, 23, 97, 100, 37, 28, 16],⟨areaIndex (0,7,8),true,(8877/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(8877/62500)⟩, ⟨areaIndex (3,7,8),true,(124667/1000000)⟩, ⟨areaIndex (2,3,8),true,(217989/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(108677/1000000)⟩, ⟨areaIndex (1,3,8),true,(36627/200000)⟩, ⟨areaIndex (0,2,5),true,(335637/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(65669/200000)⟩, ⟨areaIndex (3,5,7),true,(332773/1000000)⟩, ⟨areaIndex (2,5,8),true,(30783/100000)⟩,
   ⟨areaIndex (1,3,5),true,(443743/1000000)⟩, ⟨areaIndex (1,2,3),true,(65669/200000)⟩, ⟨areaIndex (0,4,5),true,(335637/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[77, 24, 98, 101, 96, 14, 86],⟨areaIndex (4,7,8),true,(50573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[37, 89, 4, 102, 101, 96, 87],⟨areaIndex (3,4,7),true,(6539/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[50, 86, 10, 4, 119, 118, 117],⟨areaIndex (0,1,8),true,(56369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[51, 87, 11, 5, 8, 15],⟨areaIndex (0,5,8),true,(162119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[52, 88, 12, 6, 81, 80],⟨areaIndex (1,2,8),false,(668537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[53, 89, 13, 7, 11, 14],⟨areaIndex (1,5,8),true,(18427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[54, 90, 14, 8, 101, 78],⟨areaIndex (2,4,8),false,(451791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[55, 91, 15, 9, 55],⟨areaIndex (2,5,8),false,(596011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 26, 96, 98, 13, 37],⟨areaIndex (0,2,7),true,(20057/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 27, 97, 99, 15, 36],⟨areaIndex (1,2,7),true,(95197/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[98, 11],⟨areaIndex (2,3,5),true,(724517/1000000)⟩⟩, .regular ⟨.polynomial 24,[99, 10],⟨areaIndex (2,4,5),true,(175249/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(175249/250000)⟩, ⟨areaIndex (2,3,5),true,(724517/1000000)⟩, ⟨areaIndex (1,2,7),true,(95197/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20057/200000)⟩, ⟨areaIndex (2,5,8),false,(596011/1000000)⟩, ⟨areaIndex (2,4,8),false,(451791/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18427/100000)⟩, ⟨areaIndex (1,2,8),false,(668537/1000000)⟩, ⟨areaIndex (0,5,8),true,(162119/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(56369/500000)⟩, ⟨areaIndex (3,4,7),true,(6539/62500)⟩, ⟨areaIndex (4,7,8),true,(50573/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[3, 12, 100],⟨areaIndex (0,2,8),true,(335317/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 9, 97],⟨areaIndex (0,3,5),true,(397539/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 17, 102],⟨areaIndex (1,2,8),true,(148437/500000)⟩⟩, .regular ⟨.polynomial 28,[19, 9, 99],⟨areaIndex (1,3,5),true,(92081/200000)⟩⟩,
   .regular ⟨.polynomial 29,[100, 17, 34],⟨areaIndex (3,5,7),true,(339497/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 105, 4, 107, 9],⟨areaIndex (0,2,7),true,(104693/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 106, 3, 108, 10],⟨areaIndex (1,2,7),true,(97557/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 107, 21, 109, 11],⟨areaIndex (2,3,7),true,(73533/500000)⟩⟩,
   .regular ⟨.polynomial 30,[132, 106, 125, 115, 13],⟨areaIndex (0,3,4),true,(113021/1000000)⟩⟩, .regular ⟨.polynomial 41,[26, 105, 7, 29, 69],⟨areaIndex (0,5,8),true,(169337/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 5, 6, 112, 70],⟨areaIndex (1,5,7),true,(17011/100000)⟩⟩, .regular ⟨.polynomial 33,[29, 107, 7, 31, 71],⟨areaIndex (1,5,8),true,(7597/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(7597/40000)⟩, ⟨areaIndex (1,5,7),true,(17011/100000)⟩, ⟨areaIndex (0,5,8),true,(169337/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(113021/1000000)⟩, ⟨areaIndex (2,3,7),true,(73533/500000)⟩, ⟨areaIndex (1,2,7),true,(97557/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(104693/1000000)⟩, ⟨areaIndex (3,5,7),true,(339497/1000000)⟩, ⟨areaIndex (1,3,5),true,(92081/200000)⟩,
   ⟨areaIndex (1,2,8),true,(148437/500000)⟩, ⟨areaIndex (0,3,5),true,(397539/1000000)⟩, ⟨areaIndex (0,2,8),true,(335317/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[12, 108, 32, 111, 72],⟨areaIndex (4,5,8),true,(1293/12500)⟩⟩, .regular ⟨.polynomial 10,[115, 29, 113, 9, 33, 123, 102],⟨areaIndex (5,7,8),true,(127489/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 34, 112, 31, 131, 15, 98],⟨areaIndex (0,3,8),true,(151303/1000000)⟩⟩, .regular ⟨.polynomial 35,[127, 117, 25, 33, 125, 15, 75],⟨areaIndex (1,4,7),true,(31207/250000)⟩⟩,
   .regular ⟨.polynomial 36,[144, 116, 126, 15, 67, 30, 23],⟨areaIndex (0,3,7),true,(49971/500000)⟩⟩, .regular ⟨.polynomial 12,[141, 113, 134, 18, 16, 116, 108],⟨areaIndex (2,4,8),true,(15749/100000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 1, 10],⟨areaIndex (0,2,3),true,(351701/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 31, 119],⟨areaIndex (0,2,8),true,(13589/40000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 10, 116],⟨areaIndex (0,3,5),true,(10341/25000)⟩⟩, .regular ⟨.polynomial 16,[138, 11, 8],⟨areaIndex (0,4,5),true,(365777/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 132, 14],⟨areaIndex (1,2,3),true,(337623/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 38, 123],⟨areaIndex (1,2,8),true,(149617/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(149617/500000)⟩, ⟨areaIndex (1,2,3),true,(337623/1000000)⟩, ⟨areaIndex (0,4,5),true,(365777/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(10341/25000)⟩, ⟨areaIndex (0,2,8),true,(13589/40000)⟩, ⟨areaIndex (0,2,3),true,(351701/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(15749/100000)⟩, ⟨areaIndex (0,3,7),true,(49971/500000)⟩, ⟨areaIndex (1,4,7),true,(31207/250000)⟩,
   ⟨areaIndex (0,3,8),true,(151303/1000000)⟩, ⟨areaIndex (5,7,8),true,(127489/1000000)⟩, ⟨areaIndex (4,5,8),true,(1293/12500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[40, 12, 120],⟨areaIndex (1,3,5),true,(23303/50000)⟩⟩, .regular ⟨.polynomial 18,[127, 125, 11],⟨areaIndex (2,5,8),true,(313489/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[122, 39, 12],⟨areaIndex (3,5,7),true,(86289/250000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(337623/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(365777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[119, 16, 19, 146, 157, 141, 4],⟨areaIndex (1,3,8),true,(185819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[120, 17, 20, 147, 81, 14, 19],⟨areaIndex (1,7,8),true,(22627/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[121, 18, 21, 148, 12, 138, 32],⟨areaIndex (2,3,8),true,(27771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[122, 19, 22, 149, 15, 42, 5],⟨areaIndex (3,7,8),true,(26071/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[122, 25, 143, 26, 42, 13, 18],⟨areaIndex (0,7,8),true,(4643/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[123, 26, 144, 27, 142, 16, 132],⟨areaIndex (4,7,8),true,(50821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[42, 135, 4, 28, 147, 142, 133],⟨areaIndex (3,4,7),true,(52409/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(52409/500000)⟩, ⟨areaIndex (4,7,8),true,(50821/500000)⟩, ⟨areaIndex (0,7,8),true,(4643/31250)⟩,
   ⟨areaIndex (3,7,8),true,(26071/200000)⟩, ⟨areaIndex (2,3,8),true,(27771/125000)⟩, ⟨areaIndex (1,7,8),true,(22627/200000)⟩,
   ⟨areaIndex (1,3,8),true,(185819/1000000)⟩, ⟨areaIndex (0,2,5),true,(365777/1000000)⟩, ⟨areaIndex (1,2,5),true,(337623/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(86289/250000)⟩, ⟨areaIndex (2,5,8),true,(313489/1000000)⟩, ⟨areaIndex (1,3,5),true,(23303/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[96, 132, 10, 4, 165, 164, 163],⟨areaIndex (0,1,8),true,(113101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[97, 133, 11, 5, 8, 16],⟨areaIndex (0,5,8),true,(22559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[98, 134, 12, 6, 127, 126],⟨areaIndex (1,2,8),false,(334013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[99, 135, 13, 7, 11, 14],⟨areaIndex (1,5,8),true,(24463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[100, 136, 14, 8, 147, 124],⟨areaIndex (2,4,8),false,(445551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[101, 137, 15, 9, 101],⟨areaIndex (2,5,8),false,(73979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 28, 142, 144, 13, 22],⟨areaIndex (0,2,7),true,(55431/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 29, 143, 145, 15, 19],⟨areaIndex (1,2,7),true,(4003/40000)⟩⟩,
   .regular ⟨.polynomial 23,[144, 11],⟨areaIndex (2,3,5),true,(146041/200000)⟩⟩, .regular ⟨.polynomial 24,[145, 10],⟨areaIndex (2,4,5),true,(175373/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 12, 146],⟨areaIndex (0,2,8),true,(176219/500000)⟩⟩, .regular ⟨.polynomial 38,[32, 9, 143],⟨areaIndex (0,3,5),true,(16991/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(16991/40000)⟩, ⟨areaIndex (0,2,8),true,(176219/500000)⟩, ⟨areaIndex (2,4,5),true,(175373/250000)⟩,
   ⟨areaIndex (2,3,5),true,(146041/200000)⟩, ⟨areaIndex (1,2,7),true,(4003/40000)⟩, ⟨areaIndex (0,2,7),true,(55431/500000)⟩,
   ⟨areaIndex (2,5,8),false,(73979/125000)⟩, ⟨areaIndex (2,4,8),false,(445551/1000000)⟩, ⟨areaIndex (1,5,8),true,(24463/125000)⟩,
   ⟨areaIndex (1,2,8),false,(334013/500000)⟩, ⟨areaIndex (0,5,8),true,(22559/125000)⟩, ⟨areaIndex (0,1,8),true,(113101/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[4, 17, 148],⟨areaIndex (1,2,8),true,(30621/100000)⟩⟩, .regular ⟨.polynomial 28,[19, 9, 145],⟨areaIndex (1,3,5),true,(474523/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[146, 17, 36],⟨areaIndex (3,5,7),true,(87711/250000)⟩⟩, .regular ⟨.polynomial 39,[22, 151, 4, 153, 9],⟨areaIndex (0,2,7),true,(112859/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 152, 3, 154, 10],⟨areaIndex (1,2,7),true,(101171/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 153, 21, 155, 11],⟨areaIndex (2,3,7),true,(29931/200000)⟩⟩,
   .regular ⟨.polynomial 30,[178, 152, 171, 161, 13],⟨areaIndex (0,3,4),true,(28651/250000)⟩⟩, .regular ⟨.polynomial 41,[26, 151, 7, 29, 115],⟨areaIndex (0,5,8),true,(184321/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 5, 6, 158, 116],⟨areaIndex (1,5,7),true,(89627/500000)⟩⟩, .regular ⟨.polynomial 33,[29, 153, 7, 31, 117],⟨areaIndex (1,5,8),true,(198629/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 154, 32, 157, 118],⟨areaIndex (4,5,8),true,(104071/1000000)⟩⟩, .regular ⟨.polynomial 10,[161, 29, 159, 9, 33, 169, 148],⟨areaIndex (5,7,8),true,(65249/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(65249/500000)⟩, ⟨areaIndex (4,5,8),true,(104071/1000000)⟩, ⟨areaIndex (1,5,8),true,(198629/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(89627/500000)⟩, ⟨areaIndex (0,5,8),true,(184321/1000000)⟩, ⟨areaIndex (0,3,4),true,(28651/250000)⟩,
   ⟨areaIndex (2,3,7),true,(29931/200000)⟩, ⟨areaIndex (1,2,7),true,(101171/1000000)⟩, ⟨areaIndex (0,2,7),true,(112859/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(87711/250000)⟩, ⟨areaIndex (1,3,5),true,(474523/1000000)⟩, ⟨areaIndex (1,2,8),true,(30621/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[5, 34, 158, 31, 177, 15, 144],⟨areaIndex (0,3,8),true,(156371/1000000)⟩⟩, .regular ⟨.polynomial 35,[173, 163, 25, 33, 171, 15, 121],⟨areaIndex (1,4,7),true,(126021/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[186, 158, 179, 17, 15, 161, 153],⟨areaIndex (2,4,8),true,(1599/10000)⟩⟩, .regular ⟨.polynomial 44,[192, 12, 34, 173, 190, 9, 151],⟨areaIndex (0,3,7),true,(51917/500000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 0, 10],⟨areaIndex (0,2,3),true,(91587/250000)⟩⟩, .regular ⟨.polynomial 42,[13, 31, 165],⟨areaIndex (0,2,8),true,(70887/200000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 10, 162],⟨areaIndex (0,3,5),true,(108423/250000)⟩⟩, .regular ⟨.polynomial 16,[184, 11, 8],⟨areaIndex (0,4,5),true,(23837/62500)⟩⟩,
   .regular ⟨.polynomial 17,[15, 178, 14],⟨areaIndex (1,2,3),true,(171913/500000)⟩⟩, .regular ⟨.polynomial 43,[16, 38, 169],⟨areaIndex (1,2,8),true,(153653/500000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 12, 166],⟨areaIndex (1,3,5),true,(59681/125000)⟩⟩, .regular ⟨.polynomial 18,[173, 171, 11],⟨areaIndex (2,5,8),true,(158249/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(158249/500000)⟩, ⟨areaIndex (1,3,5),true,(59681/125000)⟩, ⟨areaIndex (1,2,8),true,(153653/500000)⟩,
   ⟨areaIndex (1,2,3),true,(171913/500000)⟩, ⟨areaIndex (0,4,5),true,(23837/62500)⟩, ⟨areaIndex (0,3,5),true,(108423/250000)⟩,
   ⟨areaIndex (0,2,8),true,(70887/200000)⟩, ⟨areaIndex (0,2,3),true,(91587/250000)⟩, ⟨areaIndex (0,3,7),true,(51917/500000)⟩,
   ⟨areaIndex (2,4,8),true,(1599/10000)⟩, ⟨areaIndex (1,4,7),true,(126021/1000000)⟩, ⟨areaIndex (0,3,8),true,(156371/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[168, 39, 12],⟨areaIndex (3,5,7),true,(353853/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(171913/500000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(23837/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[165, 16, 19, 192, 203, 187, 4],⟨areaIndex (1,3,8),true,(187187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[166, 17, 20, 193, 127, 14, 19],⟨areaIndex (1,7,8),true,(57507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[167, 18, 21, 194, 12, 184, 32],⟨areaIndex (2,3,8),true,(56251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[168, 19, 22, 195, 14, 42, 5],⟨areaIndex (3,7,8),true,(67017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[168, 25, 189, 26, 42, 13, 18],⟨areaIndex (0,7,8),true,(151749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[169, 26, 190, 27, 188, 17, 178],⟨areaIndex (4,7,8),true,(25491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[42, 181, 4, 28, 193, 188, 179],⟨areaIndex (3,4,7),true,(52449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[142, 178, 10, 4, 211, 210, 209],⟨areaIndex (0,1,8),true,(56647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[143, 179, 11, 5, 8, 16],⟨areaIndex (0,5,8),true,(190443/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(190443/1000000)⟩, ⟨areaIndex (0,1,8),true,(56647/500000)⟩, ⟨areaIndex (3,4,7),true,(52449/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25491/250000)⟩, ⟨areaIndex (0,7,8),true,(151749/1000000)⟩, ⟨areaIndex (3,7,8),true,(67017/500000)⟩,
   ⟨areaIndex (2,3,8),true,(56251/250000)⟩, ⟨areaIndex (1,7,8),true,(57507/500000)⟩, ⟨areaIndex (1,3,8),true,(187187/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(23837/62500)⟩, ⟨areaIndex (1,2,5),true,(171913/500000)⟩, ⟨areaIndex (3,5,7),true,(353853/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[144, 180, 12, 6, 173, 172],⟨areaIndex (1,2,8),false,(333877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[145, 181, 13, 7, 11, 14],⟨areaIndex (1,5,8),true,(10093/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[146, 182, 14, 8, 193, 170],⟨areaIndex (2,4,8),false,(221117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[147, 183, 15, 9, 147],⟨areaIndex (2,5,8),false,(147249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 28, 188, 190, 13, 22],⟨areaIndex (0,2,7),true,(116183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 29, 189, 191, 15, 19],⟨areaIndex (1,2,7),true,(102811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 30, 190, 192, 45, 12],⟨areaIndex (2,3,7),true,(150823/1000000)⟩⟩, .regular ⟨.polynomial 23,[191, 12],⟨areaIndex (2,3,5),true,(183471/250000)⟩⟩,
   .regular ⟨.polynomial 24,[192, 11],⟨areaIndex (2,4,5),true,(350907/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 29, 2],⟨areaIndex (0,2,3),true,(9271/25000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 14, 194],⟨areaIndex (0,2,8),true,(90233/250000)⟩⟩, .regular ⟨.polynomial 38,[34, 11, 191],⟨areaIndex (0,3,5),true,(219907/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(219907/500000)⟩, ⟨areaIndex (0,2,8),true,(90233/250000)⟩, ⟨areaIndex (0,2,3),true,(9271/25000)⟩,
   ⟨areaIndex (2,4,5),true,(350907/500000)⟩, ⟨areaIndex (2,3,5),true,(183471/250000)⟩, ⟨areaIndex (2,3,7),true,(150823/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(102811/1000000)⟩, ⟨areaIndex (0,2,7),true,(116183/1000000)⟩, ⟨areaIndex (2,5,8),false,(147249/250000)⟩,
   ⟨areaIndex (2,4,8),false,(221117/500000)⟩, ⟨areaIndex (1,5,8),true,(10093/50000)⟩, ⟨areaIndex (1,2,8),false,(333877/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[6, 19, 196],⟨areaIndex (1,2,8),true,(12433/40000)⟩⟩, .regular ⟨.polynomial 28,[21, 11, 193],⟨areaIndex (1,3,5),true,(482047/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[194, 19, 38],⟨areaIndex (3,5,7),true,(89383/250000)⟩⟩, .regular ⟨.polynomial 39,[24, 199, 4, 201, 11],⟨areaIndex (0,2,7),true,(117209/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 200, 3, 202, 12],⟨areaIndex (1,2,7),true,(51683/500000)⟩⟩, .regular ⟨.polynomial 3,[9, 201, 23, 203, 13],⟨areaIndex (2,3,7),true,(37851/250000)⟩⟩,
   .regular ⟨.polynomial 30,[226, 200, 219, 209, 15],⟨areaIndex (0,3,4),true,(14433/125000)⟩⟩, .regular ⟨.polynomial 41,[28, 199, 7, 31, 163],⟨areaIndex (0,5,8),true,(192579/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 5, 6, 206, 164],⟨areaIndex (1,5,7),true,(578/3125)⟩⟩, .regular ⟨.polynomial 33,[31, 201, 7, 33, 165],⟨areaIndex (1,5,8),true,(25433/125000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 202, 34, 205, 166],⟨areaIndex (4,5,8),true,(104413/1000000)⟩⟩, .regular ⟨.polynomial 10,[209, 31, 207, 9, 35, 217, 196],⟨areaIndex (5,7,8),true,(132093/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(132093/1000000)⟩, ⟨areaIndex (4,5,8),true,(104413/1000000)⟩, ⟨areaIndex (1,5,8),true,(25433/125000)⟩,
   ⟨areaIndex (1,5,7),true,(578/3125)⟩, ⟨areaIndex (0,5,8),true,(192579/1000000)⟩, ⟨areaIndex (0,3,4),true,(14433/125000)⟩,
   ⟨areaIndex (2,3,7),true,(37851/250000)⟩, ⟨areaIndex (1,2,7),true,(51683/500000)⟩, ⟨areaIndex (0,2,7),true,(117209/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(89383/250000)⟩, ⟨areaIndex (1,3,5),true,(482047/1000000)⟩, ⟨areaIndex (1,2,8),true,(12433/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[5, 36, 206, 33, 225, 16, 192],⟨areaIndex (0,3,8),true,(79553/500000)⟩⟩, .regular ⟨.polynomial 35,[221, 211, 27, 35, 219, 16, 169],⟨areaIndex (1,4,7),true,(126801/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[239, 11, 35, 220, 237, 8, 198],⟨areaIndex (0,3,7),true,(106717/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 4, 19, 228, 36, 209, 202],⟨areaIndex (2,4,8),true,(161839/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 1, 10],⟨areaIndex (0,2,3),true,(37533/100000)⟩⟩, .regular ⟨.polynomial 42,[13, 33, 213],⟨areaIndex (0,2,8),true,(180979/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 10, 210],⟨areaIndex (0,3,5),true,(88937/200000)⟩⟩, .regular ⟨.polynomial 16,[232, 11, 8],⟨areaIndex (0,4,5),true,(48749/125000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 226, 14],⟨areaIndex (1,2,3),true,(34777/100000)⟩⟩, .regular ⟨.polynomial 43,[16, 40, 217],⟨areaIndex (1,2,8),true,(15569/50000)⟩⟩,
   .regular ⟨.polynomial 37,[42, 12, 214],⟨areaIndex (1,3,5),true,(483651/1000000)⟩⟩, .regular ⟨.polynomial 18,[221, 219, 11],⟨areaIndex (2,5,8),true,(318093/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(318093/1000000)⟩, ⟨areaIndex (1,3,5),true,(483651/1000000)⟩, ⟨areaIndex (1,2,8),true,(15569/50000)⟩,
   ⟨areaIndex (1,2,3),true,(34777/100000)⟩, ⟨areaIndex (0,4,5),true,(48749/125000)⟩, ⟨areaIndex (0,3,5),true,(88937/200000)⟩,
   ⟨areaIndex (0,2,8),true,(180979/500000)⟩, ⟨areaIndex (0,2,3),true,(37533/100000)⟩, ⟨areaIndex (2,4,8),true,(161839/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(106717/1000000)⟩, ⟨areaIndex (1,4,7),true,(126801/1000000)⟩, ⟨areaIndex (0,3,8),true,(79553/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 19,[216, 41, 12],⟨areaIndex (3,5,7),true,(359127/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(34777/100000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(48749/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[213, 16, 19, 240, 251, 235, 4],⟨areaIndex (1,3,8),true,(187933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[214, 17, 20, 241, 175, 14, 19],⟨areaIndex (1,7,8),true,(116179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[215, 18, 21, 242, 12, 232, 33],⟨areaIndex (2,3,8),true,(226763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[216, 19, 22, 243, 15, 44, 5],⟨areaIndex (3,7,8),true,(67807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[216, 25, 237, 26, 44, 13, 18],⟨areaIndex (0,7,8),true,(153439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[217, 26, 238, 27, 236, 16, 226],⟨areaIndex (4,7,8),true,(6389/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 229, 4, 28, 241, 236, 227],⟨areaIndex (3,4,7),true,(26237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[190, 226, 10, 4, 259, 258, 257],⟨areaIndex (0,1,8),true,(113397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[191, 227, 11, 5, 8, 16],⟨areaIndex (0,5,8),true,(195943/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(195943/1000000)⟩, ⟨areaIndex (0,1,8),true,(113397/1000000)⟩, ⟨areaIndex (3,4,7),true,(26237/250000)⟩,
   ⟨areaIndex (4,7,8),true,(6389/62500)⟩, ⟨areaIndex (0,7,8),true,(153439/1000000)⟩, ⟨areaIndex (3,7,8),true,(67807/500000)⟩,
   ⟨areaIndex (2,3,8),true,(226763/1000000)⟩, ⟨areaIndex (1,7,8),true,(116179/1000000)⟩, ⟨areaIndex (1,3,8),true,(187933/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48749/125000)⟩, ⟨areaIndex (1,2,5),true,(34777/100000)⟩, ⟨areaIndex (3,5,7),true,(359127/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[192, 228, 12, 6, 221, 220],⟨areaIndex (1,2,8),false,(66761/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[193, 229, 13, 7, 11, 14],⟨areaIndex (1,5,8),true,(205279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[194, 230, 14, 8, 241, 218],⟨areaIndex (2,4,8),false,(17619/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[195, 231, 15, 9, 195],⟨areaIndex (2,5,8),false,(587237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 28, 236, 238, 13, 22],⟨areaIndex (0,2,7),true,(23817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 29, 237, 239, 15, 19],⟨areaIndex (1,2,7),true,(26097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 30, 238, 240, 46, 12],⟨areaIndex (2,3,7),true,(19017/125000)⟩⟩, .regular ⟨.polynomial 23,[239, 12],⟨areaIndex (2,3,5),true,(91933/125000)⟩⟩,
   .regular ⟨.polynomial 24,[240, 11],⟨areaIndex (2,4,5),true,(351037/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 30, 2],⟨areaIndex (0,2,3),true,(188969/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 14, 242],⟨areaIndex (0,2,8),true,(91381/250000)⟩⟩, .regular ⟨.polynomial 38,[34, 11, 239],⟨areaIndex (0,3,5),true,(448049/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(448049/1000000)⟩, ⟨areaIndex (0,2,8),true,(91381/250000)⟩, ⟨areaIndex (0,2,3),true,(188969/500000)⟩,
   ⟨areaIndex (2,4,5),true,(351037/500000)⟩, ⟨areaIndex (2,3,5),true,(91933/125000)⟩, ⟨areaIndex (2,3,7),true,(19017/125000)⟩,
   ⟨areaIndex (1,2,7),true,(26097/250000)⟩, ⟨areaIndex (0,2,7),true,(23817/200000)⟩, ⟨areaIndex (2,5,8),false,(587237/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(17619/40000)⟩, ⟨areaIndex (1,5,8),true,(205279/1000000)⟩, ⟨areaIndex (1,2,8),false,(66761/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[6, 19, 244],⟨areaIndex (1,2,8),true,(313567/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 11, 241],⟨areaIndex (1,3,5),true,(121553/250000)⟩⟩,
   .regular ⟨.polynomial 29,[242, 19, 38],⟨areaIndex (3,5,7),true,(360707/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 247, 4, 249, 11],⟨areaIndex (0,2,7),true,(2393/20000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 248, 3, 250, 12],⟨areaIndex (1,2,7),true,(20947/200000)⟩⟩, .regular ⟨.polynomial 3,[9, 249, 23, 251, 13],⟨areaIndex (2,3,7),true,(76193/500000)⟩⟩,
   .regular ⟨.polynomial 30,[274, 248, 267, 257, 15],⟨areaIndex (0,3,4),true,(4637/40000)⟩⟩, .regular ⟨.polynomial 41,[28, 247, 7, 31, 211],⟨areaIndex (0,5,8),true,(98561/500000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 5, 6, 254, 212],⟨areaIndex (1,5,7),true,(188159/1000000)⟩⟩, .regular ⟨.polynomial 33,[31, 249, 7, 33, 213],⟨areaIndex (1,5,8),true,(206177/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 250, 34, 253, 214],⟨areaIndex (4,5,8),true,(104603/1000000)⟩⟩, .regular ⟨.polynomial 10,[257, 31, 255, 9, 35, 265, 244],⟨areaIndex (5,7,8),true,(26593/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26593/200000)⟩, ⟨areaIndex (4,5,8),true,(104603/1000000)⟩, ⟨areaIndex (1,5,8),true,(206177/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(188159/1000000)⟩, ⟨areaIndex (0,5,8),true,(98561/500000)⟩, ⟨areaIndex (0,3,4),true,(4637/40000)⟩,
   ⟨areaIndex (2,3,7),true,(76193/500000)⟩, ⟨areaIndex (1,2,7),true,(20947/200000)⟩, ⟨areaIndex (0,2,7),true,(2393/20000)⟩,
   ⟨areaIndex (3,5,7),true,(360707/1000000)⟩, ⟨areaIndex (1,3,5),true,(121553/250000)⟩, ⟨areaIndex (1,2,8),true,(313567/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[5, 36, 254, 33, 273, 16, 240],⟨areaIndex (0,3,8),true,(32111/200000)⟩⟩, .regular ⟨.polynomial 35,[269, 259, 27, 35, 267, 16, 217],⟨areaIndex (1,4,7),true,(127303/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[287, 11, 35, 268, 285, 8, 246],⟨areaIndex (0,3,7),true,(108247/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 4, 19, 276, 36, 257, 250],⟨areaIndex (2,4,8),true,(163839/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 1, 10],⟨areaIndex (0,2,3),true,(380283/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 33, 261],⟨areaIndex (0,2,8),true,(366089/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 10, 258],⟨areaIndex (0,3,5),true,(450677/1000000)⟩⟩, .regular ⟨.polynomial 16,[280, 11, 8],⟨areaIndex (0,4,5),true,(15789/40000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 274, 14],⟨areaIndex (1,2,3),true,(350121/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 40, 265],⟨areaIndex (1,2,8),true,(156957/500000)⟩⟩,
   .regular ⟨.polynomial 37,[42, 12, 262],⟨areaIndex (1,3,5),true,(48711/100000)⟩⟩, .regular ⟨.polynomial 18,[269, 267, 11],⟨areaIndex (2,5,8),true,(63793/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63793/200000)⟩, ⟨areaIndex (1,3,5),true,(48711/100000)⟩, ⟨areaIndex (1,2,8),true,(156957/500000)⟩,
   ⟨areaIndex (1,2,3),true,(350121/1000000)⟩, ⟨areaIndex (0,4,5),true,(15789/40000)⟩, ⟨areaIndex (0,3,5),true,(450677/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(366089/1000000)⟩, ⟨areaIndex (0,2,3),true,(380283/1000000)⟩, ⟨areaIndex (2,4,8),true,(163839/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(108247/1000000)⟩, ⟨areaIndex (1,4,7),true,(127303/1000000)⟩, ⟨areaIndex (0,3,8),true,(32111/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[264, 41, 12],⟨areaIndex (3,5,7),true,(361579/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(350121/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(15789/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[261, 16, 19, 288, 299, 283, 4],⟨areaIndex (1,3,8),true,(47087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[262, 17, 20, 289, 223, 14, 19],⟨areaIndex (1,7,8),true,(116853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[263, 18, 21, 290, 12, 280, 33],⟨areaIndex (2,3,8),true,(227683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[264, 19, 22, 291, 15, 44, 5],⟨areaIndex (3,7,8),true,(17019/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[264, 25, 285, 26, 44, 13, 18],⟨areaIndex (0,7,8),true,(19297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[265, 26, 286, 27, 284, 16, 274],⟨areaIndex (4,7,8),true,(25623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 277, 4, 28, 289, 284, 275],⟨areaIndex (3,4,7),true,(6561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[238, 274, 10, 4, 307, 306, 305],⟨areaIndex (0,1,8),true,(28363/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[239, 275, 11, 5, 8, 16],⟨areaIndex (0,5,8),true,(198963/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(198963/1000000)⟩, ⟨areaIndex (0,1,8),true,(28363/250000)⟩, ⟨areaIndex (3,4,7),true,(6561/62500)⟩,
   ⟨areaIndex (4,7,8),true,(25623/250000)⟩, ⟨areaIndex (0,7,8),true,(19297/125000)⟩, ⟨areaIndex (3,7,8),true,(17019/125000)⟩,
   ⟨areaIndex (2,3,8),true,(227683/1000000)⟩, ⟨areaIndex (1,7,8),true,(116853/1000000)⟩, ⟨areaIndex (1,3,8),true,(47087/250000)⟩,
   ⟨areaIndex (0,2,5),true,(15789/40000)⟩, ⟨areaIndex (1,2,5),true,(350121/1000000)⟩, ⟨areaIndex (3,5,7),true,(361579/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[240, 276, 12, 6, 269, 268],⟨areaIndex (1,2,8),false,(667531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[241, 277, 13, 7, 11, 14],⟨areaIndex (1,5,8),true,(103601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[242, 278, 14, 8, 289, 266],⟨areaIndex (2,4,8),false,(219757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[243, 279, 15, 9, 243],⟨areaIndex (2,5,8),false,(586317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 28, 284, 286, 13, 22],⟨areaIndex (0,2,7),true,(60339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 29, 285, 287, 15, 19],⟨areaIndex (1,2,7),true,(105327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 30, 286, 288, 46, 12],⟨areaIndex (2,3,7),true,(152771/1000000)⟩⟩, .regular ⟨.polynomial 23,[287, 12],⟨areaIndex (2,3,5),true,(368001/500000)⟩⟩,
   .regular ⟨.polynomial 24,[288, 11],⟨areaIndex (2,4,5),true,(351171/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 30, 2],⟨areaIndex (0,2,3),true,(5964/15625)⟩⟩,
   .regular ⟨.polynomial 25,[5, 14, 290],⟨areaIndex (0,2,8),true,(184027/500000)⟩⟩, .regular ⟨.polynomial 38,[34, 11, 287],⟨areaIndex (0,3,5),true,(226259/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(226259/500000)⟩, ⟨areaIndex (0,2,8),true,(184027/500000)⟩, ⟨areaIndex (0,2,3),true,(5964/15625)⟩,
   ⟨areaIndex (2,4,5),true,(351171/500000)⟩, ⟨areaIndex (2,3,5),true,(368001/500000)⟩, ⟨areaIndex (2,3,7),true,(152771/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(105327/1000000)⟩, ⟨areaIndex (0,2,7),true,(60339/500000)⟩, ⟨areaIndex (2,5,8),false,(586317/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(219757/500000)⟩, ⟨areaIndex (1,5,8),true,(103601/500000)⟩, ⟨areaIndex (1,2,8),false,(667531/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[6, 19, 292],⟨areaIndex (1,2,8),true,(15759/50000)⟩⟩, .regular ⟨.polynomial 28,[21, 11, 289],⟨areaIndex (1,3,5),true,(9771/20000)⟩⟩,
   .regular ⟨.polynomial 29,[290, 19, 38],⟨areaIndex (3,5,7),true,(362117/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 295, 4, 297, 11],⟨areaIndex (0,2,7),true,(120989/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 296, 3, 298, 12],⟨areaIndex (1,2,7),true,(13191/125000)⟩⟩, .regular ⟨.polynomial 3,[9, 297, 23, 299, 13],⟨areaIndex (2,3,7),true,(152857/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[322, 296, 315, 305, 15],⟨areaIndex (0,3,4),true,(58089/500000)⟩⟩, .regular ⟨.polynomial 41,[28, 295, 7, 31, 259],⟨areaIndex (0,5,8),true,(19961/100000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 5, 6, 302, 260],⟨areaIndex (1,5,7),true,(94939/500000)⟩⟩, .regular ⟨.polynomial 33,[31, 297, 7, 33, 261],⟨areaIndex (1,5,8),true,(51927/250000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 298, 34, 301, 262],⟨areaIndex (4,5,8),true,(1309/12500)⟩⟩, .regular ⟨.polynomial 10,[305, 31, 303, 9, 35, 313, 292],⟨areaIndex (5,7,8),true,(133451/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(133451/1000000)⟩, ⟨areaIndex (4,5,8),true,(1309/12500)⟩, ⟨areaIndex (1,5,8),true,(51927/250000)⟩,
   ⟨areaIndex (1,5,7),true,(94939/500000)⟩, ⟨areaIndex (0,5,8),true,(19961/100000)⟩, ⟨areaIndex (0,3,4),true,(58089/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152857/1000000)⟩, ⟨areaIndex (1,2,7),true,(13191/125000)⟩, ⟨areaIndex (0,2,7),true,(120989/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(362117/1000000)⟩, ⟨areaIndex (1,3,5),true,(9771/20000)⟩, ⟨areaIndex (1,2,8),true,(15759/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[5, 36, 302, 33, 321, 16, 288],⟨areaIndex (0,3,8),true,(80659/500000)⟩⟩, .regular ⟨.polynomial 35,[317, 307, 27, 35, 315, 16, 265],⟨areaIndex (1,4,7),true,(63807/500000)⟩⟩,
   .regular ⟨.polynomial 44,[335, 11, 35, 316, 333, 8, 294],⟨areaIndex (0,3,7),true,(109039/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 4, 19, 324, 36, 305, 298],⟨areaIndex (2,4,8),true,(164893/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 1, 10],⟨areaIndex (0,2,3),true,(76577/200000)⟩⟩, .regular ⟨.polynomial 42,[13, 33, 309],⟨areaIndex (0,2,8),true,(73673/200000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 10, 306],⟨areaIndex (0,3,5),true,(56741/125000)⟩⟩, .regular ⟨.polynomial 16,[328, 11, 8],⟨areaIndex (0,4,5),true,(39733/100000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 322, 14],⟨areaIndex (1,2,3),true,(70277/200000)⟩⟩, .regular ⟨.polynomial 43,[16, 40, 313],⟨areaIndex (1,2,8),true,(315381/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[42, 12, 310],⟨areaIndex (1,3,5),true,(15283/31250)⟩⟩, .regular ⟨.polynomial 18,[317, 315, 11],⟨areaIndex (2,5,8),true,(319451/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(319451/1000000)⟩, ⟨areaIndex (1,3,5),true,(15283/31250)⟩, ⟨areaIndex (1,2,8),true,(315381/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(70277/200000)⟩, ⟨areaIndex (0,4,5),true,(39733/100000)⟩, ⟨areaIndex (0,3,5),true,(56741/125000)⟩,
   ⟨areaIndex (0,2,8),true,(73673/200000)⟩, ⟨areaIndex (0,2,3),true,(76577/200000)⟩, ⟨areaIndex (2,4,8),true,(164893/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(109039/1000000)⟩, ⟨areaIndex (1,4,7),true,(63807/500000)⟩, ⟨areaIndex (0,3,8),true,(80659/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 19,[312, 41, 12],⟨areaIndex (3,5,7),true,(362603/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(70277/200000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(39733/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[309, 16, 19, 336, 347, 331, 4],⟨areaIndex (1,3,8),true,(94291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[310, 17, 20, 337, 271, 14, 19],⟨areaIndex (1,7,8),true,(11723/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[311, 18, 21, 338, 12, 328, 33],⟨areaIndex (2,3,8),true,(114069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[312, 19, 22, 339, 15, 44, 5],⟨areaIndex (3,7,8),true,(136403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[312, 25, 333, 26, 44, 13, 18],⟨areaIndex (0,7,8),true,(15489/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[313, 26, 334, 27, 332, 16, 322],⟨areaIndex (4,7,8),true,(51317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 325, 4, 28, 337, 332, 323],⟨areaIndex (3,4,7),true,(3281/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[286, 322, 10, 4, 355, 354, 353],⟨areaIndex (0,1,8),true,(28371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[287, 323, 11, 5, 8, 16],⟨areaIndex (0,5,8),true,(25077/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(25077/125000)⟩, ⟨areaIndex (0,1,8),true,(28371/250000)⟩, ⟨areaIndex (3,4,7),true,(3281/31250)⟩,
   ⟨areaIndex (4,7,8),true,(51317/500000)⟩, ⟨areaIndex (0,7,8),true,(15489/100000)⟩, ⟨areaIndex (3,7,8),true,(136403/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114069/500000)⟩, ⟨areaIndex (1,7,8),true,(11723/100000)⟩, ⟨areaIndex (1,3,8),true,(94291/500000)⟩,
   ⟨areaIndex (0,2,5),true,(39733/100000)⟩, ⟨areaIndex (1,2,5),true,(70277/200000)⟩, ⟨areaIndex (3,5,7),true,(362603/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[288, 324, 12, 6, 317, 316],⟨areaIndex (1,2,8),false,(667487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[289, 325, 13, 7, 11, 14],⟨areaIndex (1,5,8),true,(104139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[290, 326, 14, 8, 337, 314],⟨areaIndex (2,4,8),false,(219489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[291, 327, 15, 9, 291],⟨areaIndex (2,5,8),false,(292931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 28, 332, 334, 13, 22],⟨areaIndex (0,2,7),true,(60773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 29, 333, 335, 15, 19],⟨areaIndex (1,2,7),true,(52921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 30, 334, 336, 46, 12],⟨areaIndex (2,3,7),true,(19131/125000)⟩⟩, .regular ⟨.polynomial 23,[335, 12],⟨areaIndex (2,3,5),true,(736253/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[336, 11],⟨areaIndex (2,4,5),true,(175621/250000)⟩⟩, .regular ⟨.polynomial 45,[4, 30, 2],⟨areaIndex (0,2,3),true,(383633/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 14, 338],⟨areaIndex (0,2,8),true,(92359/250000)⟩⟩, .regular ⟨.polynomial 38,[34, 11, 335],⟨areaIndex (0,3,5),true,(227467/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(227467/500000)⟩, ⟨areaIndex (0,2,8),true,(92359/250000)⟩, ⟨areaIndex (0,2,3),true,(383633/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(175621/250000)⟩, ⟨areaIndex (2,3,5),true,(736253/1000000)⟩, ⟨areaIndex (2,3,7),true,(19131/125000)⟩,
   ⟨areaIndex (1,2,7),true,(52921/500000)⟩, ⟨areaIndex (0,2,7),true,(60773/500000)⟩, ⟨areaIndex (2,5,8),false,(292931/500000)⟩,
   ⟨areaIndex (2,4,8),false,(219489/500000)⟩, ⟨areaIndex (1,5,8),true,(104139/500000)⟩, ⟨areaIndex (1,2,8),false,(667487/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 27,[6, 19, 340],⟨areaIndex (1,2,8),true,(39509/125000)⟩⟩, .regular ⟨.polynomial 28,[21, 11, 337],⟨areaIndex (1,3,5),true,(24493/50000)⟩⟩,
   .regular ⟨.polynomial 29,[338, 19, 38],⟨areaIndex (3,5,7),true,(181427/500000)⟩⟩, .regular ⟨.polynomial 39,[24, 343, 4, 345, 11],⟨areaIndex (0,2,7),true,(30429/250000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 344, 3, 346, 12],⟨areaIndex (1,2,7),true,(3311/31250)⟩⟩, .regular ⟨.polynomial 3,[9, 345, 23, 347, 13],⟨areaIndex (2,3,7),true,(153087/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[370, 344, 363, 353, 15],⟨areaIndex (0,3,4),true,(727/6250)⟩⟩, .regular ⟨.polynomial 41,[28, 343, 7, 31, 307],⟨areaIndex (0,5,8),true,(200971/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 5, 6, 350, 308],⟨areaIndex (1,5,7),true,(190803/1000000)⟩⟩, .regular ⟨.polynomial 33,[31, 345, 7, 33, 309],⟨areaIndex (1,5,8),true,(208561/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 346, 34, 349, 310],⟨areaIndex (4,5,8),true,(6549/62500)⟩⟩, .regular ⟨.polynomial 10,[353, 31, 351, 9, 35, 361, 340],⟨areaIndex (5,7,8),true,(133723/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(133723/1000000)⟩, ⟨areaIndex (4,5,8),true,(6549/62500)⟩, ⟨areaIndex (1,5,8),true,(208561/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(190803/1000000)⟩, ⟨areaIndex (0,5,8),true,(200971/1000000)⟩, ⟨areaIndex (0,3,4),true,(727/6250)⟩,
   ⟨areaIndex (2,3,7),true,(153087/1000000)⟩, ⟨areaIndex (1,2,7),true,(3311/31250)⟩, ⟨areaIndex (0,2,7),true,(30429/250000)⟩,
   ⟨areaIndex (3,5,7),true,(181427/500000)⟩, ⟨areaIndex (1,3,5),true,(24493/50000)⟩, ⟨areaIndex (1,2,8),true,(39509/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 34,[5, 36, 350, 33, 369, 16, 336],⟨areaIndex (0,3,8),true,(80867/500000)⟩⟩, .regular ⟨.polynomial 35,[365, 355, 27, 35, 363, 16, 313],⟨areaIndex (1,4,7),true,(127781/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[383, 11, 35, 364, 381, 8, 342],⟨areaIndex (0,3,7),true,(109467/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 4, 19, 372, 36, 353, 346],⟨areaIndex (2,4,8),true,(165453/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 1, 10],⟨areaIndex (0,2,3),true,(38427/100000)⟩⟩, .regular ⟨.polynomial 42,[13, 33, 357],⟨areaIndex (0,2,8),true,(184803/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 10, 354],⟨areaIndex (0,3,5),true,(91141/200000)⟩⟩, .regular ⟨.polynomial 16,[376, 11, 8],⟨areaIndex (0,4,5),true,(79751/200000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 370, 14],⟨areaIndex (1,2,3),true,(352039/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 40, 361],⟨areaIndex (1,2,8),true,(158091/500000)⟩⟩,
   .regular ⟨.polynomial 37,[42, 12, 358],⟨areaIndex (1,3,5),true,(490143/1000000)⟩⟩, .regular ⟨.polynomial 18,[365, 363, 11],⟨areaIndex (2,5,8),true,(319723/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(319723/1000000)⟩, ⟨areaIndex (1,3,5),true,(490143/1000000)⟩, ⟨areaIndex (1,2,8),true,(158091/500000)⟩,
   ⟨areaIndex (1,2,3),true,(352039/1000000)⟩, ⟨areaIndex (0,4,5),true,(79751/200000)⟩, ⟨areaIndex (0,3,5),true,(91141/200000)⟩,
   ⟨areaIndex (0,2,8),true,(184803/500000)⟩, ⟨areaIndex (0,2,3),true,(38427/100000)⟩, ⟨areaIndex (2,4,8),true,(165453/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(109467/1000000)⟩, ⟨areaIndex (1,4,7),true,(127781/1000000)⟩, ⟨areaIndex (0,3,8),true,(80867/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[360, 41, 12],⟨areaIndex (3,5,7),true,(181563/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(352039/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(79751/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[357, 16, 19, 384, 395, 379, 4],⟨areaIndex (1,3,8),true,(188713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[358, 17, 20, 385, 319, 14, 19],⟨areaIndex (1,7,8),true,(23487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[359, 18, 21, 386, 12, 376, 33],⟨areaIndex (2,3,8),true,(228377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[360, 19, 22, 387, 15, 44, 5],⟨areaIndex (3,7,8),true,(17067/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[360, 25, 381, 26, 44, 13, 18],⟨areaIndex (0,7,8),true,(38793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[361, 26, 382, 27, 380, 16, 370],⟨areaIndex (4,7,8),true,(102709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 373, 4, 28, 385, 380, 371],⟨areaIndex (3,4,7),true,(21/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[334, 370, 10, 4, 403, 402, 401],⟨areaIndex (0,1,8),true,(113501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[335, 371, 11, 5, 8, 16],⟨areaIndex (0,5,8),true,(8061/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8061/40000)⟩, ⟨areaIndex (0,1,8),true,(113501/1000000)⟩, ⟨areaIndex (3,4,7),true,(21/200)⟩,
   ⟨areaIndex (4,7,8),true,(102709/1000000)⟩, ⟨areaIndex (0,7,8),true,(38793/250000)⟩, ⟨areaIndex (3,7,8),true,(17067/125000)⟩,
   ⟨areaIndex (2,3,8),true,(228377/1000000)⟩, ⟨areaIndex (1,7,8),true,(23487/200000)⟩, ⟨areaIndex (1,3,8),true,(188713/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(79751/200000)⟩, ⟨areaIndex (1,2,5),true,(352039/1000000)⟩, ⟨areaIndex (3,5,7),true,(181563/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[336, 372, 12, 6, 365, 364],⟨areaIndex (1,2,8),false,(667463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[337, 373, 13, 7, 11, 14],⟨areaIndex (1,5,8),true,(104437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[338, 374, 14, 8, 385, 362],⟨areaIndex (2,4,8),false,(219339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[339, 375, 15, 9, 339],⟨areaIndex (2,5,8),false,(585623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 28, 380, 382, 13, 22],⟨areaIndex (0,2,7),true,(122019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 29, 381, 383, 15, 19],⟨areaIndex (1,2,7),true,(26529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 30, 382, 384, 46, 12],⟨areaIndex (2,3,7),true,(38297/250000)⟩⟩, .regular ⟨.polynomial 23,[383, 12],⟨areaIndex (2,3,5),true,(368193/500000)⟩⟩,
   .regular ⟨.polynomial 24,[384, 11],⟨areaIndex (2,4,5),true,(702559/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 30, 2],⟨areaIndex (0,2,3),true,(192337/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 14, 386],⟨areaIndex (0,2,8),true,(370191/1000000)⟩⟩, .regular ⟨.polynomial 38,[34, 11, 383],⟨areaIndex (0,3,5),true,(456259/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(456259/1000000)⟩, ⟨areaIndex (0,2,8),true,(370191/1000000)⟩, ⟨areaIndex (0,2,3),true,(192337/500000)⟩,
   ⟨areaIndex (2,4,5),true,(702559/1000000)⟩, ⟨areaIndex (2,3,5),true,(368193/500000)⟩, ⟨areaIndex (2,3,7),true,(38297/250000)⟩,
   ⟨areaIndex (1,2,7),true,(26529/250000)⟩, ⟨areaIndex (0,2,7),true,(122019/1000000)⟩, ⟨areaIndex (2,5,8),false,(585623/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(219339/500000)⟩, ⟨areaIndex (1,5,8),true,(104437/500000)⟩, ⟨areaIndex (1,2,8),false,(667463/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 27,[6, 19, 388],⟨areaIndex (1,2,8),true,(316551/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 11, 385],⟨areaIndex (1,3,5),true,(490587/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[386, 19, 38],⟨areaIndex (3,5,7),true,(363259/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 391, 4, 393, 11],⟨areaIndex (0,2,7),true,(1908/15625)⟩⟩,
   .regular ⟨.polynomial 40,[26, 392, 3, 394, 12],⟨areaIndex (1,2,7),true,(4247/40000)⟩⟩, .regular ⟨.polynomial 3,[9, 393, 23, 395, 13],⟨areaIndex (2,3,7),true,(153209/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[418, 392, 411, 401, 15],⟨areaIndex (0,3,4),true,(116399/1000000)⟩⟩, .regular ⟨.polynomial 41,[28, 391, 7, 31, 355],⟨areaIndex (0,5,8),true,(5043/25000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 5, 6, 398, 356],⟨areaIndex (1,5,7),true,(2989/15625)⟩⟩, .regular ⟨.polynomial 33,[31, 393, 7, 33, 357],⟨areaIndex (1,5,8),true,(209031/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 394, 34, 397, 358],⟨areaIndex (4,5,8),true,(5241/50000)⟩⟩, .regular ⟨.polynomial 10,[401, 31, 399, 9, 35, 409, 388],⟨areaIndex (5,7,8),true,(66937/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(66937/500000)⟩, ⟨areaIndex (4,5,8),true,(5241/50000)⟩, ⟨areaIndex (1,5,8),true,(209031/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(2989/15625)⟩, ⟨areaIndex (0,5,8),true,(5043/25000)⟩, ⟨areaIndex (0,3,4),true,(116399/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(153209/1000000)⟩, ⟨areaIndex (1,2,7),true,(4247/40000)⟩, ⟨areaIndex (0,2,7),true,(1908/15625)⟩,
   ⟨areaIndex (3,5,7),true,(363259/1000000)⟩, ⟨areaIndex (1,3,5),true,(490587/1000000)⟩, ⟨areaIndex (1,2,8),true,(316551/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[5, 36, 398, 33, 417, 16, 384],⟨areaIndex (0,3,8),true,(161963/1000000)⟩⟩, .regular ⟨.polynomial 35,[413, 403, 27, 35, 411, 16, 361],⟨areaIndex (1,4,7),true,(127867/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[431, 11, 35, 412, 429, 8, 390],⟨areaIndex (0,3,7),true,(109701/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 4, 19, 420, 36, 401, 394],⟨areaIndex (2,4,8),true,(165757/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 1, 10],⟨areaIndex (0,2,3),true,(192511/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 33, 405],⟨areaIndex (0,2,8),true,(92571/250000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 10, 402],⟨areaIndex (0,3,5),true,(456683/1000000)⟩⟩, .regular ⟨.polynomial 16,[424, 11, 8],⟨areaIndex (0,4,5),true,(19977/50000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 418, 14],⟨areaIndex (1,2,3),true,(5506/15625)⟩⟩, .regular ⟨.polynomial 43,[16, 40, 409],⟨areaIndex (1,2,8),true,(31661/100000)⟩⟩,
   .regular ⟨.polynomial 37,[42, 12, 406],⟨areaIndex (1,3,5),true,(61343/125000)⟩⟩, .regular ⟨.polynomial 18,[413, 411, 11],⟨areaIndex (2,5,8),true,(159937/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(159937/500000)⟩, ⟨areaIndex (1,3,5),true,(61343/125000)⟩, ⟨areaIndex (1,2,8),true,(31661/100000)⟩,
   ⟨areaIndex (1,2,3),true,(5506/15625)⟩, ⟨areaIndex (0,4,5),true,(19977/50000)⟩, ⟨areaIndex (0,3,5),true,(456683/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(92571/250000)⟩, ⟨areaIndex (0,2,3),true,(192511/500000)⟩, ⟨areaIndex (2,4,8),true,(165757/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(109701/1000000)⟩, ⟨areaIndex (1,4,7),true,(127867/1000000)⟩, ⟨areaIndex (0,3,8),true,(161963/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[408, 41, 12],⟨areaIndex (3,5,7),true,(36341/100000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(5506/15625)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(19977/50000)⟩⟩, .regular ⟨.polynomial 47,[30],⟨areaIndex (2,3,4),false,(297441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[406, 17, 20, 433, 444, 428, 5],⟨areaIndex (1,3,8),true,(37757/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[407, 18, 21, 434, 368, 15, 20],⟨areaIndex (1,7,8),true,(14693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[408, 19, 22, 435, 13, 425, 34],⟨areaIndex (2,3,8),true,(228507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[409, 20, 23, 436, 16, 45, 6],⟨areaIndex (3,7,8),true,(136607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[409, 26, 430, 27, 45, 14, 19],⟨areaIndex (0,7,8),true,(6213/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[410, 27, 431, 28, 429, 17, 419],⟨areaIndex (4,7,8),true,(102749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[45, 422, 4, 29, 434, 429, 420],⟨areaIndex (3,4,7),true,(21001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[383, 419, 11, 4, 8, 16],⟨areaIndex (0,5,8),true,(101013/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(101013/500000)⟩, ⟨areaIndex (3,4,7),true,(21001/200000)⟩, ⟨areaIndex (4,7,8),true,(102749/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6213/40000)⟩, ⟨areaIndex (3,7,8),true,(136607/1000000)⟩, ⟨areaIndex (2,3,8),true,(228507/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(14693/125000)⟩, ⟨areaIndex (1,3,8),true,(37757/200000)⟩, ⟨areaIndex (2,3,4),false,(297441/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19977/50000)⟩, ⟨areaIndex (1,2,5),true,(5506/15625)⟩, ⟨areaIndex (3,5,7),true,(36341/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[384, 420, 12, 5, 10, 13],⟨areaIndex (1,5,8),true,(209203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[385, 421, 13, 6, 432, 409],⟨areaIndex (2,4,8),false,(27407/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[386, 422, 14, 7, 386],⟨areaIndex (2,5,8),false,(585493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[0, 27, 427, 429, 12, 21],⟨areaIndex (0,2,7),true,(122279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 28, 428, 430, 14, 18],⟨areaIndex (1,2,7),true,(106263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 29, 429, 431, 45, 10],⟨areaIndex (2,3,7),true,(9579/62500)⟩⟩,
   .regular ⟨.polynomial 23,[430, 10],⟨areaIndex (2,3,5),true,(736457/1000000)⟩⟩, .regular ⟨.polynomial 24,[431, 9],⟨areaIndex (2,4,5),true,(702599/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 29, 2],⟨areaIndex (0,2,3),true,(96311/250000)⟩⟩, .regular ⟨.polynomial 25,[5, 12, 433],⟨areaIndex (0,2,8),true,(92651/250000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 10, 430],⟨areaIndex (0,3,5),true,(456989/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 445, 5],⟨areaIndex (1,2,3),true,(352527/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(352527/1000000)⟩, ⟨areaIndex (0,3,5),true,(456989/1000000)⟩, ⟨areaIndex (0,2,8),true,(92651/250000)⟩,
   ⟨areaIndex (0,2,3),true,(96311/250000)⟩, ⟨areaIndex (2,4,5),true,(702599/1000000)⟩, ⟨areaIndex (2,3,5),true,(736457/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9579/62500)⟩, ⟨areaIndex (1,2,7),true,(106263/1000000)⟩, ⟨areaIndex (0,2,7),true,(122279/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(585493/1000000)⟩, ⟨areaIndex (2,4,8),false,(27407/62500)⟩, ⟨areaIndex (1,5,8),true,(209203/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 27,[7, 18, 436],⟨areaIndex (1,2,8),true,(316807/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 12, 433],⟨areaIndex (1,3,5),true,(122747/250000)⟩⟩,
   .regular ⟨.polynomial 29,[434, 18, 38],⟨areaIndex (3,5,7),true,(363481/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 439, 5, 441, 12],⟨areaIndex (0,2,7),true,(12233/100000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 440, 3, 442, 13],⟨areaIndex (1,2,7),true,(53147/500000)⟩⟩, .regular ⟨.polynomial 3,[10, 441, 22, 443, 14],⟨areaIndex (2,3,7),true,(6131/40000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 439, 454, 447, 26],⟨areaIndex (1,3,9),true,(31239/200000)⟩⟩, .regular ⟨.polynomial 50,[12, 440, 448, 442, 27],⟨areaIndex (3,5,9),true,(259343/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[468, 442, 461, 451, 18],⟨areaIndex (0,3,4),true,(29111/250000)⟩⟩, .regular ⟨.polynomial 41,[30, 441, 10, 33, 405],⟨areaIndex (0,5,8),true,(101067/500000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 7, 8, 448, 406],⟨areaIndex (1,5,7),true,(95781/500000)⟩⟩, .regular ⟨.polynomial 6,[15, 443, 35, 446, 407],⟨areaIndex (4,5,8),true,(2621/25000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(2621/25000)⟩, ⟨areaIndex (1,5,7),true,(95781/500000)⟩, ⟨areaIndex (0,5,8),true,(101067/500000)⟩,
   ⟨areaIndex (0,3,4),true,(29111/250000)⟩, ⟨areaIndex (3,5,9),true,(259343/1000000)⟩, ⟨areaIndex (1,3,9),true,(31239/200000)⟩,
   ⟨areaIndex (2,3,7),true,(6131/40000)⟩, ⟨areaIndex (1,2,7),true,(53147/500000)⟩, ⟨areaIndex (0,2,7),true,(12233/100000)⟩,
   ⟨areaIndex (3,5,7),true,(363481/1000000)⟩, ⟨areaIndex (1,3,5),true,(122747/250000)⟩, ⟨areaIndex (1,2,8),true,(316807/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[450, 31, 448, 10, 36, 458, 437],⟨areaIndex (5,7,8),true,(66979/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 37, 447, 34, 466, 18, 433],⟨areaIndex (0,3,8),true,(16209/100000)⟩⟩,
   .regular ⟨.polynomial 35,[462, 452, 27, 36, 460, 18, 410],⟨areaIndex (1,4,7),true,(127913/1000000)⟩⟩, .regular ⟨.polynomial 44,[480, 12, 36, 461, 478, 9, 439],⟨areaIndex (0,3,7),true,(10983/100000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 4, 21, 469, 37, 450, 443],⟨areaIndex (2,4,8),true,(41481/250000)⟩⟩, .regular ⟨.polynomial 14,[13, 1, 11],⟨areaIndex (0,2,3),true,(77087/200000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 33, 454],⟨areaIndex (0,2,8),true,(74131/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 9, 451],⟨areaIndex (0,3,5),true,(57153/125000)⟩⟩,
   .regular ⟨.polynomial 16,[473, 10, 8],⟨areaIndex (0,4,5),true,(199987/500000)⟩⟩, .regular ⟨.polynomial 17,[16, 467, 15],⟨areaIndex (1,2,3),true,(352569/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 40, 458],⟨areaIndex (1,2,8),true,(158419/500000)⟩⟩, .regular ⟨.polynomial 18,[461, 459, 10],⟨areaIndex (2,5,8),true,(159979/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(159979/500000)⟩, ⟨areaIndex (1,2,8),true,(158419/500000)⟩, ⟨areaIndex (1,2,3),true,(352569/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(199987/500000)⟩, ⟨areaIndex (0,3,5),true,(57153/125000)⟩, ⟨areaIndex (0,2,8),true,(74131/200000)⟩,
   ⟨areaIndex (0,2,3),true,(77087/200000)⟩, ⟨areaIndex (2,4,8),true,(41481/250000)⟩, ⟨areaIndex (0,3,7),true,(10983/100000)⟩,
   ⟨areaIndex (1,4,7),true,(127913/1000000)⟩, ⟨areaIndex (0,3,8),true,(16209/100000)⟩, ⟨areaIndex (5,7,8),true,(66979/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 19,[456, 40, 11],⟨areaIndex (3,5,7),true,(72713/200000)⟩⟩, .regular ⟨.polynomial 51,[13, 39, 12],⟨areaIndex (4,5,7),true,(341547/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(352569/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(199987/500000)⟩⟩,
   .regular ⟨.polynomial 22,[33],⟨areaIndex (3,4,5),false,(263543/1000000)⟩⟩, .regular ⟨.polynomial 47,[33],⟨areaIndex (2,3,4),false,(297401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[456, 18, 20, 483, 417, 15, 19],⟨areaIndex (1,7,8),true,(117603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[457, 19, 21, 484, 13, 474, 36],⟨areaIndex (2,3,8),true,(114289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[457, 26, 478, 27, 476, 15, 466],⟨areaIndex (4,7,8),true,(25693/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, true⟩,[429, 8, 471, 27, 5, 13],⟨areaIndex (0,5,7),true,(25901/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[430, 466, 10, 2, 6, 14],⟨areaIndex (0,5,8),true,(3161/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[431, 467, 11, 3, 431],⟨areaIndex (2,5,8),false,(292711/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(292711/500000)⟩, ⟨areaIndex (0,5,8),true,(3161/15625)⟩, ⟨areaIndex (0,5,7),true,(25901/125000)⟩,
   ⟨areaIndex (4,7,8),true,(25693/250000)⟩, ⟨areaIndex (2,3,8),true,(114289/500000)⟩, ⟨areaIndex (1,7,8),true,(117603/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(297401/1000000)⟩, ⟨areaIndex (3,4,5),false,(263543/1000000)⟩, ⟨areaIndex (0,2,5),true,(199987/500000)⟩,
   ⟨areaIndex (1,2,5),true,(352569/1000000)⟩, ⟨areaIndex (4,5,7),true,(341547/1000000)⟩, ⟨areaIndex (3,5,7),true,(72713/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[432, 468, 12, 4, 40, 471],⟨areaIndex (4,5,8),true,(6553/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 24, 473, 475, 10, 14],⟨areaIndex (1,2,7),true,(106341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 25, 474, 476, 42, 21],⟨areaIndex (2,4,7),true,(137973/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(137973/1000000)⟩, ⟨areaIndex (1,2,7),true,(106341/1000000)⟩, ⟨areaIndex (4,5,8),true,(6553/62500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(199987/500000)⟩, ⟨areaIndex (0,2,8),true,(74131/200000)⟩, ⟨areaIndex (0,3,5),true,(57153/125000)⟩,
   ⟨areaIndex (0,4,5),true,(199987/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(25901/125000)⟩,
   ⟨areaIndex (0,5,8),true,(3161/15625)⟩, ⟨areaIndex (1,2,3),true,(352569/1000000)⟩, ⟨areaIndex (1,2,7),true,(106341/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(158419/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(31239/200000)⟩,
   ⟨areaIndex (1,7,8),true,(117603/1000000)⟩, ⟨areaIndex (2,3,4),false,(297401/1000000)⟩, ⟨areaIndex (2,3,5),true,(736457/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(702599/1000000)⟩, ⟨areaIndex (2,4,7),true,(137973/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(41481/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(263543/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(259343/1000000)⟩, ⟨areaIndex (4,5,7),true,(341547/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6553/62500)⟩, ⟨areaIndex (4,7,8),true,(25693/250000)⟩]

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
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpStage0
