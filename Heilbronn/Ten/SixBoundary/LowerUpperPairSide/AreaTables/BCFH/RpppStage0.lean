module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpppStage0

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,4,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩,
   ⟨areaIndex (0,2,3),true,(15460874779/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (144642923631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,4,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 1 2 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 2 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 7 2 4 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 2 4 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 7 0 1 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 7 0 4 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 1 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 7 0 1 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 1 2 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,3,5)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,4,5)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,3,5)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,4,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 27],⟨areaIndex (5,7,8),false,(176059/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 29, 11],⟨areaIndex (0,4,8),false,(589909/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 31, 12],⟨areaIndex (0,5,8),false,(403909/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 19, 13],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 31, 34, 32, 2],⟨areaIndex (0,5,7),true,(124071/1000000)⟩⟩, .regular ⟨.polynomial 4,[40, 16, 35, 27, 11],⟨areaIndex (1,4,7),true,(16899/125000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 19, 35, 26, 2],⟨areaIndex (0,3,4),true,(14343/100000)⟩⟩, .regular ⟨.polynomial 6,[39, 18, 37, 25, 13],⟨areaIndex (2,4,7),true,(59507/250000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 4, 40, 18, 26],⟨areaIndex (0,4,8),false,(512013/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 27, 40, 35, 10],⟨areaIndex (0,2,5),true,(146423/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 20, 41, 26, 10],⟨areaIndex (0,5,8),true,(117541/500000)⟩⟩, .regular ⟨.polynomial 10,[42, 23, 0, 25, 18],⟨areaIndex (4,5,8),true,(98171/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(98171/1000000)⟩, ⟨areaIndex (0,5,8),true,(117541/500000)⟩, ⟨areaIndex (0,2,5),true,(146423/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(512013/1000000)⟩, ⟨areaIndex (2,4,7),true,(59507/250000)⟩, ⟨areaIndex (0,3,4),true,(14343/100000)⟩,
   ⟨areaIndex (1,4,7),true,(16899/125000)⟩, ⟨areaIndex (0,5,7),true,(124071/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(403909/1000000)⟩, ⟨areaIndex (0,4,8),false,(589909/1000000)⟩, ⟨areaIndex (5,7,8),false,(176059/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[38, 0, 34, 28, 12],⟨areaIndex (1,5,8),true,(28749/125000)⟩⟩, .regular ⟨.polynomial 12,[8, 28, 40, 30, 12],⟨areaIndex (0,2,7),true,(114663/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 49, 35, 46, 39, 44, 5],⟨areaIndex (1,2,7),true,(155167/1000000)⟩⟩, .regular ⟨.polynomial 14,[34, 44, 27, 47, 31, 8, 21],⟨areaIndex (2,3,8),true,(352737/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[34, 43, 4, 2, 32, 46, 12],⟨areaIndex (0,5,7),true,(99833/500000)⟩⟩, .regular ⟨.polynomial 16,[35, 38, 5, 2, 33, 11, 13],⟨areaIndex (1,5,7),true,(23057/100000)⟩⟩,
   .regular ⟨.polynomial 17,[53, 35, 49, 3, 52, 10, 19],⟨areaIndex (0,2,7),true,(4063/25000)⟩⟩, .regular ⟨.polynomial 18,[50, 34, 7, 0, 48, 36, 16],⟨areaIndex (2,4,7),true,(263533/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[55, 28, 51, 41, 54, 29, 21],⟨areaIndex (0,7,8),true,(98281/1000000)⟩⟩, .regular ⟨.polynomial 20,[41, 29, 35, 36, 40, 30, 21],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 11, 10],⟨areaIndex (0,4,8),false,(13833/31250)⟩⟩, .regular ⟨.polynomial 22,[53, 2, 32],⟨areaIndex (0,4,8),true,(284281/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(284281/1000000)⟩, ⟨areaIndex (0,4,8),false,(13833/31250)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (0,7,8),true,(98281/1000000)⟩, ⟨areaIndex (2,4,7),true,(263533/1000000)⟩, ⟨areaIndex (0,2,7),true,(4063/25000)⟩,
   ⟨areaIndex (1,5,7),true,(23057/100000)⟩, ⟨areaIndex (0,5,7),true,(99833/500000)⟩, ⟨areaIndex (2,3,8),true,(352737/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(155167/1000000)⟩, ⟨areaIndex (0,2,7),true,(114663/1000000)⟩, ⟨areaIndex (1,5,8),true,(28749/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[9, 45, 39],⟨areaIndex (1,2,8),true,(341167/1000000)⟩⟩, .regular ⟨.polynomial 24,[26, 12, 13],⟨areaIndex (1,4,8),false,(276707/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 42, 38],⟨areaIndex (2,3,5),true,(724737/1000000)⟩⟩, .regular ⟨.polynomial 26,[39, 5, 35],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 37, 36],⟨areaIndex (4,5,7),true,(284171/1000000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [4, 3] ⟨areaIndex (1,2,4),true,(31321/200000)⟩,
   .regular ⟨.polynomial 29,[61],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 30,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 7,0,5, false⟩,[38, 3, 15, 62, 38],⟨areaIndex (0,5,7),false,(199369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 7,1,3, false⟩,[39, 4, 16, 63, 69, 57, 56],⟨areaIndex (1,3,7),true,(107051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 7,1,5, false⟩,[40, 5, 17, 64, 68, 35],⟨areaIndex (1,5,7),false,(20949/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[41, 23, 24, 11, 68, 55, 8],⟨areaIndex (2,3,8),true,(178441/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(178441/500000)⟩, ⟨areaIndex (1,5,7),false,(20949/50000)⟩, ⟨areaIndex (1,3,7),true,(107051/500000)⟩,
   ⟨areaIndex (0,5,7),false,(199369/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(31321/200000)⟩, ⟨areaIndex (4,5,7),true,(284171/1000000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩,
   ⟨areaIndex (2,3,5),true,(724737/1000000)⟩, ⟨areaIndex (1,4,8),false,(276707/500000)⟩, ⟨areaIndex (1,2,8),true,(341167/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[42, 24, 25, 12, 68, 54],⟨areaIndex (2,4,8),true,(77189/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,8), 7,1,2, false⟩,[14, 46, 16, 67, 74, 7, 12],⟨areaIndex (1,2,7),true,(7963/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 53, 59, 0, 62, 58, 51],⟨areaIndex (3,4,7),true,(207/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[7, 51, 55, 3, 71, 32, 45],⟨areaIndex (0,4,8),false,(1847/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[8, 52, 56, 4, 45, 44],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 53, 57, 5, 61, 41],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 54, 58, 6, 60, 56],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 14, 60, 23, 75, 12],⟨areaIndex (0,2,7),true,(31611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[44, 1, 60, 7, 13, 75],⟨areaIndex (0,5,8),true,(11927/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,7, true⟩,[45, 2, 61, 8, 1, 75, 12],⟨areaIndex (0,7,8),false,(16937/100000)⟩⟩,
   .regular ⟨.polynomial 0,[25, 54],⟨areaIndex (0,4,5),true,(698131/1000000)⟩⟩, .regular ⟨.polynomial 31,[54, 2, 59],⟨areaIndex (0,3,8),false,(244481/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(244481/500000)⟩, ⟨areaIndex (0,4,5),true,(698131/1000000)⟩, ⟨areaIndex (0,7,8),false,(16937/100000)⟩,
   ⟨areaIndex (0,5,8),true,(11927/40000)⟩, ⟨areaIndex (0,2,7),true,(31611/125000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,4,8),false,(1847/5000)⟩,
   ⟨areaIndex (3,4,7),true,(207/2000)⟩, ⟨areaIndex (1,2,7),true,(7963/50000)⟩, ⟨areaIndex (2,4,8),true,(77189/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[54, 24, 5],⟨areaIndex (0,5,8),false,(391861/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 70, 64],⟨areaIndex (1,2,8),true,(17263/50000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 32, 22],⟨areaIndex (1,3,5),true,(726187/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 67, 63],⟨areaIndex (2,3,5),true,(364441/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 61, 60],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 5,[85, 66, 29, 73, 11],⟨areaIndex (0,3,4),true,(30487/200000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 11, 7, 70, 54],⟨areaIndex (0,5,8),true,(149741/500000)⟩⟩, .regular ⟨.polynomial 36,[21, 63, 76, 27, 20],⟨areaIndex (3,7,8),true,(11001/100000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 68, 1, 69, 8],⟨areaIndex (4,5,8),true,(111031/1000000)⟩⟩, .regular ⟨.polynomial 38,[33, 65, 36, 0, 8],⟨areaIndex (4,7,8),true,(19063/200000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 93, 79, 90, 8, 88, 18],⟨areaIndex (1,2,7),true,(231753/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 35, 71, 91, 75, 5, 65],⟨areaIndex (2,3,8),true,(186739/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(186739/500000)⟩, ⟨areaIndex (1,2,7),true,(231753/1000000)⟩, ⟨areaIndex (4,7,8),true,(19063/200000)⟩,
   ⟨areaIndex (4,5,8),true,(111031/1000000)⟩, ⟨areaIndex (3,7,8),true,(11001/100000)⟩, ⟨areaIndex (0,5,8),true,(149741/500000)⟩,
   ⟨areaIndex (0,3,4),true,(30487/200000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩, ⟨areaIndex (2,3,5),true,(364441/500000)⟩,
   ⟨areaIndex (1,3,5),true,(726187/1000000)⟩, ⟨areaIndex (1,2,8),true,(17263/50000)⟩, ⟨areaIndex (0,5,8),false,(391861/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[6, 77, 21, 29, 90, 8, 60],⟨areaIndex (0,3,7),true,(3489/20000)⟩⟩, .regular ⟨.polynomial 40,[97, 8, 10, 91, 95, 22, 68],⟨areaIndex (1,4,7),true,(34187/250000)⟩⟩,
   .regular ⟨.polynomial 41,[95, 5, 10, 38, 31, 75, 69],⟨areaIndex (2,4,8),true,(84991/250000)⟩⟩, .regular ⟨.polynomial 42,[100, 71, 32, 84, 97, 78, 17],⟨areaIndex (1,2,5),true,(241601/500000)⟩⟩,
   .regular ⟨.polynomial 42,[101, 72, 33, 85, 98, 79, 68],⟨areaIndex (0,7,8),true,(105479/1000000)⟩⟩, .regular ⟨.polynomial 43,[34, 72, 13],⟨areaIndex (0,2,3),true,(108549/200000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 72, 84],⟨areaIndex (0,2,4),true,(612091/1000000)⟩⟩, .regular ⟨.polynomial 45,[74, 12, 79],⟨areaIndex (0,3,8),false,(97531/200000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 3, 12],⟨areaIndex (0,3,8),true,(389939/1000000)⟩⟩, .regular ⟨.polynomial 22,[99, 4, 11],⟨areaIndex (0,4,8),true,(146897/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 72, 18],⟨areaIndex (1,2,3),true,(221913/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 92, 86],⟨areaIndex (1,2,8),true,(417753/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(417753/1000000)⟩, ⟨areaIndex (1,2,3),true,(221913/1000000)⟩, ⟨areaIndex (0,4,8),true,(146897/500000)⟩,
   ⟨areaIndex (0,3,8),true,(389939/1000000)⟩, ⟨areaIndex (0,3,8),false,(97531/200000)⟩, ⟨areaIndex (0,2,4),true,(612091/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(108549/200000)⟩, ⟨areaIndex (0,7,8),true,(105479/1000000)⟩, ⟨areaIndex (1,2,5),true,(241601/500000)⟩,
   ⟨areaIndex (2,4,8),true,(84991/250000)⟩, ⟨areaIndex (1,4,7),true,(34187/250000)⟩, ⟨areaIndex (0,3,7),true,(3489/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[10, 93, 14],⟨areaIndex (1,4,8),true,(325063/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 89, 85],⟨areaIndex (2,3,5),true,(372739/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 90, 17],⟨areaIndex (2,4,5),true,(145999/200000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (0,2,5),true,(698131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[8, 20, 11, 15, 113, 5, 4],⟨areaIndex (1,2,7),true,(118529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[83, 20, 22, 7, 83],⟨areaIndex (0,5,8),false,(92771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[84, 21, 23, 8, 12, 98, 4],⟨areaIndex (2,3,8),true,(416573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[85, 22, 24, 9, 12, 4],⟨areaIndex (2,4,8),true,(181999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, false⟩,[39, 95, 101, 3, 7, 0],⟨areaIndex (4,7,8),true,(95483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[49, 93, 97, 2, 15, 88],⟨areaIndex (0,3,8),false,(28969/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[82, 25, 98, 2, 6, 35],⟨areaIndex (0,5,8),true,(30887/100000)⟩⟩, .regular ⟨.polynomial 31,[14, 0, 95],⟨areaIndex (0,3,5),true,(791809/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(791809/1000000)⟩, ⟨areaIndex (0,5,8),true,(30887/100000)⟩, ⟨areaIndex (0,3,8),false,(28969/62500)⟩,
   ⟨areaIndex (4,7,8),true,(95483/1000000)⟩, ⟨areaIndex (2,4,8),true,(181999/500000)⟩, ⟨areaIndex (2,3,8),true,(416573/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(92771/250000)⟩, ⟨areaIndex (1,2,7),true,(118529/500000)⟩, ⟨areaIndex (0,2,5),true,(698131/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(145999/200000)⟩, ⟨areaIndex (2,3,5),true,(372739/500000)⟩, ⟨areaIndex (1,4,8),true,(325063/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[114, 19, 3],⟨areaIndex (0,4,8),true,(146981/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 97, 1, 101, 53],⟨areaIndex (0,5,8),true,(315149/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 98, 0, 99, 4],⟨areaIndex (4,5,8),true,(24443/200000)⟩⟩, .regular ⟨.polynomial 38,[2, 95, 22, 0, 9],⟨areaIndex (4,7,8),true,(10841/100000)⟩⟩,
   .regular ⟨.polynomial 42,[125, 96, 12, 109, 122, 103, 92],⟨areaIndex (0,7,8),true,(4239/40000)⟩⟩, .regular ⟨.polynomial 21,[4, 3, 2],⟨areaIndex (0,4,5),true,(365663/500000)⟩⟩,
   .regular ⟨.polynomial 22,[120, 1, 2],⟨areaIndex (0,4,8),true,(61477/200000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (0,2,5),true,(365663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[98, 5, 6, 1, 0, 92],⟨areaIndex (2,5,8),false,(278279/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(278279/1000000)⟩, ⟨areaIndex (0,2,5),true,(365663/500000)⟩, ⟨areaIndex (0,4,8),true,(61477/200000)⟩,
   ⟨areaIndex (0,4,5),true,(365663/500000)⟩, ⟨areaIndex (0,7,8),true,(4239/40000)⟩, ⟨areaIndex (4,7,8),true,(10841/100000)⟩,
   ⟨areaIndex (4,5,8),true,(24443/200000)⟩, ⟨areaIndex (0,5,8),true,(315149/1000000)⟩, ⟨areaIndex (0,4,8),true,(146981/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 109) (u := 0)
    (index := areaIndex (2,5,8)) (low := (279/1000))
    (high := (278279/1000000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpppStage0
