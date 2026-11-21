module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 1 2 3 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 7 0 2 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,5,8) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 13, 7],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 16, 8],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[43, 18, 36, 31, 8],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 2,[19, 15, 18, 17, 1],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[39, 15, 36, 25, 5],⟨areaIndex (0,3,4),true,(173763/1000000)⟩⟩, .regular ⟨.polynomial 4,[40, 12, 36, 21, 10],⟨areaIndex (2,4,8),true,(134797/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[44, 22, 38, 3, 8],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩, .regular ⟨.polynomial 6,[33, 14, 31, 15, 7],⟨areaIndex (1,5,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 15, 39, 21, 7],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 8,[39, 40, 27, 48, 36, 4, 15],⟨areaIndex (1,3,8),true,(99683/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[24, 0, 22, 36, 23, 35, 14],⟨areaIndex (5,7,8),true,(106487/1000000)⟩⟩, .regular ⟨.polynomial 10,[27, 48, 43, 39, 4, 34, 17],⟨areaIndex (1,5,7),true,(56897/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(56897/500000)⟩, ⟨areaIndex (5,7,8),true,(106487/1000000)⟩, ⟨areaIndex (1,3,8),true,(99683/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (1,5,8),true,(13833/125000)⟩, ⟨areaIndex (0,2,5),true,(3303/31250)⟩,
   ⟨areaIndex (2,4,8),true,(134797/1000000)⟩, ⟨areaIndex (0,3,4),true,(173763/1000000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[38, 8, 0, 33, 37, 28, 15],⟨areaIndex (3,5,7),true,(31393/200000)⟩⟩, .regular ⟨.polynomial 12,[44, 4, 20],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 6, 21],⟨areaIndex (1,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 14,[29, 27, 4],⟨areaIndex (2,5,8),true,(292487/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[46],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[29],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[35],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[25, 27, 11, 51, 2, 21],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[25, 40, 46, 49, 43, 15, 31],⟨areaIndex (4,7,8),true,(98601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[26, 41, 47, 50, 14, 6, 30],⟨areaIndex (5,7,8),true,(122099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[4, 10, 37, 42, 64, 63, 61],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (5,7,8),true,(122099/1000000)⟩, ⟨areaIndex (4,7,8),true,(98601/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(635747/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(292487/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (3,5,7),true,(31393/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[25, 31, 8, 18, 6, 10],⟨areaIndex (0,5,8),true,(62931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[26, 32, 9, 19, 8, 10],⟨areaIndex (1,5,8),true,(63929/500000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 4],⟨areaIndex (2,4,5),true,(698451/1000000)⟩⟩, .regular ⟨.polynomial 20,[58, 2, 34],⟨areaIndex (0,4,5),true,(155931/500000)⟩⟩,
   .regular ⟨.polynomial 21,[50, 2, 35],⟨areaIndex (1,4,5),true,(156929/500000)⟩⟩, .regular ⟨.polynomial 22,[43, 41, 6],⟨areaIndex (2,5,8),true,(308099/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 42, 24, 44, 9],⟨areaIndex (2,4,7),true,(121891/1000000)⟩⟩, .regular ⟨.polynomial 23,[67, 40, 26, 48, 11],⟨areaIndex (0,3,9),true,(34401/250000)⟩⟩,
   .regular ⟨.polynomial 24,[62, 43, 58, 53, 13],⟨areaIndex (1,3,4),true,(44071/250000)⟩⟩, .regular ⟨.polynomial 25,[53, 42, 50, 44, 13],⟨areaIndex (3,5,9),true,(105607/500000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 41, 65, 7, 39],⟨areaIndex (2,4,8),true,(135331/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 42, 7, 5, 36],⟨areaIndex (0,5,8),true,(34839/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34839/250000)⟩, ⟨areaIndex (2,4,8),true,(135331/1000000)⟩, ⟨areaIndex (3,5,9),true,(105607/500000)⟩,
   ⟨areaIndex (1,3,4),true,(44071/250000)⟩, ⟨areaIndex (0,3,9),true,(34401/250000)⟩, ⟨areaIndex (2,4,7),true,(121891/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(308099/1000000)⟩, ⟨areaIndex (1,4,5),true,(156929/500000)⟩, ⟨areaIndex (0,4,5),true,(155931/500000)⟩,
   ⟨areaIndex (2,4,5),true,(698451/1000000)⟩, ⟨areaIndex (1,5,8),true,(63929/500000)⟩, ⟨areaIndex (0,5,8),true,(62931/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 27,[19, 43, 7, 6, 37],⟨areaIndex (1,5,8),true,(139121/1000000)⟩⟩, .regular ⟨.polynomial 12,[68, 1, 44],⟨areaIndex (0,4,5),true,(81339/250000)⟩⟩,
   .regular ⟨.polynomial 13,[60, 1, 45],⟨areaIndex (1,4,5),true,(325121/1000000)⟩⟩, .regular ⟨.polynomial 28,[40, 8, 53],⟨areaIndex (4,5,7),false,(333343/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(81339/250000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (2,3,4),false,(301549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[47, 49, 6, 73, 1, 43],⟨areaIndex (2,5,8),false,(101/160)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[48, 50, 7, 74, 11, 52, 9],⟨areaIndex (3,8,9),true,(22503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[48, 63, 69, 72, 66, 9, 54],⟨areaIndex (4,7,8),true,(6167/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[49, 64, 70, 73, 8, 15, 53],⟨areaIndex (5,7,8),true,(32001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[47, 53, 16, 11, 5, 8],⟨areaIndex (0,5,8),true,(14803/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[48, 54, 17, 12, 30, 8],⟨areaIndex (1,5,8),true,(143057/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(143057/1000000)⟩, ⟨areaIndex (0,5,8),true,(14803/100000)⟩, ⟨areaIndex (5,7,8),true,(32001/250000)⟩,
   ⟨areaIndex (4,7,8),true,(6167/62500)⟩, ⟨areaIndex (3,8,9),true,(22503/200000)⟩, ⟨areaIndex (2,5,8),false,(101/160)⟩,
   ⟨areaIndex (2,3,4),false,(301549/1000000)⟩, ⟨areaIndex (0,2,5),true,(81339/250000)⟩, ⟨areaIndex (4,5,7),false,(333343/500000)⟩,
   ⟨areaIndex (1,4,5),true,(325121/1000000)⟩, ⟨areaIndex (0,4,5),true,(81339/250000)⟩, ⟨areaIndex (1,5,8),true,(139121/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 2, 60, 62, 65, 14, 4],⟨areaIndex (3,7,9),true,(113291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[9, 3, 4, 56, 58, 15, 0],⟨areaIndex (3,8,9),true,(56663/500000)⟩⟩,
   .regular ⟨.polynomial 19,[62, 5],⟨areaIndex (2,4,5),true,(349261/500000)⟩⟩, .regular ⟨.polynomial 20,[82, 4, 58],⟨areaIndex (0,4,5),true,(33403/100000)⟩⟩,
   .regular ⟨.polynomial 21,[74, 4, 59],⟨areaIndex (1,4,5),true,(329057/1000000)⟩⟩, .regular ⟨.polynomial 22,[67, 65, 7],⟨areaIndex (2,5,8),true,(78501/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 66, 19, 68, 11],⟨areaIndex (2,4,7),true,(3839/31250)⟩⟩, .regular ⟨.polynomial 25,[75, 64, 72, 66, 13],⟨areaIndex (3,5,9),true,(53583/250000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 63, 87, 5, 61],⟨areaIndex (2,4,8),true,(135339/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 64, 5, 3, 58],⟨areaIndex (0,5,8),true,(76649/500000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 65, 5, 4, 59],⟨areaIndex (1,5,8),true,(146637/1000000)⟩⟩, .regular ⟨.polynomial 12,[90, 1, 66],⟨areaIndex (0,4,5),true,(169649/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(169649/500000)⟩, ⟨areaIndex (1,5,8),true,(146637/1000000)⟩, ⟨areaIndex (0,5,8),true,(76649/500000)⟩,
   ⟨areaIndex (2,4,8),true,(135339/1000000)⟩, ⟨areaIndex (3,5,9),true,(53583/250000)⟩, ⟨areaIndex (2,4,7),true,(3839/31250)⟩,
   ⟨areaIndex (2,5,8),true,(78501/250000)⟩, ⟨areaIndex (1,4,5),true,(329057/1000000)⟩, ⟨areaIndex (0,4,5),true,(33403/100000)⟩,
   ⟨areaIndex (2,4,5),true,(349261/500000)⟩, ⟨areaIndex (3,8,9),true,(56663/500000)⟩, ⟨areaIndex (3,7,9),true,(113291/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[82, 1, 67],⟨areaIndex (1,4,5),true,(332637/1000000)⟩⟩, .regular ⟨.polynomial 28,[62, 6, 75],⟨areaIndex (4,5,7),false,(665729/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(169649/500000)⟩⟩, .regular ⟨.polynomial 18,[12],⟨areaIndex (2,3,4),false,(150739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[69, 71, 6, 95, 1, 65],⟨areaIndex (2,5,8),false,(629579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[69, 84, 90, 93, 87, 8, 75],⟨areaIndex (4,7,8),true,(98673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[70, 85, 91, 94, 7, 12, 74],⟨areaIndex (5,7,8),true,(129803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[68, 74, 13, 10, 4, 7],⟨areaIndex (0,5,8),true,(78323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[69, 75, 14, 11, 51, 7],⟨areaIndex (1,5,8),true,(18489/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 2, 81, 83, 18, 12],⟨areaIndex (2,4,7),true,(15397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 3, 82, 84, 87, 14, 20],⟨areaIndex (3,7,9),true,(4557/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[9, 4, 5, 78, 80, 15, 0],⟨areaIndex (3,8,9),true,(56953/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(56953/500000)⟩, ⟨areaIndex (3,7,9),true,(4557/40000)⟩, ⟨areaIndex (2,4,7),true,(15397/125000)⟩,
   ⟨areaIndex (1,5,8),true,(18489/125000)⟩, ⟨areaIndex (0,5,8),true,(78323/500000)⟩, ⟨areaIndex (5,7,8),true,(129803/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98673/1000000)⟩, ⟨areaIndex (2,5,8),false,(629579/1000000)⟩, ⟨areaIndex (2,3,4),false,(150739/500000)⟩,
   ⟨areaIndex (0,2,5),true,(169649/500000)⟩, ⟨areaIndex (4,5,7),false,(665729/1000000)⟩, ⟨areaIndex (1,4,5),true,(332637/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[84, 6],⟨areaIndex (2,4,5),true,(698523/1000000)⟩⟩, .regular ⟨.polynomial 20,[104, 5, 80],⟨areaIndex (0,4,5),true,(171323/500000)⟩⟩,
   .regular ⟨.polynomial 21,[96, 5, 81],⟨areaIndex (1,4,5),true,(41739/125000)⟩⟩, .regular ⟨.polynomial 29,[76, 5, 89],⟨areaIndex (4,5,7),false,(665401/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 88, 9],⟨areaIndex (2,5,8),true,(315803/1000000)⟩⟩, .regular ⟨.polynomial 25,[97, 86, 94, 88, 13],⟨areaIndex (3,5,9),true,(107191/500000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 85, 4, 1, 79],⟨areaIndex (0,5,8),true,(158537/1000000)⟩⟩, .regular ⟨.polynomial 27,[62, 86, 4, 2, 80],⟨areaIndex (1,5,8),true,(18631/125000)⟩⟩,
   .regular ⟨.polynomial 12,[111, 1, 87],⟨areaIndex (0,4,5),true,(344537/1000000)⟩⟩, .regular ⟨.polynomial 13,[103, 1, 88],⟨areaIndex (1,4,5),true,(41881/125000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(344537/1000000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (2,3,4),false,(301477/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(301477/1000000)⟩, ⟨areaIndex (0,2,5),true,(344537/1000000)⟩, ⟨areaIndex (1,4,5),true,(41881/125000)⟩,
   ⟨areaIndex (0,4,5),true,(344537/1000000)⟩, ⟨areaIndex (1,5,8),true,(18631/125000)⟩, ⟨areaIndex (0,5,8),true,(158537/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(107191/500000)⟩, ⟨areaIndex (2,5,8),true,(315803/1000000)⟩, ⟨areaIndex (4,5,7),false,(665401/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(41739/125000)⟩, ⟨areaIndex (0,4,5),true,(171323/500000)⟩, ⟨areaIndex (2,4,5),true,(698523/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[89, 91, 5, 115, 1, 85],⟨areaIndex (2,5,8),false,(628951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[89, 104, 110, 113, 5, 8, 93],⟨areaIndex (5,7,8),true,(130367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[87, 93, 9, 29, 3, 5],⟨areaIndex (0,5,8),true,(159767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[88, 94, 10, 30, 70, 5],⟨areaIndex (1,5,8),true,(29891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 2, 100, 102, 15, 31],⟨areaIndex (2,4,7),true,(123299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 3, 101, 103, 106, 11, 17],⟨areaIndex (3,7,9),true,(114039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[14, 4, 24, 97, 99, 12, 0],⟨areaIndex (3,8,9),true,(5697/50000)⟩⟩, .regular ⟨.polynomial 20,[122, 4, 98],⟨areaIndex (0,4,5),true,(345767/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[114, 4, 99],⟨areaIndex (1,4,5),true,(67091/200000)⟩⟩, .regular ⟨.polynomial 29,[94, 4, 107],⟨areaIndex (4,5,7),false,(332639/500000)⟩⟩,
   .regular ⟨.polynomial 22,[108, 106, 8],⟨areaIndex (2,5,8),true,(316367/1000000)⟩⟩, .regular ⟨.polynomial 25,[115, 104, 112, 106, 11],⟨areaIndex (3,5,9),true,(214383/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(214383/1000000)⟩, ⟨areaIndex (2,5,8),true,(316367/1000000)⟩, ⟨areaIndex (4,5,7),false,(332639/500000)⟩,
   ⟨areaIndex (1,4,5),true,(67091/200000)⟩, ⟨areaIndex (0,4,5),true,(345767/1000000)⟩, ⟨areaIndex (3,8,9),true,(5697/50000)⟩,
   ⟨areaIndex (3,7,9),true,(114039/1000000)⟩, ⟨areaIndex (2,4,7),true,(123299/1000000)⟩, ⟨areaIndex (1,5,8),true,(29891/200000)⟩,
   ⟨areaIndex (0,5,8),true,(159767/1000000)⟩, ⟨areaIndex (5,7,8),true,(130367/1000000)⟩, ⟨areaIndex (2,5,8),false,(628951/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[13, 103, 4, 1, 97],⟨areaIndex (0,5,8),true,(160429/1000000)⟩⟩, .regular ⟨.polynomial 27,[80, 104, 4, 2, 98],⟨areaIndex (1,5,8),true,(29963/200000)⟩⟩,
   .regular ⟨.polynomial 12,[129, 1, 105],⟨areaIndex (0,4,5),true,(346429/1000000)⟩⟩, .regular ⟨.polynomial 13,[121, 1, 106],⟨areaIndex (1,4,5),true,(67163/200000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(346429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[106, 108, 4, 132, 0, 102],⟨areaIndex (2,5,8),false,(157181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[106, 121, 127, 130, 4, 7, 110],⟨areaIndex (5,7,8),true,(65273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[104, 110, 8, 46, 2, 4],⟨areaIndex (0,5,8),true,(80433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[105, 111, 9, 47, 87, 4],⟨areaIndex (1,5,8),true,(18743/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 2, 117, 119, 32, 48],⟨areaIndex (2,4,7),true,(123343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 3, 118, 120, 123, 10, 15],⟨areaIndex (3,7,9),true,(28513/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[13, 4, 41, 114, 116, 11, 0],⟨areaIndex (3,8,9),true,(56973/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(56973/500000)⟩, ⟨areaIndex (3,7,9),true,(28513/250000)⟩, ⟨areaIndex (2,4,7),true,(123343/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18743/125000)⟩, ⟨areaIndex (0,5,8),true,(80433/500000)⟩, ⟨areaIndex (5,7,8),true,(65273/500000)⟩,
   ⟨areaIndex (2,5,8),false,(157181/250000)⟩, ⟨areaIndex (0,2,5),true,(346429/1000000)⟩, ⟨areaIndex (1,4,5),true,(67163/200000)⟩,
   ⟨areaIndex (0,4,5),true,(346429/1000000)⟩, ⟨areaIndex (1,5,8),true,(29963/200000)⟩, ⟨areaIndex (0,5,8),true,(160429/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[139, 4, 115],⟨areaIndex (0,4,5),true,(173433/500000)⟩⟩, .regular ⟨.polynomial 21,[131, 4, 116],⟨areaIndex (1,4,5),true,(41993/125000)⟩⟩,
   .regular ⟨.polynomial 29,[111, 4, 124],⟨areaIndex (4,5,7),false,(332617/500000)⟩⟩, .regular ⟨.polynomial 22,[125, 123, 8],⟨areaIndex (2,5,8),true,(158273/500000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 119, 3, 0, 113],⟨areaIndex (0,5,8),true,(80547/500000)⟩⟩, .regular ⟨.polynomial 27,[96, 120, 3, 1, 114],⟨areaIndex (1,5,8),true,(150059/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[145, 1, 121],⟨areaIndex (0,4,5),true,(173547/500000)⟩⟩, .regular ⟨.polynomial 13,[137, 1, 122],⟨areaIndex (1,4,5),true,(336059/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(173547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[122, 124, 4, 148, 0, 118],⟨areaIndex (2,5,8),false,(157161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[122, 137, 143, 146, 4, 6, 126],⟨areaIndex (5,7,8),true,(65301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[120, 126, 7, 62, 2, 4],⟨areaIndex (0,5,8),true,(80623/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(80623/500000)⟩, ⟨areaIndex (5,7,8),true,(65301/500000)⟩, ⟨areaIndex (2,5,8),false,(157161/250000)⟩,
   ⟨areaIndex (0,2,5),true,(173547/500000)⟩, ⟨areaIndex (1,4,5),true,(336059/1000000)⟩, ⟨areaIndex (0,4,5),true,(173547/500000)⟩,
   ⟨areaIndex (1,5,8),true,(150059/1000000)⟩, ⟨areaIndex (0,5,8),true,(80547/500000)⟩, ⟨areaIndex (2,5,8),true,(158273/500000)⟩,
   ⟨areaIndex (4,5,7),false,(332617/500000)⟩, ⟨areaIndex (1,4,5),true,(41993/125000)⟩, ⟨areaIndex (0,4,5),true,(173433/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[121, 127, 8, 63, 103, 4],⟨areaIndex (1,5,8),true,(1501/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 2, 133, 135, 138, 25, 13],⟨areaIndex (3,7,9),true,(22811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[11, 3, 56, 129, 131, 26, 0],⟨areaIndex (3,8,9),true,(28487/250000)⟩⟩, .regular ⟨.polynomial 20,[154, 3, 130],⟨areaIndex (0,4,5),true,(173623/500000)⟩⟩,
   .regular ⟨.polynomial 21,[146, 3, 131],⟨areaIndex (1,4,5),true,(3361/10000)⟩⟩, .regular ⟨.polynomial 22,[139, 137, 6],⟨areaIndex (2,5,8),true,(158301/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 133, 2, 0, 127],⟨areaIndex (0,5,8),true,(80661/500000)⟩⟩, .regular ⟨.polynomial 27,[110, 134, 2, 1, 128],⟨areaIndex (1,5,8),true,(18767/125000)⟩⟩,
   .regular ⟨.polynomial 12,[159, 1, 135],⟨areaIndex (0,4,5),true,(173661/500000)⟩⟩, .regular ⟨.polynomial 13,[151, 1, 136],⟨areaIndex (1,4,5),true,(42017/125000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(173661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[136, 138, 4, 162, 0, 132],⟨areaIndex (2,5,8),false,(628617/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(628617/1000000)⟩, ⟨areaIndex (0,2,5),true,(173661/500000)⟩, ⟨areaIndex (1,4,5),true,(42017/125000)⟩,
   ⟨areaIndex (0,4,5),true,(173661/500000)⟩, ⟨areaIndex (1,5,8),true,(18767/125000)⟩, ⟨areaIndex (0,5,8),true,(80661/500000)⟩,
   ⟨areaIndex (2,5,8),true,(158301/500000)⟩, ⟨areaIndex (1,4,5),true,(3361/10000)⟩, ⟨areaIndex (0,4,5),true,(173623/500000)⟩,
   ⟨areaIndex (3,8,9),true,(28487/250000)⟩, ⟨areaIndex (3,7,9),true,(22811/200000)⟩, ⟨areaIndex (1,5,8),true,(1501/10000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[136, 151, 157, 160, 4, 6, 140],⟨areaIndex (5,7,8),true,(6531/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[134, 140, 7, 76, 2, 4],⟨areaIndex (0,5,8),true,(80687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[135, 141, 8, 77, 117, 4],⟨areaIndex (1,5,8),true,(150149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 2, 147, 149, 156, 146, 145],⟨areaIndex (3,4,7),true,(629/5000)⟩⟩,
   .regular ⟨.polynomial 20,[167, 2, 143],⟨areaIndex (0,4,5),true,(173687/500000)⟩⟩, .regular ⟨.polynomial 21,[159, 2, 144],⟨areaIndex (1,4,5),true,(336149/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[152, 150, 5],⟨areaIndex (2,5,8),true,(15831/50000)⟩⟩, .regular ⟨.polynomial 26,[8, 146, 2, 0, 140],⟨areaIndex (0,5,8),true,(161399/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 147, 2, 1, 141],⟨areaIndex (1,5,8),true,(150161/1000000)⟩⟩, .regular ⟨.polynomial 30,[108, 155, 5, 124, 166, 68, 122],⟨areaIndex (1,4,7),true,(161519/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[173, 2, 149],⟨areaIndex (0,4,5),true,(347399/1000000)⟩⟩, .regular ⟨.polynomial 13,[165, 2, 150],⟨areaIndex (1,4,5),true,(336161/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(336161/1000000)⟩, ⟨areaIndex (0,4,5),true,(347399/1000000)⟩, ⟨areaIndex (1,4,7),true,(161519/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(150161/1000000)⟩, ⟨areaIndex (0,5,8),true,(161399/1000000)⟩, ⟨areaIndex (2,5,8),true,(15831/50000)⟩,
   ⟨areaIndex (1,4,5),true,(336149/1000000)⟩, ⟨areaIndex (0,4,5),true,(173687/500000)⟩, ⟨areaIndex (3,4,7),true,(629/5000)⟩,
   ⟨areaIndex (1,5,8),true,(150149/1000000)⟩, ⟨areaIndex (0,5,8),true,(80687/500000)⟩, ⟨areaIndex (5,7,8),true,(6531/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(347399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[150, 152, 5, 176, 0, 146],⟨areaIndex (2,5,8),false,(9822/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[150, 165, 171, 174, 5, 7, 154],⟨areaIndex (5,7,8),true,(65313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[148, 154, 8, 90, 2, 4],⟨areaIndex (0,5,8),true,(161417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[149, 155, 9, 91, 131, 4],⟨areaIndex (1,5,8),true,(30033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 2, 161, 163, 166, 53, 26],⟨areaIndex (3,7,9),true,(114057/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[181, 2, 157],⟨areaIndex (0,4,5),true,(347417/1000000)⟩⟩, .regular ⟨.polynomial 21,[173, 2, 158],⟨areaIndex (1,4,5),true,(67233/200000)⟩⟩,
   .regular ⟨.polynomial 22,[166, 164, 5],⟨areaIndex (2,5,8),true,(158313/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 160, 2, 0, 154],⟨areaIndex (0,5,8),true,(6457/40000)⟩⟩,
   .regular ⟨.polynomial 27,[137, 161, 2, 1, 155],⟨areaIndex (1,5,8),true,(150169/1000000)⟩⟩, .regular ⟨.polynomial 10,[82, 131, 4, 183, 10, 13, 161],⟨areaIndex (1,5,7),true,(179931/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(179931/1000000)⟩, ⟨areaIndex (1,5,8),true,(150169/1000000)⟩, ⟨areaIndex (0,5,8),true,(6457/40000)⟩,
   ⟨areaIndex (2,5,8),true,(158313/500000)⟩, ⟨areaIndex (1,4,5),true,(67233/200000)⟩, ⟨areaIndex (0,4,5),true,(347417/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(114057/1000000)⟩, ⟨areaIndex (1,5,8),true,(30033/200000)⟩, ⟨areaIndex (0,5,8),true,(161417/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(65313/500000)⟩, ⟨areaIndex (2,5,8),false,(9822/15625)⟩, ⟨areaIndex (0,2,5),true,(347399/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[187, 2, 163],⟨areaIndex (0,4,5),true,(13897/40000)⟩⟩, .regular ⟨.polynomial 13,[179, 2, 164],⟨areaIndex (1,4,5),true,(336169/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(13897/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[164, 166, 5, 190, 135, 17, 3],⟨areaIndex (1,7,8),true,(30679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[165, 167, 6, 191, 1, 161],⟨areaIndex (2,5,8),false,(125721/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[165, 180, 186, 189, 3, 88, 172],⟨areaIndex (4,5,7),true,(342879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[166, 181, 187, 190, 7, 9, 170],⟨areaIndex (5,7,8),true,(32657/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[164, 170, 10, 106, 4, 6],⟨areaIndex (0,5,8),true,(161431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 1, 176, 178, 91, 107],⟨areaIndex (2,4,7),true,(123367/1000000)⟩⟩, .regular ⟨.polynomial 20,[196, 1, 172],⟨areaIndex (0,4,5),true,(347431/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[194, 24, 1],⟨areaIndex (1,2,4),true,(188943/500000)⟩⟩, .regular ⟨.polynomial 32,[195, 7, 179],⟨areaIndex (1,2,8),true,(77179/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(77179/250000)⟩, ⟨areaIndex (1,2,4),true,(188943/500000)⟩, ⟨areaIndex (0,4,5),true,(347431/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(123367/1000000)⟩, ⟨areaIndex (0,5,8),true,(161431/1000000)⟩, ⟨areaIndex (5,7,8),true,(32657/250000)⟩,
   ⟨areaIndex (4,5,7),true,(342879/1000000)⟩, ⟨areaIndex (2,5,8),false,(125721/200000)⟩, ⟨areaIndex (1,7,8),true,(30679/250000)⟩,
   ⟨areaIndex (0,2,5),true,(13897/40000)⟩, ⟨areaIndex (1,4,5),true,(336169/1000000)⟩, ⟨areaIndex (0,4,5),true,(13897/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[182, 180, 5],⟨areaIndex (2,5,8),true,(79157/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 176, 3, 0, 170],⟨areaIndex (0,5,8),true,(80717/500000)⟩⟩,
   .regular ⟨.polynomial 10,[97, 146, 4, 198, 11, 28, 176],⟨areaIndex (1,5,7),true,(179937/1000000)⟩⟩, .regular ⟨.polynomial 12,[202, 1, 178],⟨areaIndex (0,4,5),true,(173717/500000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (0,2,5),true,(173717/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[178, 180, 3, 204, 149, 31, 2],⟨areaIndex (1,7,8),true,(122717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[177, 9, 32, 202, 212, 1, 2],⟨areaIndex (0,5,7),true,(11029/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[176, 182, 6, 118, 2, 3],⟨areaIndex (0,5,8),true,(40359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[177, 183, 7, 119, 92, 157],⟨areaIndex (2,3,8),false,(61783/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(61783/125000)⟩, ⟨areaIndex (0,5,8),true,(40359/250000)⟩, ⟨areaIndex (0,5,7),true,(11029/62500)⟩,
   ⟨areaIndex (1,7,8),true,(122717/1000000)⟩, ⟨areaIndex (0,2,5),true,(173717/500000)⟩, ⟨areaIndex (0,4,5),true,(173717/500000)⟩,
   ⟨areaIndex (1,5,7),true,(179937/1000000)⟩, ⟨areaIndex (0,5,8),true,(80717/500000)⟩, ⟨areaIndex (2,5,8),true,(79157/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(173717/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(11029/62500)⟩,
   ⟨areaIndex (0,5,8),true,(40359/250000)⟩, ⟨areaIndex (1,2,4),true,(188943/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(77179/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(122717/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(301477/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,8),false,(61783/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(698523/1000000)⟩, ⟨areaIndex (2,4,7),true,(123367/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(135339/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(214383/1000000)⟩, ⟨areaIndex (3,7,9),true,(114057/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(342879/1000000)⟩, ⟨areaIndex (4,7,8),true,(98673/1000000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmStage0
