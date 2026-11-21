module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmStage0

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,5),true,(48171483841/200000000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (48171483841/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 5 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 7 0 2 3 4

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 0 2 4 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 3 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 1 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,2,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,4,7) 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (2,5,8) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (4,5,7) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 1 3 4 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 8 0 2 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 4 1 2 5 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 36, 17],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 32, 17],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 15, 38, 18, 0],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 10, 34, 0, 2],⟨areaIndex (2,4,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 12, 27, 13, 4],⟨areaIndex (1,5,8),true,(10459/100000)⟩⟩, .regular ⟨.polynomial 5,[20, 29, 18, 31, 19, 30, 9],⟨areaIndex (5,7,8),true,(105591/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 45, 40, 33, 44, 31, 12],⟨areaIndex (1,4,7),true,(112927/1000000)⟩⟩, .regular ⟨.polynomial 7,[25, 46, 40, 34, 44, 0, 12],⟨areaIndex (1,5,7),true,(18987/200000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 5, 33, 46, 47, 30, 11],⟨areaIndex (0,3,7),true,(117879/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 6, 1, 31, 34, 27, 12],⟨areaIndex (3,5,7),true,(154087/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 46, 7],⟨areaIndex (0,4,7),false,(341677/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 42, 7],⟨areaIndex (0,2,8),false,(17043/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(17043/25000)⟩, ⟨areaIndex (0,4,7),false,(341677/500000)⟩, ⟨areaIndex (3,5,7),true,(154087/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(117879/1000000)⟩, ⟨areaIndex (1,5,7),true,(18987/200000)⟩, ⟨areaIndex (1,4,7),true,(112927/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(105591/1000000)⟩, ⟨areaIndex (1,5,8),true,(10459/100000)⟩, ⟨areaIndex (2,4,8),true,(106857/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 25, 6],⟨areaIndex (2,5,8),true,(291591/1000000)⟩⟩, .regular ⟨.polynomial 13,[41],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[33],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[21, 12, 47, 51, 53, 17],⟨areaIndex (2,5,8),false,(41903/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 30, 46, 53, 55, 13],⟨areaIndex (2,4,7),true,(27313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[7, 25, 47, 49, 56, 0],⟨areaIndex (2,4,8),true,(109317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[23, 39, 44, 46, 42, 37, 31],⟨areaIndex (4,5,7),true,(76673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[24, 40, 45, 47, 15, 7, 29],⟨areaIndex (5,7,8),true,(24233/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 11, 36, 41, 64, 63, 61],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[23, 2, 37, 4, 27, 55],⟨areaIndex (0,4,7),false,(3339/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[24, 3, 38, 5, 24],⟨areaIndex (4,5,7),false,(27173/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(27173/40000)⟩, ⟨areaIndex (0,4,7),false,(3339/5000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(24233/200000)⟩, ⟨areaIndex (4,5,7),true,(76673/250000)⟩, ⟨areaIndex (2,4,8),true,(109317/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(27313/250000)⟩, ⟨areaIndex (2,5,8),false,(41903/62500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(291591/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 3, 37, 39, 42, 5],⟨areaIndex (2,4,7),true,(11143/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 4, 38, 40, 47, 37, 36],⟨areaIndex (3,4,7),true,(24679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[26, 34, 35, 37, 17, 58, 56],⟨areaIndex (0,7,8),true,(126579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 6, 34, 35, 49, 48, 47],⟨areaIndex (2,3,8),true,(35437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[4, 7, 35, 36, 46, 3],⟨areaIndex (2,4,8),true,(110263/1000000)⟩⟩, .regular ⟨.polynomial 16,[65, 2, 42],⟨areaIndex (0,2,8),true,(312579/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[61, 3, 37],⟨areaIndex (0,4,7),true,(312579/1000000)⟩⟩, .regular ⟨.polynomial 18,[46, 44, 10],⟨areaIndex (2,5,8),true,(61433/200000)⟩⟩,
   .regular ⟨.polynomial 19,[40, 39, 11],⟨areaIndex (4,5,7),true,(61433/200000)⟩⟩, .regular ⟨.polynomial 20,[51, 46, 4, 48, 16],⟨areaIndex (2,4,7),true,(111561/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[62, 46, 60, 56, 19],⟨areaIndex (1,3,4),true,(44071/250000)⟩⟩, .regular ⟨.polynomial 22,[56, 45, 54, 47, 19],⟨areaIndex (3,5,9),true,(105607/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(105607/500000)⟩, ⟨areaIndex (1,3,4),true,(44071/250000)⟩, ⟨areaIndex (2,4,7),true,(111561/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61433/200000)⟩, ⟨areaIndex (2,5,8),true,(61433/200000)⟩, ⟨areaIndex (0,4,7),true,(312579/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(312579/1000000)⟩, ⟨areaIndex (2,4,8),true,(110263/1000000)⟩, ⟨areaIndex (2,3,8),true,(35437/250000)⟩,
   ⟨areaIndex (0,7,8),true,(126579/1000000)⟩, ⟨areaIndex (3,4,7),true,(24679/200000)⟩, ⟨areaIndex (2,4,7),true,(11143/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[74, 43, 67, 2, 13],⟨areaIndex (2,4,8),true,(22437/200000)⟩⟩, .regular ⟨.polynomial 23,[77, 55, 70, 23, 39],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 46, 61, 6, 39],⟨areaIndex (1,5,8),true,(113353/1000000)⟩⟩, .regular ⟨.polynomial 8,[81, 5, 64, 77, 17, 61, 42],⟨areaIndex (0,3,7),true,(120259/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 55, 14, 26, 65, 58, 25],⟨areaIndex (1,4,7),true,(32001/200000)⟩⟩, .regular ⟨.polynomial 26,[79, 50, 74, 13, 3, 52, 42],⟨areaIndex (0,3,8),true,(98993/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[47, 73, 5],⟨areaIndex (0,2,8),false,(84549/125000)⟩⟩, .regular ⟨.polynomial 27,[1, 74, 54],⟨areaIndex (0,3,4),true,(284993/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 10, 59],⟨areaIndex (4,5,7),false,(84627/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[50, 8, 76, 15, 7, 46],⟨areaIndex (2,5,8),false,(663331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 59, 19, 82, 2, 68, 57],⟨areaIndex (3,4,7),true,(24831/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[51, 67, 72, 74, 8, 15, 56],⟨areaIndex (5,7,8),true,(62213/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(62213/500000)⟩, ⟨areaIndex (3,4,7),true,(24831/200000)⟩, ⟨areaIndex (2,5,8),false,(663331/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(84627/125000)⟩, ⟨areaIndex (0,3,4),true,(284993/1000000)⟩, ⟨areaIndex (0,2,8),false,(84549/125000)⟩,
   ⟨areaIndex (0,3,8),true,(98993/1000000)⟩, ⟨areaIndex (1,4,7),true,(32001/200000)⟩, ⟨areaIndex (0,3,7),true,(120259/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(113353/1000000)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (2,4,8),true,(22437/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[51, 14, 7, 75, 88, 10, 81],⟨areaIndex (0,5,7),true,(23747/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[50, 16, 64, 15, 54, 82],⟨areaIndex (0,4,7),false,(20789/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[51, 58, 18, 13, 69, 60, 14],⟨areaIndex (3,8,9),true,(108043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 3, 64, 66, 69, 14],⟨areaIndex (2,4,7),true,(28257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 4, 65, 67, 71, 16, 1],⟨areaIndex (3,7,9),true,(55841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[53, 61, 62, 64, 13, 22, 4],⟨areaIndex (0,7,8),true,(6683/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 6, 61, 62, 76, 75, 74],⟨areaIndex (2,3,8),true,(142037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[10, 7, 62, 63, 65, 19, 2],⟨areaIndex (3,8,9),true,(22361/200000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 2, 69],⟨areaIndex (0,2,8),true,(15983/50000)⟩⟩, .regular ⟨.polynomial 17,[88, 3, 64],⟨areaIndex (0,4,7),true,(15983/50000)⟩⟩,
   .regular ⟨.polynomial 29,[59, 6, 73],⟨areaIndex (4,5,7),false,(675549/1000000)⟩⟩, .regular ⟨.polynomial 18,[74, 72, 11],⟨areaIndex (2,5,8),true,(155213/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(155213/500000)⟩, ⟨areaIndex (4,5,7),false,(675549/1000000)⟩, ⟨areaIndex (0,4,7),true,(15983/50000)⟩,
   ⟨areaIndex (0,2,8),true,(15983/50000)⟩, ⟨areaIndex (3,8,9),true,(22361/200000)⟩, ⟨areaIndex (2,3,8),true,(142037/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6683/50000)⟩, ⟨areaIndex (3,7,9),true,(55841/500000)⟩, ⟨areaIndex (2,4,7),true,(28257/250000)⟩,
   ⟨areaIndex (3,8,9),true,(108043/1000000)⟩, ⟨areaIndex (0,4,7),false,(20789/31250)⟩, ⟨areaIndex (0,5,7),true,(23747/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[68, 67, 12],⟨areaIndex (4,5,7),true,(155213/500000)⟩⟩, .regular ⟨.polynomial 3,[99, 68, 92, 9, 11],⟨areaIndex (2,4,8),true,(5641/50000)⟩⟩,
   .regular ⟨.polynomial 24,[48, 70, 85, 2, 63],⟨areaIndex (1,5,8),true,(28561/250000)⟩⟩, .regular ⟨.polynomial 8,[105, 11, 88, 101, 41, 85, 66],⟨areaIndex (0,3,7),true,(24109/200000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 79, 17, 50, 89, 82, 49],⟨areaIndex (1,4,7),true,(160299/1000000)⟩⟩, .regular ⟨.polynomial 26,[103, 74, 98, 10, 27, 76, 66],⟨areaIndex (0,3,8),true,(6189/62500)⟩⟩,
   .regular ⟨.polynomial 11,[71, 97, 4],⟨areaIndex (0,2,8),false,(675757/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 98, 78],⟨areaIndex (0,3,4),true,(8907/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[73, 6, 99, 11, 30, 69],⟨areaIndex (2,5,8),false,(331311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 82, 15, 105, 1, 91, 80],⟨areaIndex (3,4,7),true,(24891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[74, 90, 95, 97, 7, 10, 79],⟨areaIndex (5,7,8),true,(124983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[74, 19, 6, 98, 111, 33, 104],⟨areaIndex (0,5,7),true,(5937/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(5937/62500)⟩, ⟨areaIndex (5,7,8),true,(124983/1000000)⟩, ⟨areaIndex (3,4,7),true,(24891/200000)⟩,
   ⟨areaIndex (2,5,8),false,(331311/500000)⟩, ⟨areaIndex (0,3,4),true,(8907/31250)⟩, ⟨areaIndex (0,2,8),false,(675757/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(6189/62500)⟩, ⟨areaIndex (1,4,7),true,(160299/1000000)⟩, ⟨areaIndex (0,3,7),true,(24109/200000)⟩,
   ⟨areaIndex (1,5,8),true,(28561/250000)⟩, ⟨areaIndex (2,4,8),true,(5641/50000)⟩, ⟨areaIndex (4,5,7),true,(155213/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[73, 11, 87, 20, 77, 105],⟨areaIndex (0,4,7),false,(331813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 2, 86, 88, 91, 11],⟨areaIndex (2,4,7),true,(56619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 3, 87, 89, 93, 38, 18],⟨areaIndex (3,7,9),true,(11223/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[75, 83, 84, 86, 11, 17, 3],⟨areaIndex (0,7,8),true,(33709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[17, 5, 83, 84, 98, 97, 96],⟨areaIndex (2,3,8),true,(35541/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[18, 6, 84, 85, 87, 41, 2],⟨areaIndex (3,8,9),true,(111921/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[114, 2, 91],⟨areaIndex (0,2,8),true,(80209/250000)⟩⟩, .regular ⟨.polynomial 17,[110, 3, 86],⟨areaIndex (0,4,7),true,(80209/250000)⟩⟩,
   .regular ⟨.polynomial 29,[81, 6, 95],⟨areaIndex (4,5,7),false,(675339/1000000)⟩⟩, .regular ⟨.polynomial 18,[96, 94, 10],⟨areaIndex (2,5,8),true,(310983/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 89, 11],⟨areaIndex (4,5,7),true,(310983/1000000)⟩⟩, .regular ⟨.polynomial 3,[121, 90, 114, 9, 10],⟨areaIndex (2,4,8),true,(181/1600)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(181/1600)⟩, ⟨areaIndex (4,5,7),true,(310983/1000000)⟩, ⟨areaIndex (2,5,8),true,(310983/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(675339/1000000)⟩, ⟨areaIndex (0,4,7),true,(80209/250000)⟩, ⟨areaIndex (0,2,8),true,(80209/250000)⟩,
   ⟨areaIndex (3,8,9),true,(111921/1000000)⟩, ⟨areaIndex (2,3,8),true,(35541/250000)⟩, ⟨areaIndex (0,7,8),true,(33709/250000)⟩,
   ⟨areaIndex (3,7,9),true,(11223/100000)⟩, ⟨areaIndex (2,4,7),true,(56619/500000)⟩, ⟨areaIndex (0,4,7),false,(331813/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[70, 92, 107, 2, 85],⟨areaIndex (1,5,8),true,(28599/250000)⟩⟩, .regular ⟨.polynomial 8,[127, 11, 110, 123, 63, 107, 88],⟨areaIndex (0,3,7),true,(60293/500000)⟩⟩,
   .regular ⟨.polynomial 25,[51, 101, 16, 72, 111, 104, 71],⟨areaIndex (1,4,7),true,(32083/200000)⟩⟩, .regular ⟨.polynomial 26,[125, 96, 120, 10, 49, 98, 88],⟨areaIndex (0,3,8),true,(99037/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[93, 119, 4],⟨areaIndex (0,2,8),false,(168863/250000)⟩⟩, .regular ⟨.polynomial 27,[1, 120, 100],⟨areaIndex (0,3,4),true,(285037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[95, 6, 121, 11, 52, 91],⟨areaIndex (2,5,8),false,(662281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 104, 15, 127, 1, 113, 102],⟨areaIndex (3,4,7),true,(24903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[96, 112, 117, 119, 7, 10, 101],⟨areaIndex (5,7,8),true,(62539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[96, 19, 6, 120, 133, 55, 126],⟨areaIndex (0,5,7),true,(94993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[95, 11, 109, 20, 99, 127],⟨areaIndex (0,4,7),false,(331697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 2, 108, 110, 113, 11],⟨areaIndex (2,4,7),true,(113339/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(113339/1000000)⟩, ⟨areaIndex (0,4,7),false,(331697/500000)⟩, ⟨areaIndex (0,5,7),true,(94993/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(62539/500000)⟩, ⟨areaIndex (3,4,7),true,(24903/200000)⟩, ⟨areaIndex (2,5,8),false,(662281/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(285037/1000000)⟩, ⟨areaIndex (0,2,8),false,(168863/250000)⟩, ⟨areaIndex (0,3,8),true,(99037/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(32083/200000)⟩, ⟨areaIndex (0,3,7),true,(60293/500000)⟩, ⟨areaIndex (1,5,8),true,(28599/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 3, 109, 111, 115, 60, 18],⟨areaIndex (3,7,9),true,(112257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[97, 105, 106, 108, 11, 17, 3],⟨areaIndex (0,7,8),true,(13503/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[17, 5, 105, 106, 120, 119, 118],⟨areaIndex (2,3,8),true,(142183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[18, 6, 106, 107, 109, 63, 2],⟨areaIndex (3,8,9),true,(11193/100000)⟩⟩,
   .regular ⟨.polynomial 16,[136, 2, 113],⟨areaIndex (0,2,8),true,(32103/100000)⟩⟩, .regular ⟨.polynomial 17,[132, 3, 108],⟨areaIndex (0,4,7),true,(32103/100000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 6, 117],⟨areaIndex (4,5,7),false,(337619/500000)⟩⟩, .regular ⟨.polynomial 18,[118, 116, 10],⟨areaIndex (2,5,8),true,(155539/500000)⟩⟩,
   .regular ⟨.polynomial 19,[112, 111, 11],⟨areaIndex (4,5,7),true,(155539/500000)⟩⟩, .regular ⟨.polynomial 3,[143, 112, 136, 9, 10],⟨areaIndex (2,4,8),true,(113179/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[92, 114, 129, 2, 107],⟨areaIndex (1,5,8),true,(57211/500000)⟩⟩, .regular ⟨.polynomial 8,[149, 11, 132, 145, 85, 129, 110],⟨areaIndex (0,3,7),true,(24121/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(24121/200000)⟩, ⟨areaIndex (1,5,8),true,(57211/500000)⟩, ⟨areaIndex (2,4,8),true,(113179/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(155539/500000)⟩, ⟨areaIndex (2,5,8),true,(155539/500000)⟩, ⟨areaIndex (4,5,7),false,(337619/500000)⟩,
   ⟨areaIndex (0,4,7),true,(32103/100000)⟩, ⟨areaIndex (0,2,8),true,(32103/100000)⟩, ⟨areaIndex (3,8,9),true,(11193/100000)⟩,
   ⟨areaIndex (2,3,8),true,(142183/1000000)⟩, ⟨areaIndex (0,7,8),true,(13503/100000)⟩, ⟨areaIndex (3,7,9),true,(112257/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[73, 123, 16, 94, 133, 126, 93],⟨areaIndex (1,4,7),true,(80219/500000)⟩⟩, .regular ⟨.polynomial 26,[147, 118, 142, 10, 71, 120, 110],⟨areaIndex (0,3,8),true,(99039/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[115, 141, 4],⟨areaIndex (0,2,8),false,(337699/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 142, 122],⟨areaIndex (0,3,4),true,(285039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[117, 6, 143, 11, 74, 113],⟨areaIndex (2,5,8),false,(662221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 126, 15, 149, 1, 135, 124],⟨areaIndex (3,4,7),true,(4981/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[118, 134, 139, 141, 7, 10, 123],⟨areaIndex (5,7,8),true,(62547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[118, 19, 6, 142, 155, 77, 148],⟨areaIndex (0,5,7),true,(47497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[117, 11, 131, 20, 121, 149],⟨areaIndex (0,4,7),false,(331641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 2, 130, 132, 135, 11],⟨areaIndex (2,4,7),true,(113357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 3, 131, 133, 137, 82, 18],⟨areaIndex (3,7,9),true,(5613/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[119, 127, 128, 130, 11, 17, 3],⟨areaIndex (0,7,8),true,(27013/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27013/200000)⟩, ⟨areaIndex (3,7,9),true,(5613/50000)⟩, ⟨areaIndex (2,4,7),true,(113357/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(331641/500000)⟩, ⟨areaIndex (0,5,7),true,(47497/500000)⟩, ⟨areaIndex (5,7,8),true,(62547/500000)⟩,
   ⟨areaIndex (3,4,7),true,(4981/40000)⟩, ⟨areaIndex (2,5,8),false,(662221/1000000)⟩, ⟨areaIndex (0,3,4),true,(285039/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(337699/500000)⟩, ⟨areaIndex (0,3,8),true,(99039/1000000)⟩, ⟨areaIndex (1,4,7),true,(80219/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[17, 5, 127, 128, 142, 141, 140],⟨areaIndex (2,3,8),true,(142191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[18, 6, 128, 129, 131, 85, 2],⟨areaIndex (3,8,9),true,(55967/500000)⟩⟩,
   .regular ⟨.polynomial 16,[158, 2, 135],⟨areaIndex (0,2,8),true,(64213/200000)⟩⟩, .regular ⟨.polynomial 17,[154, 3, 130],⟨areaIndex (0,4,7),true,(64213/200000)⟩⟩,
   .regular ⟨.polynomial 18,[139, 137, 9],⟨areaIndex (2,5,8),true,(155547/500000)⟩⟩, .regular ⟨.polynomial 19,[133, 132, 10],⟨areaIndex (4,5,7),true,(155547/500000)⟩⟩,
   .regular ⟨.polynomial 3,[164, 133, 157, 8, 9],⟨areaIndex (2,4,8),true,(113201/1000000)⟩⟩, .regular ⟨.polynomial 24,[113, 135, 150, 2, 128],⟨areaIndex (1,5,8),true,(114427/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[114, 4, 143, 169, 155, 161, 133],⟨areaIndex (1,5,7),true,(126679/1000000)⟩⟩, .regular ⟨.polynomial 8,[171, 11, 154, 167, 107, 151, 132],⟨areaIndex (0,3,7),true,(120609/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[95, 145, 16, 116, 155, 148, 115],⟨areaIndex (1,4,7),true,(80221/500000)⟩⟩, .regular ⟨.polynomial 26,[169, 140, 164, 10, 93, 142, 132],⟨areaIndex (0,3,8),true,(619/6250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(619/6250)⟩, ⟨areaIndex (1,4,7),true,(80221/500000)⟩, ⟨areaIndex (0,3,7),true,(120609/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(126679/1000000)⟩, ⟨areaIndex (1,5,8),true,(114427/1000000)⟩, ⟨areaIndex (2,4,8),true,(113201/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(155547/500000)⟩, ⟨areaIndex (2,5,8),true,(155547/500000)⟩, ⟨areaIndex (0,4,7),true,(64213/200000)⟩,
   ⟨areaIndex (0,2,8),true,(64213/200000)⟩, ⟨areaIndex (3,8,9),true,(55967/500000)⟩, ⟨areaIndex (2,3,8),true,(142191/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[137, 163, 5],⟨areaIndex (0,2,8),false,(42211/62500)⟩⟩, .regular ⟨.polynomial 27,[1, 164, 144],⟨areaIndex (0,3,4),true,(3563/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[139, 7, 165, 11, 96, 135],⟨areaIndex (2,5,8),false,(165549/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 148, 15, 171, 1, 157, 146],⟨areaIndex (3,4,7),true,(7783/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[140, 156, 161, 163, 8, 11, 145],⟨areaIndex (5,7,8),true,(125097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[138, 11, 152, 19, 142, 170],⟨areaIndex (0,4,7),false,(331631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 1, 151, 153, 156, 11],⟨areaIndex (2,4,7),true,(28341/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 2, 152, 154, 158, 103, 17],⟨areaIndex (3,7,9),true,(112261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[140, 148, 149, 151, 10, 16, 24],⟨areaIndex (0,7,8),true,(135071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[141, 149, 150, 152, 166, 10, 12],⟨areaIndex (1,7,8),true,(54551/500000)⟩⟩,
   .regular ⟨.polynomial 16,[178, 1, 155],⟨areaIndex (0,2,8),true,(321071/1000000)⟩⟩, .regular ⟨.polynomial 31,[170, 1, 156],⟨areaIndex (1,2,8),true,(147551/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(147551/500000)⟩, ⟨areaIndex (0,2,8),true,(321071/1000000)⟩, ⟨areaIndex (1,7,8),true,(54551/500000)⟩,
   ⟨areaIndex (0,7,8),true,(135071/1000000)⟩, ⟨areaIndex (3,7,9),true,(112261/1000000)⟩, ⟨areaIndex (2,4,7),true,(28341/250000)⟩,
   ⟨areaIndex (0,4,7),false,(331631/500000)⟩, ⟨areaIndex (5,7,8),true,(125097/1000000)⟩, ⟨areaIndex (3,4,7),true,(7783/62500)⟩,
   ⟨areaIndex (2,5,8),false,(165549/250000)⟩, ⟨areaIndex (0,3,4),true,(3563/12500)⟩, ⟨areaIndex (0,2,8),false,(42211/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[159, 157, 7],⟨areaIndex (2,5,8),true,(311097/1000000)⟩⟩, .regular ⟨.polynomial 19,[153, 152, 8],⟨areaIndex (4,5,7),true,(311097/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[184, 153, 177, 7, 8],⟨areaIndex (2,4,8),true,(22641/200000)⟩⟩, .regular ⟨.polynomial 8,[189, 8, 172, 185, 125, 169, 150],⟨areaIndex (0,3,7),true,(12061/100000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 163, 12, 134, 173, 166, 133],⟨areaIndex (1,4,7),true,(160443/1000000)⟩⟩, .regular ⟨.polynomial 32,[185, 1, 169],⟨areaIndex (0,2,3),true,(30661/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[155, 3, 181, 7, 112, 151],⟨areaIndex (2,5,8),false,(41387/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[152, 5, 166, 12, 156, 184],⟨areaIndex (0,4,7),false,(331627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[153, 160, 7, 5, 136, 137],⟨areaIndex (2,3,8),false,(124623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 16, 166, 168, 171, 6],⟨areaIndex (2,4,7),true,(56683/500000)⟩⟩,
   .regular ⟨.polynomial 33,[181, 5, 0],⟨areaIndex (1,2,4),true,(366809/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 165, 21, 174, 139],⟨areaIndex (0,3,9),true,(35963/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(35963/200000)⟩, ⟨areaIndex (1,2,4),true,(366809/1000000)⟩, ⟨areaIndex (2,4,7),true,(56683/500000)⟩,
   ⟨areaIndex (2,3,8),false,(124623/250000)⟩, ⟨areaIndex (0,4,7),false,(331627/500000)⟩, ⟨areaIndex (2,5,8),false,(41387/62500)⟩,
   ⟨areaIndex (0,2,3),true,(30661/100000)⟩, ⟨areaIndex (1,4,7),true,(160443/1000000)⟩, ⟨areaIndex (0,3,7),true,(12061/100000)⟩,
   ⟨areaIndex (2,4,8),true,(22641/200000)⟩, ⟨areaIndex (4,5,7),true,(311097/1000000)⟩, ⟨areaIndex (2,5,8),true,(311097/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[194, 163, 187, 2, 4],⟨areaIndex (2,4,8),true,(113207/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(113207/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(35963/200000)⟩, ⟨areaIndex (0,5,7),true,(47497/500000)⟩,
   ⟨areaIndex (1,2,4),true,(366809/1000000)⟩, ⟨areaIndex (1,2,8),true,(147551/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,8),false,(124623/250000)⟩,
   ⟨areaIndex (2,4,8),true,(113207/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(105607/500000)⟩, ⟨areaIndex (3,7,9),true,(112261/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmStage0
