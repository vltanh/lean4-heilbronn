module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 2 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,7,8)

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

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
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

def relation24 : Relation := .fan (0,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 7 0 1 2 4

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 30, 17],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 22, 17],⟨areaIndex (3,5,7),false,(12093/15625)⟩⟩,
   .regular ⟨.polynomial 2,[2, 20, 18],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 20, 11],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 23, 40, 32, 10],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 19, 40, 22, 4],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 21, 28, 23, 6],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 7,[29, 21, 0, 23, 3],⟨areaIndex (2,3,7),true,(26897/250000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 30, 40, 3, 10],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩, .regular ⟨.polynomial 9,[28, 18, 24, 22, 10],⟨areaIndex (4,5,8),true,(11783/125000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 34, 24, 36, 25, 35, 14],⟨areaIndex (5,7,8),true,(105591/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 20, 18, 33, 25, 24, 9],⟨areaIndex (2,4,8),true,(107211/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(107211/1000000)⟩, ⟨areaIndex (5,7,8),true,(105591/1000000)⟩, ⟨areaIndex (4,5,8),true,(11783/125000)⟩,
   ⟨areaIndex (0,2,5),true,(11763/125000)⟩, ⟨areaIndex (2,3,7),true,(26897/250000)⟩, ⟨areaIndex (2,3,8),true,(11069/100000)⟩,
   ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (3,5,7),false,(12093/15625)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 19, 21, 6, 27, 24, 9],⟨areaIndex (2,3,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 13,[36, 2, 26, 27, 35, 20, 13],⟨areaIndex (3,7,8),true,(48603/500000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 49, 8],⟨areaIndex (0,4,7),false,(341677/500000)⟩⟩, .regular ⟨.polynomial 15,[21, 45, 3],⟨areaIndex (0,2,8),false,(340683/500000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 41, 8],⟨areaIndex (1,2,3),true,(73397/250000)⟩⟩, .regular ⟨.polynomial 17,[33, 31, 6],⟨areaIndex (2,5,8),true,(291591/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 4, 7],⟨areaIndex (3,5,7),true,(295797/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 26, 8],⟨areaIndex (4,5,7),true,(58571/200000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(73397/250000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[41],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[7, 37, 52, 58, 60, 11],⟨areaIndex (2,4,7),true,(109357/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(109357/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(73397/250000)⟩, ⟨areaIndex (4,5,7),true,(58571/200000)⟩, ⟨areaIndex (3,5,7),true,(295797/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(291591/1000000)⟩, ⟨areaIndex (1,2,3),true,(73397/250000)⟩, ⟨areaIndex (0,2,8),false,(340683/500000)⟩,
   ⟨areaIndex (0,4,7),false,(341677/500000)⟩, ⟨areaIndex (3,7,8),true,(48603/500000)⟩, ⟨areaIndex (2,3,8),true,(901/6250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[9, 31, 53, 54, 61, 0],⟨areaIndex (2,4,8),true,(109331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[29, 17, 50, 52, 63, 59, 56],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[4, 7, 42, 18, 68, 67, 65],⟨areaIndex (0,1,7),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 36, 9, 14, 69, 68, 66],⟨areaIndex (0,1,8),true,(111697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[6, 37, 10, 15, 19, 60],⟨areaIndex (0,5,8),true,(6209/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[7, 38, 11, 16, 7],⟨areaIndex (2,5,8),false,(8373/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 39, 12, 17, 49, 43],⟨areaIndex (4,5,8),true,(50529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[31, 11, 47, 7, 9, 44],⟨areaIndex (3,5,7),false,(688997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[32, 12, 48, 8, 32],⟨areaIndex (4,5,7),false,(33961/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 22, 47, 49, 55, 20],⟨areaIndex (2,3,7),true,(116369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 23, 48, 50, 53, 9],⟨areaIndex (2,4,7),true,(111533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 24, 42, 4, 58, 57, 1],⟨areaIndex (2,3,8),true,(97889/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(97889/500000)⟩, ⟨areaIndex (2,4,7),true,(111533/1000000)⟩, ⟨areaIndex (2,3,7),true,(116369/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(33961/50000)⟩, ⟨areaIndex (3,5,7),false,(688997/1000000)⟩, ⟨areaIndex (4,5,8),true,(50529/500000)⟩,
   ⟨areaIndex (2,5,8),false,(8373/12500)⟩, ⟨areaIndex (0,5,8),true,(6209/62500)⟩, ⟨areaIndex (0,1,8),true,(111697/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(98963/1000000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (2,4,8),true,(109331/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 25, 43, 5, 55, 1],⟨areaIndex (2,4,8),true,(55809/500000)⟩⟩, .regular ⟨.polynomial 23,[51, 23],⟨areaIndex (2,3,5),true,(21783/31250)⟩⟩,
   .regular ⟨.polynomial 24,[73, 12, 52],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 25,[70, 10, 48],⟨areaIndex (0,3,5),true,(8917/31250)⟩⟩,
   .regular ⟨.polynomial 26,[18, 4, 49],⟨areaIndex (2,5,8),false,(309111/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 55, 5, 57, 0],⟨areaIndex (2,3,7),true,(13431/100000)⟩⟩,
   .regular ⟨.polynomial 27,[61, 56, 5, 58, 1],⟨areaIndex (2,4,7),true,(12119/100000)⟩⟩, .regular ⟨.polynomial 8,[82, 5, 3, 22, 45],⟨areaIndex (0,2,5),true,(75037/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 53, 4, 26, 22],⟨areaIndex (0,5,8),true,(107123/1000000)⟩⟩, .regular ⟨.polynomial 10,[61, 69, 59, 71, 27, 70, 49],⟨areaIndex (5,7,8),true,(107279/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 55, 53, 8, 60, 59, 14],⟨areaIndex (2,4,8),true,(61499/500000)⟩⟩, .regular ⟨.polynomial 13,[70, 1, 60, 61, 9, 54, 47],⟨areaIndex (3,7,8),true,(24439/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24439/250000)⟩, ⟨areaIndex (2,4,8),true,(61499/500000)⟩, ⟨areaIndex (5,7,8),true,(107279/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(107123/1000000)⟩, ⟨areaIndex (0,2,5),true,(75037/500000)⟩, ⟨areaIndex (2,4,7),true,(12119/100000)⟩,
   ⟨areaIndex (2,3,7),true,(13431/100000)⟩, ⟨areaIndex (2,5,8),false,(309111/500000)⟩, ⟨areaIndex (0,3,5),true,(8917/31250)⟩,
   ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,5),true,(21783/31250)⟩, ⟨areaIndex (2,4,8),true,(55809/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[79, 3, 57],⟨areaIndex (0,3,5),true,(293123/1000000)⟩⟩, .regular ⟨.polynomial 16,[76, 74, 7],⟨areaIndex (1,2,3),true,(32031/100000)⟩⟩,
   .regular ⟨.polynomial 30,[50, 7, 66],⟨areaIndex (4,5,7),false,(667387/1000000)⟩⟩, .regular ⟨.polynomial 17,[67, 65, 5],⟨areaIndex (2,5,8),true,(293279/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 59, 6],⟨areaIndex (4,5,7),true,(301337/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(32031/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[58, 12, 79, 81, 26, 15, 85],⟨areaIndex (0,7,8),true,(124883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[33, 64, 3, 19, 97, 96, 94],⟨areaIndex (0,1,8),true,(22361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[34, 65, 4, 20, 12, 7],⟨areaIndex (0,5,8),true,(110169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[35, 66, 5, 21, 76, 70],⟨areaIndex (4,5,8),true,(101231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[58, 5, 74, 15, 36, 71],⟨areaIndex (3,5,7),false,(676823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[18, 13, 73, 75, 78, 12],⟨areaIndex (2,4,7),true,(61451/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(61451/500000)⟩, ⟨areaIndex (3,5,7),false,(676823/1000000)⟩, ⟨areaIndex (4,5,8),true,(101231/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(110169/1000000)⟩, ⟨areaIndex (0,1,8),true,(22361/200000)⟩, ⟨areaIndex (0,7,8),true,(124883/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(32031/100000)⟩, ⟨areaIndex (4,5,7),true,(301337/1000000)⟩, ⟨areaIndex (2,5,8),true,(293279/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(667387/1000000)⟩, ⟨areaIndex (1,2,3),true,(32031/100000)⟩, ⟨areaIndex (0,3,5),true,(293123/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 14, 67, 2, 83, 22, 18],⟨areaIndex (2,3,8),true,(25183/125000)⟩⟩, .regular ⟨.polynomial 23,[75, 13],⟨areaIndex (2,3,5),true,(348803/500000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 5, 71],⟨areaIndex (0,3,5),true,(296169/1000000)⟩⟩, .regular ⟨.polynomial 26,[41, 2, 72],⟨areaIndex (2,5,8),false,(76567/125000)⟩⟩,
   .regular ⟨.polynomial 31,[101, 80, 20, 4, 64],⟨areaIndex (0,2,7),true,(47067/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 79, 4, 81, 1],⟨areaIndex (2,3,7),true,(136503/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 80, 19, 82, 2],⟨areaIndex (2,4,7),true,(124043/1000000)⟩⟩, .regular ⟨.polynomial 8,[106, 5, 4, 13, 69],⟨areaIndex (0,2,5),true,(161329/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 77, 5, 16, 46],⟨areaIndex (0,5,8),true,(28077/250000)⟩⟩, .regular ⟨.polynomial 10,[85, 93, 83, 95, 17, 94, 73],⟨areaIndex (5,7,8),true,(21501/200000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 79, 77, 8, 84, 83, 11],⟨areaIndex (2,4,8),true,(62839/500000)⟩⟩, .regular ⟨.polynomial 13,[94, 1, 84, 85, 9, 78, 71],⟨areaIndex (3,7,8),true,(24461/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24461/250000)⟩, ⟨areaIndex (2,4,8),true,(62839/500000)⟩, ⟨areaIndex (5,7,8),true,(21501/200000)⟩,
   ⟨areaIndex (0,5,8),true,(28077/250000)⟩, ⟨areaIndex (0,2,5),true,(161329/1000000)⟩, ⟨areaIndex (2,4,7),true,(124043/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136503/1000000)⟩, ⟨areaIndex (0,2,7),true,(47067/500000)⟩, ⟨areaIndex (2,5,8),false,(76567/125000)⟩,
   ⟨areaIndex (0,3,5),true,(296169/1000000)⟩, ⟨areaIndex (2,3,5),true,(348803/500000)⟩, ⟨areaIndex (2,3,8),true,(25183/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 32,[7, 17, 86],⟨areaIndex (0,2,8),true,(312017/1000000)⟩⟩, .regular ⟨.polynomial 29,[104, 4, 82],⟨areaIndex (0,3,5),true,(74577/250000)⟩⟩,
   .regular ⟨.polynomial 16,[101, 99, 8],⟨areaIndex (1,2,3),true,(322503/1000000)⟩⟩, .regular ⟨.polynomial 30,[75, 8, 91],⟨areaIndex (4,5,7),false,(332267/500000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 90, 6],⟨areaIndex (2,5,8),true,(58701/200000)⟩⟩, .regular ⟨.polynomial 19,[19, 84, 7],⟨areaIndex (4,5,7),true,(37717/125000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(322503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[83, 13, 104, 106, 23, 6, 110],⟨areaIndex (0,7,8),true,(3939/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[58, 89, 3, 19, 122, 121, 119],⟨areaIndex (0,1,8),true,(5591/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[59, 90, 4, 20, 13, 7],⟨areaIndex (0,5,8),true,(56537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[60, 91, 5, 21, 101, 95],⟨areaIndex (4,5,8),true,(50627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[83, 5, 99, 16, 61, 96],⟨areaIndex (3,5,7),false,(21059/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(21059/31250)⟩, ⟨areaIndex (4,5,8),true,(50627/500000)⟩, ⟨areaIndex (0,5,8),true,(56537/500000)⟩,
   ⟨areaIndex (0,1,8),true,(5591/50000)⟩, ⟨areaIndex (0,7,8),true,(3939/31250)⟩, ⟨areaIndex (1,2,5),true,(322503/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(37717/125000)⟩, ⟨areaIndex (2,5,8),true,(58701/200000)⟩, ⟨areaIndex (4,5,7),false,(332267/500000)⟩,
   ⟨areaIndex (1,2,3),true,(322503/1000000)⟩, ⟨areaIndex (0,3,5),true,(74577/250000)⟩, ⟨areaIndex (0,2,8),true,(312017/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 14, 98, 100, 103, 13],⟨areaIndex (2,4,7),true,(124449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 15, 92, 2, 108, 23, 19],⟨areaIndex (2,3,8),true,(202233/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[100, 14],⟨areaIndex (2,3,5),true,(348847/500000)⟩⟩, .regular ⟨.polynomial 25,[118, 5, 96],⟨areaIndex (0,3,5),true,(149537/500000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 2, 97],⟨areaIndex (2,5,8),false,(611767/1000000)⟩⟩, .regular ⟨.polynomial 31,[126, 105, 21, 4, 89],⟨areaIndex (0,2,7),true,(47993/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 104, 4, 106, 1],⟨areaIndex (2,3,7),true,(27361/200000)⟩⟩, .regular ⟨.polynomial 27,[110, 105, 20, 107, 2],⟨areaIndex (2,4,7),true,(62303/500000)⟩⟩,
   .regular ⟨.polynomial 8,[131, 5, 4, 13, 94],⟨areaIndex (0,2,5),true,(162939/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 102, 5, 16, 71],⟨areaIndex (0,5,8),true,(113487/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[110, 118, 108, 120, 17, 119, 98],⟨areaIndex (5,7,8),true,(21507/200000)⟩⟩, .regular ⟨.polynomial 11,[3, 104, 102, 8, 109, 108, 11],⟨areaIndex (2,4,8),true,(31579/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(31579/250000)⟩, ⟨areaIndex (5,7,8),true,(21507/200000)⟩, ⟨areaIndex (0,5,8),true,(113487/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(162939/1000000)⟩, ⟨areaIndex (2,4,7),true,(62303/500000)⟩, ⟨areaIndex (2,3,7),true,(27361/200000)⟩,
   ⟨areaIndex (0,2,7),true,(47993/500000)⟩, ⟨areaIndex (2,5,8),false,(611767/1000000)⟩, ⟨areaIndex (0,3,5),true,(149537/500000)⟩,
   ⟨areaIndex (2,3,5),true,(348847/500000)⟩, ⟨areaIndex (2,3,8),true,(202233/1000000)⟩, ⟨areaIndex (2,4,7),true,(124449/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[119, 1, 109, 110, 9, 103, 96],⟨areaIndex (3,7,8),true,(97857/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 17, 111],⟨areaIndex (0,2,8),true,(157517/500000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 4, 107],⟨areaIndex (0,3,5),true,(299487/1000000)⟩⟩, .regular ⟨.polynomial 16,[126, 124, 8],⟨areaIndex (1,2,3),true,(64561/200000)⟩⟩,
   .regular ⟨.polynomial 30,[100, 8, 116],⟨areaIndex (4,5,7),false,(663971/1000000)⟩⟩, .regular ⟨.polynomial 17,[117, 115, 6],⟨areaIndex (2,5,8),true,(58707/200000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 109, 7],⟨areaIndex (4,5,7),true,(301789/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(64561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[108, 13, 129, 131, 23, 6, 135],⟨areaIndex (0,7,8),true,(126463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[83, 114, 3, 19, 147, 146, 144],⟨areaIndex (0,1,8),true,(55911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[84, 115, 4, 20, 13, 7],⟨areaIndex (0,5,8),true,(11363/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[85, 116, 5, 21, 126, 120],⟨areaIndex (4,5,8),true,(101257/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(101257/1000000)⟩, ⟨areaIndex (0,5,8),true,(11363/100000)⟩, ⟨areaIndex (0,1,8),true,(55911/500000)⟩,
   ⟨areaIndex (0,7,8),true,(126463/1000000)⟩, ⟨areaIndex (1,2,5),true,(64561/200000)⟩, ⟨areaIndex (4,5,7),true,(301789/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58707/200000)⟩, ⟨areaIndex (4,5,7),false,(663971/1000000)⟩, ⟨areaIndex (1,2,3),true,(64561/200000)⟩,
   ⟨areaIndex (0,3,5),true,(299487/1000000)⟩, ⟨areaIndex (0,2,8),true,(157517/500000)⟩, ⟨areaIndex (3,7,8),true,(97857/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[108, 5, 124, 16, 86, 121],⟨areaIndex (3,5,7),false,(168327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 14, 123, 125, 128, 13],⟨areaIndex (2,4,7),true,(124703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 15, 117, 2, 133, 23, 19],⟨areaIndex (2,3,8),true,(101181/500000)⟩⟩, .regular ⟨.polynomial 23,[125, 14],⟨areaIndex (2,3,5),true,(697707/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[143, 5, 121],⟨areaIndex (0,3,5),true,(29963/100000)⟩⟩, .regular ⟨.polynomial 26,[91, 2, 122],⟨areaIndex (2,5,8),false,(305819/500000)⟩⟩,
   .regular ⟨.polynomial 31,[151, 130, 21, 4, 114],⟨areaIndex (0,2,7),true,(4813/50000)⟩⟩, .regular ⟨.polynomial 7,[3, 129, 4, 131, 1],⟨areaIndex (2,3,7),true,(17107/125000)⟩⟩,
   .regular ⟨.polynomial 27,[135, 130, 20, 132, 2],⟨areaIndex (2,4,7),true,(124729/1000000)⟩⟩, .regular ⟨.polynomial 8,[156, 5, 4, 13, 119],⟨areaIndex (0,2,5),true,(163213/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 127, 5, 16, 96],⟨areaIndex (0,5,8),true,(22741/200000)⟩⟩, .regular ⟨.polynomial 10,[135, 143, 133, 145, 17, 144, 123],⟨areaIndex (5,7,8),true,(107539/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(107539/1000000)⟩, ⟨areaIndex (0,5,8),true,(22741/200000)⟩, ⟨areaIndex (0,2,5),true,(163213/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(124729/1000000)⟩, ⟨areaIndex (2,3,7),true,(17107/125000)⟩, ⟨areaIndex (0,2,7),true,(4813/50000)⟩,
   ⟨areaIndex (2,5,8),false,(305819/500000)⟩, ⟨areaIndex (0,3,5),true,(29963/100000)⟩, ⟨areaIndex (2,3,5),true,(697707/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(101181/500000)⟩, ⟨areaIndex (2,4,7),true,(124703/1000000)⟩, ⟨areaIndex (3,5,7),false,(168327/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[3, 129, 127, 8, 134, 133, 11],⟨areaIndex (2,4,8),true,(126443/1000000)⟩⟩, .regular ⟨.polynomial 13,[144, 1, 134, 135, 9, 128, 121],⟨areaIndex (3,7,8),true,(97859/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 17, 136],⟨areaIndex (0,2,8),true,(315723/1000000)⟩⟩, .regular ⟨.polynomial 29,[154, 4, 132],⟨areaIndex (0,3,5),true,(59941/200000)⟩⟩,
   .regular ⟨.polynomial 16,[151, 149, 8],⟨areaIndex (1,2,3),true,(40357/125000)⟩⟩, .regular ⟨.polynomial 30,[125, 8, 141],⟨areaIndex (4,5,7),false,(82981/125000)⟩⟩,
   .regular ⟨.polynomial 17,[142, 140, 6],⟨areaIndex (2,5,8),true,(293539/1000000)⟩⟩, .regular ⟨.polynomial 18,[136, 5, 7],⟨areaIndex (3,5,7),true,(149199/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 135, 8],⟨areaIndex (4,5,7),true,(75449/250000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(40357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[134, 14, 155, 157, 24, 7, 161],⟨areaIndex (0,7,8),true,(126557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[109, 3, 147, 15, 1, 157],⟨areaIndex (1,5,7),true,(148869/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(148869/1000000)⟩, ⟨areaIndex (0,7,8),true,(126557/1000000)⟩, ⟨areaIndex (1,2,5),true,(40357/125000)⟩,
   ⟨areaIndex (4,5,7),true,(75449/250000)⟩, ⟨areaIndex (3,5,7),true,(149199/500000)⟩, ⟨areaIndex (2,5,8),true,(293539/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(82981/125000)⟩, ⟨areaIndex (1,2,3),true,(40357/125000)⟩, ⟨areaIndex (0,3,5),true,(59941/200000)⟩,
   ⟨areaIndex (0,2,8),true,(315723/1000000)⟩, ⟨areaIndex (3,7,8),true,(97859/1000000)⟩, ⟨areaIndex (2,4,8),true,(126443/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[110, 141, 5, 21, 14, 8],⟨areaIndex (0,5,8),true,(11373/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[111, 142, 6, 22, 152, 146],⟨areaIndex (4,5,8),true,(50629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[134, 5, 150, 17, 112, 147],⟨areaIndex (3,5,7),false,(336591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[21, 15, 149, 151, 154, 14],⟨areaIndex (2,4,7),true,(31187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[10, 16, 143, 2, 159, 24, 20],⟨areaIndex (2,3,8),true,(202387/1000000)⟩⟩, .regular ⟨.polynomial 23,[151, 15],⟨areaIndex (2,3,5),true,(697709/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[169, 5, 147],⟨areaIndex (0,3,5),true,(29973/100000)⟩⟩, .regular ⟨.polynomial 26,[117, 2, 148],⟨areaIndex (2,5,8),false,(611613/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[177, 156, 22, 4, 140],⟨areaIndex (0,2,7),true,(96307/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 155, 4, 157, 1],⟨areaIndex (2,3,7),true,(27373/200000)⟩⟩,
   .regular ⟨.polynomial 27,[161, 156, 21, 158, 2],⟨areaIndex (2,4,7),true,(62377/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 153, 163, 156, 120],⟨areaIndex (3,5,9),true,(240313/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(240313/1000000)⟩, ⟨areaIndex (2,4,7),true,(62377/500000)⟩, ⟨areaIndex (2,3,7),true,(27373/200000)⟩,
   ⟨areaIndex (0,2,7),true,(96307/1000000)⟩, ⟨areaIndex (2,5,8),false,(611613/1000000)⟩, ⟨areaIndex (0,3,5),true,(29973/100000)⟩,
   ⟨areaIndex (2,3,5),true,(697709/1000000)⟩, ⟨areaIndex (2,3,8),true,(202387/1000000)⟩, ⟨areaIndex (2,4,7),true,(31187/250000)⟩,
   ⟨areaIndex (3,5,7),false,(336591/500000)⟩, ⟨areaIndex (4,5,8),true,(50629/500000)⟩, ⟨areaIndex (0,5,8),true,(11373/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[183, 6, 5, 14, 146],⟨areaIndex (0,2,5),true,(163261/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 154, 6, 18, 123],⟨areaIndex (0,5,8),true,(113743/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[162, 170, 160, 172, 19, 171, 150],⟨areaIndex (5,7,8),true,(5377/50000)⟩⟩, .regular ⟨.polynomial 11,[4, 156, 154, 9, 161, 160, 12],⟨areaIndex (2,4,8),true,(126471/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[171, 1, 161, 162, 10, 155, 148],⟨areaIndex (3,7,8),true,(4893/50000)⟩⟩, .regular ⟨.polynomial 32,[8, 18, 163],⟨areaIndex (0,2,8),true,(39483/125000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 4, 159],⟨areaIndex (0,3,5),true,(299743/1000000)⟩⟩, .regular ⟨.polynomial 16,[178, 176, 9],⟨areaIndex (1,2,3),true,(64573/200000)⟩⟩,
   .regular ⟨.polynomial 30,[152, 9, 168],⟨areaIndex (4,5,7),false,(663823/1000000)⟩⟩, .regular ⟨.polynomial 17,[169, 167, 6],⟨areaIndex (2,5,8),true,(14677/50000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 161, 7],⟨areaIndex (4,5,7),true,(150899/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(64573/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(64573/200000)⟩, ⟨areaIndex (4,5,7),true,(150899/500000)⟩, ⟨areaIndex (2,5,8),true,(14677/50000)⟩,
   ⟨areaIndex (4,5,7),false,(663823/1000000)⟩, ⟨areaIndex (1,2,3),true,(64573/200000)⟩, ⟨areaIndex (0,3,5),true,(299743/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(39483/125000)⟩, ⟨areaIndex (3,7,8),true,(4893/50000)⟩, ⟨areaIndex (2,4,8),true,(126471/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(5377/50000)⟩, ⟨areaIndex (0,5,8),true,(113743/1000000)⟩, ⟨areaIndex (0,2,5),true,(163261/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[161, 165, 10, 187, 129, 181, 24],⟨areaIndex (1,7,8),true,(99533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[161, 15, 182, 184, 51, 7, 188],⟨areaIndex (0,7,8),true,(7911/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[136, 167, 4, 21, 13, 7],⟨areaIndex (0,5,8),true,(28437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[159, 4, 175, 16, 137, 172],⟨areaIndex (3,5,7),false,(168289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 13, 174, 176, 179, 12],⟨areaIndex (2,4,7),true,(62379/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[8, 14, 168, 27, 184, 23, 19],⟨areaIndex (2,3,8),true,(25299/125000)⟩⟩,
   .regular ⟨.polynomial 23,[176, 13],⟨areaIndex (2,3,5),true,(69771/100000)⟩⟩, .regular ⟨.polynomial 25,[194, 4, 172],⟨areaIndex (0,3,5),true,(74937/250000)⟩⟩,
   .regular ⟨.polynomial 34,[191, 7, 178],⟨areaIndex (1,2,8),true,(285533/1000000)⟩⟩, .regular ⟨.polynomial 26,[143, 3, 174],⟨areaIndex (2,5,8),false,(76451/125000)⟩⟩,
   .regular ⟨.polynomial 31,[203, 182, 21, 5, 166],⟨areaIndex (0,2,7),true,(24079/250000)⟩⟩, .regular ⟨.polynomial 7,[4, 181, 5, 183, 1],⟨areaIndex (2,3,7),true,(136867/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(136867/1000000)⟩, ⟨areaIndex (0,2,7),true,(24079/250000)⟩, ⟨areaIndex (2,5,8),false,(76451/125000)⟩,
   ⟨areaIndex (1,2,8),true,(285533/1000000)⟩, ⟨areaIndex (0,3,5),true,(74937/250000)⟩, ⟨areaIndex (2,3,5),true,(69771/100000)⟩,
   ⟨areaIndex (2,3,8),true,(25299/125000)⟩, ⟨areaIndex (2,4,7),true,(62379/500000)⟩, ⟨areaIndex (3,5,7),false,(168289/250000)⟩,
   ⟨areaIndex (0,5,8),true,(28437/250000)⟩, ⟨areaIndex (0,7,8),true,(7911/62500)⟩, ⟨areaIndex (1,7,8),true,(99533/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[187, 182, 20, 184, 2],⟨areaIndex (2,4,7),true,(124759/1000000)⟩⟩, .regular ⟨.polynomial 8,[208, 6, 5, 13, 171],⟨areaIndex (0,2,5),true,(16327/100000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 179, 6, 16, 148],⟨areaIndex (0,5,8),true,(91/800)⟩⟩, .regular ⟨.polynomial 11,[2, 180, 178, 8, 185, 184, 11],⟨areaIndex (2,4,8),true,(31619/250000)⟩⟩,
   .regular ⟨.polynomial 15,[178, 202, 0],⟨areaIndex (0,2,8),false,(662101/1000000)⟩⟩, .regular ⟨.polynomial 29,[204, 2, 182],⟨areaIndex (0,3,5),true,(1199/4000)⟩⟩,
   .regular ⟨.polynomial 16,[201, 199, 6],⟨areaIndex (1,2,3),true,(322867/1000000)⟩⟩, .regular ⟨.polynomial 30,[175, 6, 191],⟨areaIndex (4,5,7),false,(331909/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,5),true,(322867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[4, 191, 19, 10, 210, 200, 188],⟨areaIndex (3,4,7),true,(61993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[182, 10, 203, 205, 217, 8, 4],⟨areaIndex (0,5,7),true,(65061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[157, 188, 25, 17, 9, 5],⟨areaIndex (0,5,8),true,(113751/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(113751/1000000)⟩, ⟨areaIndex (0,5,7),true,(65061/500000)⟩, ⟨areaIndex (3,4,7),true,(61993/500000)⟩,
   ⟨areaIndex (1,2,5),true,(322867/1000000)⟩, ⟨areaIndex (4,5,7),false,(331909/500000)⟩, ⟨areaIndex (1,2,3),true,(322867/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(1199/4000)⟩, ⟨areaIndex (0,2,8),false,(662101/1000000)⟩, ⟨areaIndex (2,4,8),true,(31619/250000)⟩,
   ⟨areaIndex (0,5,8),true,(91/800)⟩, ⟨areaIndex (0,2,5),true,(16327/100000)⟩, ⟨areaIndex (2,4,7),true,(124759/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[180, 25, 196, 11, 217, 10],⟨areaIndex (0,2,7),true,(96317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 34, 195, 197, 200, 9],⟨areaIndex (2,4,7),true,(3119/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[6, 35, 189, 48, 205, 19, 14],⟨areaIndex (2,3,8),true,(202393/1000000)⟩⟩, .regular ⟨.polynomial 25,[214, 3, 192],⟨areaIndex (0,3,5),true,(299751/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[162, 1, 193],⟨areaIndex (2,5,8),false,(611607/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 199, 2, 201, 0],⟨areaIndex (2,3,7),true,(34217/250000)⟩⟩,
   .regular ⟨.polynomial 8,[225, 23, 2, 9, 188],⟨areaIndex (0,2,5),true,(163271/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 196, 3, 33, 165],⟨areaIndex (0,5,8),true,(14219/125000)⟩⟩,
   .regular ⟨.polynomial 35,[230, 10, 225, 213, 228, 2, 191],⟨areaIndex (0,3,7),true,(61781/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 0, 3],⟨areaIndex (0,2,3),true,(356747/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[221, 2, 199],⟨areaIndex (0,3,5),true,(37469/125000)⟩⟩, .regular ⟨.polynomial 16,[218, 216, 5],⟨areaIndex (1,2,3),true,(80717/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(80717/250000)⟩, ⟨areaIndex (0,3,5),true,(37469/125000)⟩, ⟨areaIndex (0,2,3),true,(356747/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(61781/500000)⟩, ⟨areaIndex (0,5,8),true,(14219/125000)⟩, ⟨areaIndex (0,2,5),true,(163271/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34217/250000)⟩, ⟨areaIndex (2,5,8),false,(611607/1000000)⟩, ⟨areaIndex (0,3,5),true,(299751/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(202393/1000000)⟩, ⟨areaIndex (2,4,7),true,(3119/25000)⟩, ⟨areaIndex (0,2,7),true,(96317/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[0],⟨areaIndex (1,2,5),true,(80717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[193, 38, 209, 11, 171, 206],⟨areaIndex (3,5,7),false,(13463/20000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 204, 227, 214, 171],⟨areaIndex (0,3,9),true,(193217/1000000)⟩⟩, .regular ⟨.polynomial 8,[234, 32, 4, 2, 197],⟨areaIndex (0,2,5),true,(20409/125000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 205, 203, 33, 210, 209, 2],⟨areaIndex (2,4,8),true,(63239/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(63239/500000)⟩, ⟨areaIndex (0,2,5),true,(20409/125000)⟩, ⟨areaIndex (0,3,9),true,(193217/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(13463/20000)⟩, ⟨areaIndex (1,2,5),true,(80717/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(20409/125000)⟩, ⟨areaIndex (0,3,5),true,(37469/125000)⟩, ⟨areaIndex (0,3,9),true,(193217/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(65061/500000)⟩, ⟨areaIndex (0,5,8),true,(14219/125000)⟩, ⟨areaIndex (1,2,3),true,(80717/250000)⟩,
   ⟨areaIndex (1,2,8),true,(285533/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(3119/25000)⟩,
   ⟨areaIndex (2,4,8),true,(63239/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(240313/1000000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpStage0
