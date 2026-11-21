module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 5 7 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 7 8 2 4 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (2,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (3,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,5,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (4,7,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,2,4) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,5) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (3,4,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (3,5,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,8,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 3 4 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 2 4 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,8,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,5,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 5 2 4 7 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 0 2 3 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 0 2 3 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 23, 13],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 14, 11],⟨areaIndex (5,8,9),false,(29567/62500)⟩⟩,
   .regular ⟨.polynomial 2,[33, 26, 32, 28, 5],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 3,[28, 15, 27, 17, 5],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 17, 30, 23, 5],⟨areaIndex (2,5,8),true,(176747/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 17, 23, 18, 6],⟨areaIndex (5,8,9),true,(154937/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 16, 21, 19, 4],⟨areaIndex (3,4,8),true,(21939/200000)⟩⟩, .regular ⟨.polynomial 7,[16, 31, 15, 33, 1, 32, 6],⟨areaIndex (5,7,9),true,(62969/500000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 16, 5, 19, 32, 17, 8],⟨areaIndex (2,7,8),true,(9699/100000)⟩⟩, .regular ⟨.polynomial 9,[11, 4, 22],⟨areaIndex (2,4,8),false,(61183/100000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 29, 23],⟨areaIndex (3,4,5),true,(59139/200000)⟩⟩, .regular ⟨.polynomial 11,[31, 27, 3],⟨areaIndex (3,5,9),true,(155969/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(155969/500000)⟩, ⟨areaIndex (3,4,5),true,(59139/200000)⟩, ⟨areaIndex (2,4,8),false,(61183/100000)⟩,
   ⟨areaIndex (2,7,8),true,(9699/100000)⟩, ⟨areaIndex (5,7,9),true,(62969/500000)⟩, ⟨areaIndex (3,4,8),true,(21939/200000)⟩,
   ⟨areaIndex (5,8,9),true,(154937/1000000)⟩, ⟨areaIndex (2,5,8),true,(176747/1000000)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩,
   ⟨areaIndex (2,5,9),true,(23583/250000)⟩, ⟨areaIndex (5,8,9),false,(29567/62500)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[23, 8, 20],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 13,[51],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,5),false,(140861/200000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[21, 36, 51, 55, 56, 43, 13],⟨areaIndex (2,7,9),true,(4657/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[7, 28, 8, 42, 3, 55, 51],⟨areaIndex (0,5,7),true,(75379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 29, 9, 43, 45, 39, 33],⟨areaIndex (3,7,9),true,(15159/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[20, 32, 38, 12, 61, 60, 5],⟨areaIndex (0,2,8),true,(123507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[21, 33, 39, 13, 4, 5],⟨areaIndex (2,3,8),false,(528729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[22, 34, 40, 14, 50, 23],⟨areaIndex (2,4,8),false,(581961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[23, 35, 41, 15, 43, 22],⟨areaIndex (4,8,9),false,(56113/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[24, 36, 42, 16, 11, 35],⟨areaIndex (5,8,9),true,(80091/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(80091/500000)⟩, ⟨areaIndex (4,8,9),false,(56113/100000)⟩, ⟨areaIndex (2,4,8),false,(581961/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(528729/1000000)⟩, ⟨areaIndex (0,2,8),true,(123507/500000)⟩, ⟨areaIndex (3,7,9),true,(15159/125000)⟩,
   ⟨areaIndex (0,5,7),true,(75379/500000)⟩, ⟨areaIndex (2,7,9),true,(4657/50000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(140861/200000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(72161/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[24, 0, 11, 37, 13, 45],⟨areaIndex (3,4,8),true,(1738/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[25, 1, 12, 38, 25],⟨areaIndex (5,8,9),false,(115857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 34, 22, 37, 67, 6, 66],⟨areaIndex (0,2,7),true,(151999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 35, 23, 38, 53, 22, 24],⟨areaIndex (2,5,7),true,(104397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[5, 36, 24, 39, 40, 4],⟨areaIndex (5,7,9),true,(72161/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 38],⟨areaIndex (2,4,5),true,(17421/25000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 67, 55],⟨areaIndex (0,2,4),true,(337999/1000000)⟩⟩, .regular ⟨.polynomial 18,[70, 13, 51],⟨areaIndex (0,3,5),true,(168379/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 51, 45],⟨areaIndex (3,4,5),true,(18577/62500)⟩⟩, .regular ⟨.polynomial 20,[53, 14, 4],⟨areaIndex (3,5,9),true,(179297/500000)⟩⟩,
   .regular ⟨.polynomial 21,[51, 15, 42],⟨areaIndex (3,8,9),true,(38409/125000)⟩⟩, .regular ⟨.polynomial 22,[79, 5, 21, 67, 42],⟨areaIndex (1,2,5),true,(3217/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(3217/31250)⟩, ⟨areaIndex (3,8,9),true,(38409/125000)⟩, ⟨areaIndex (3,5,9),true,(179297/500000)⟩,
   ⟨areaIndex (3,4,5),true,(18577/62500)⟩, ⟨areaIndex (0,3,5),true,(168379/500000)⟩, ⟨areaIndex (0,2,4),true,(337999/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(17421/25000)⟩, ⟨areaIndex (5,7,9),true,(72161/500000)⟩, ⟨areaIndex (2,5,7),true,(104397/500000)⟩,
   ⟨areaIndex (0,2,7),true,(151999/1000000)⟩, ⟨areaIndex (5,8,9),false,(115857/250000)⟩, ⟨areaIndex (3,4,8),true,(1738/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[22, 60, 76, 6, 43],⟨areaIndex (2,5,9),true,(3217/31250)⟩⟩, .regular ⟨.polynomial 24,[70, 7, 1, 66, 22],⟨areaIndex (1,2,4),true,(109323/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[67, 1, 65, 8, 23],⟨areaIndex (2,4,9),true,(109323/1000000)⟩⟩, .regular ⟨.polynomial 3,[64, 51, 0, 53, 41],⟨areaIndex (4,7,9),true,(10781/100000)⟩⟩,
   .regular ⟨.polynomial 26,[26, 54, 78, 12, 42],⟨areaIndex (0,5,7),true,(19297/125000)⟩⟩, .regular ⟨.polynomial 27,[27, 53, 79, 4, 43],⟨areaIndex (0,5,9),true,(50443/200000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 55, 80, 61, 43],⟨areaIndex (0,5,8),true,(98051/1000000)⟩⟩, .regular ⟨.polynomial 4,[71, 56, 13, 62, 44],⟨areaIndex (2,5,8),true,(177199/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[63, 56, 10, 57, 45],⟨areaIndex (5,8,9),true,(167611/1000000)⟩⟩, .regular ⟨.polynomial 6,[64, 32, 10, 58, 19],⟨areaIndex (3,4,8),true,(119587/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[86, 58, 4, 7, 50],⟨areaIndex (2,5,9),true,(104659/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 8, 55, 17, 2, 72, 25],⟨areaIndex (5,7,9),true,(155613/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(155613/1000000)⟩, ⟨areaIndex (2,5,9),true,(104659/1000000)⟩, ⟨areaIndex (3,4,8),true,(119587/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(167611/1000000)⟩, ⟨areaIndex (2,5,8),true,(177199/1000000)⟩, ⟨areaIndex (0,5,8),true,(98051/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(50443/200000)⟩, ⟨areaIndex (0,5,7),true,(19297/125000)⟩, ⟨areaIndex (4,7,9),true,(10781/100000)⟩,
   ⟨areaIndex (2,4,9),true,(109323/1000000)⟩, ⟨areaIndex (1,2,4),true,(109323/1000000)⟩, ⟨areaIndex (2,5,9),true,(3217/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[15, 31, 14, 73, 69, 20, 48],⟨areaIndex (2,3,7),true,(119/1250)⟩⟩, .regular ⟨.polynomial 8,[19, 57, 2, 60, 10, 58, 49],⟨areaIndex (2,7,8),true,(20047/200000)⟩⟩,
   .regular ⟨.polynomial 31,[89, 9, 70],⟨areaIndex (0,3,5),true,(42547/125000)⟩⟩, .regular ⟨.polynomial 32,[87, 8, 64],⟨areaIndex (0,4,5),true,(284051/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[77, 2, 63],⟨areaIndex (2,4,8),true,(57247/200000)⟩⟩, .regular ⟨.polynomial 10,[7, 72, 66],⟨areaIndex (3,4,5),true,(305587/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[74, 35, 6],⟨areaIndex (3,5,9),true,(73977/200000)⟩⟩, .regular ⟨.polynomial 12,[66, 15, 63],⟨areaIndex (4,8,9),true,(29381/100000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (0,2,5),true,(284051/1000000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,5),false,(694413/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28],⟨areaIndex (2,3,4),false,(7579/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[65, 81, 96, 98, 99, 86, 20],⟨areaIndex (2,7,9),true,(23697/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(23697/250000)⟩, ⟨areaIndex (2,3,4),false,(7579/25000)⟩, ⟨areaIndex (2,3,5),false,(694413/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(284051/1000000)⟩, ⟨areaIndex (4,8,9),true,(29381/100000)⟩, ⟨areaIndex (3,5,9),true,(73977/200000)⟩,
   ⟨areaIndex (3,4,5),true,(305587/1000000)⟩, ⟨areaIndex (2,4,8),true,(57247/200000)⟩, ⟨areaIndex (0,4,5),true,(284051/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(42547/125000)⟩, ⟨areaIndex (2,7,8),true,(20047/200000)⟩, ⟨areaIndex (2,3,7),true,(119/1250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[39, 77, 10, 11, 3, 9, 17],⟨areaIndex (0,5,7),true,(88353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[39, 72, 11, 86, 88, 82, 26],⟨areaIndex (3,7,9),true,(127241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[63, 75, 81, 16, 104, 31, 5],⟨areaIndex (0,2,8),true,(258273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[64, 76, 82, 17, 12, 11],⟨areaIndex (0,5,8),true,(99431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[65, 77, 83, 18, 5, 6],⟨areaIndex (2,3,8),false,(104307/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[66, 78, 84, 19, 10, 77],⟨areaIndex (5,8,9),true,(169409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[66, 0, 10, 79, 66],⟨areaIndex (5,8,9),false,(229131/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[44, 75, 27, 78, 36, 4, 107],⟨areaIndex (0,2,7),true,(165359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[45, 76, 28, 79, 38, 24, 21],⟨areaIndex (2,5,7),true,(108371/500000)⟩⟩, .regular ⟨.polynomial 16,[19, 78],⟨areaIndex (2,4,5),true,(140017/200000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 107, 95],⟨areaIndex (0,2,4),true,(351359/1000000)⟩⟩, .regular ⟨.polynomial 18,[110, 10, 91],⟨areaIndex (0,3,5),true,(181353/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(181353/500000)⟩, ⟨areaIndex (0,2,4),true,(351359/1000000)⟩, ⟨areaIndex (2,4,5),true,(140017/200000)⟩,
   ⟨areaIndex (2,5,7),true,(108371/500000)⟩, ⟨areaIndex (0,2,7),true,(165359/1000000)⟩, ⟨areaIndex (5,8,9),false,(229131/500000)⟩,
   ⟨areaIndex (5,8,9),true,(169409/1000000)⟩, ⟨areaIndex (2,3,8),false,(104307/200000)⟩, ⟨areaIndex (0,5,8),true,(99431/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(258273/1000000)⟩, ⟨areaIndex (3,7,9),true,(127241/1000000)⟩, ⟨areaIndex (0,5,7),true,(88353/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 34,[108, 8, 85],⟨areaIndex (0,4,5),true,(285431/1000000)⟩⟩, .regular ⟨.polynomial 20,[93, 11, 25],⟨areaIndex (3,5,9),true,(187927/500000)⟩⟩,
   .regular ⟨.polynomial 21,[91, 12, 82],⟨areaIndex (3,8,9),true,(313241/1000000)⟩⟩, .regular ⟨.polynomial 22,[119, 5, 18, 37, 82],⟨areaIndex (1,2,5),true,(54539/500000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 37, 116, 6, 83],⟨areaIndex (2,5,9),true,(54539/500000)⟩⟩, .regular ⟨.polynomial 24,[110, 7, 1, 106, 19],⟨areaIndex (1,2,4),true,(112361/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[107, 1, 105, 8, 20],⟨areaIndex (2,4,9),true,(112361/1000000)⟩⟩, .regular ⟨.polynomial 3,[104, 91, 0, 93, 81],⟨areaIndex (4,7,9),true,(108771/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 93, 7, 99, 81],⟨areaIndex (0,5,8),true,(103207/1000000)⟩⟩, .regular ⟨.polynomial 4,[109, 94, 11, 100, 82],⟨areaIndex (2,5,8),true,(44429/250000)⟩⟩,
   .regular ⟨.polynomial 5,[101, 94, 8, 95, 83],⟨areaIndex (5,8,9),true,(4259/25000)⟩⟩, .regular ⟨.polynomial 6,[102, 27, 8, 96, 16],⟨areaIndex (3,4,8),true,(24639/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(24639/200000)⟩, ⟨areaIndex (5,8,9),true,(4259/25000)⟩, ⟨areaIndex (2,5,8),true,(44429/250000)⟩,
   ⟨areaIndex (0,5,8),true,(103207/1000000)⟩, ⟨areaIndex (4,7,9),true,(108771/1000000)⟩, ⟨areaIndex (2,4,9),true,(112361/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(112361/1000000)⟩, ⟨areaIndex (2,5,9),true,(54539/500000)⟩, ⟨areaIndex (1,2,5),true,(54539/500000)⟩,
   ⟨areaIndex (3,8,9),true,(313241/1000000)⟩, ⟨areaIndex (3,5,9),true,(187927/500000)⟩, ⟨areaIndex (0,4,5),true,(285431/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[93, 5, 92, 14, 1, 109, 62],⟨areaIndex (5,7,9),true,(2454/15625)⟩⟩, .regular ⟨.polynomial 30,[31, 25, 11, 110, 106, 16, 85],⟨areaIndex (2,3,7),true,(99491/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[111, 105, 36, 32, 33, 106, 28],⟨areaIndex (4,7,8),true,(94899/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 95, 10, 0, 8, 96, 87],⟨areaIndex (2,7,8),true,(50829/500000)⟩⟩,
   .regular ⟨.polynomial 32,[124, 7, 101],⟨areaIndex (0,4,5),true,(289207/1000000)⟩⟩, .regular ⟨.polynomial 33,[114, 1, 2],⟨areaIndex (2,4,8),true,(289557/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 109, 103],⟨areaIndex (3,4,5),true,(61839/200000)⟩⟩, .regular ⟨.polynomial 11,[111, 29, 6],⟨areaIndex (3,5,9),true,(377297/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[105, 5, 101],⟨areaIndex (4,5,7),true,(280899/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 13, 101],⟨areaIndex (4,8,9),true,(29667/100000)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (0,2,5),true,(289207/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,5),false,(138161/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(138161/200000)⟩, ⟨areaIndex (0,2,5),true,(289207/1000000)⟩, ⟨areaIndex (4,8,9),true,(29667/100000)⟩,
   ⟨areaIndex (4,5,7),true,(280899/1000000)⟩, ⟨areaIndex (3,5,9),true,(377297/1000000)⟩, ⟨areaIndex (3,4,5),true,(61839/200000)⟩,
   ⟨areaIndex (2,4,8),true,(289557/1000000)⟩, ⟨areaIndex (0,4,5),true,(289207/1000000)⟩, ⟨areaIndex (2,7,8),true,(50829/500000)⟩,
   ⟨areaIndex (4,7,8),true,(94899/1000000)⟩, ⟨areaIndex (2,3,7),true,(99491/1000000)⟩, ⟨areaIndex (5,7,9),true,(2454/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[26],⟨areaIndex (2,3,4),false,(59983/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[103, 119, 134, 136, 137, 124, 18],⟨areaIndex (2,7,9),true,(95121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 115, 10, 12, 3, 26, 17],⟨areaIndex (0,5,7),true,(46739/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[101, 6, 30, 124, 20, 111],⟨areaIndex (4,7,9),true,(109013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[78, 13, 12, 125, 127, 121, 25],⟨areaIndex (3,7,9),true,(25639/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[102, 114, 120, 17, 143, 30, 6],⟨areaIndex (0,2,8),true,(261821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[103, 115, 121, 18, 30, 13],⟨areaIndex (0,5,8),true,(1622/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[104, 116, 122, 19, 6, 7],⟨areaIndex (2,3,8),false,(3241/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[105, 117, 123, 20, 12, 116],⟨areaIndex (5,8,9),true,(17059/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[105, 0, 11, 118, 105],⟨areaIndex (5,8,9),false,(227701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[83, 114, 6, 19, 35, 4, 146],⟨areaIndex (0,2,7),true,(168617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[84, 115, 7, 20, 37, 25, 30],⟨areaIndex (2,5,7),true,(55091/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(55091/250000)⟩, ⟨areaIndex (0,2,7),true,(168617/1000000)⟩, ⟨areaIndex (5,8,9),false,(227701/500000)⟩,
   ⟨areaIndex (5,8,9),true,(17059/100000)⟩, ⟨areaIndex (2,3,8),false,(3241/6250)⟩, ⟨areaIndex (0,5,8),true,(1622/15625)⟩,
   ⟨areaIndex (0,2,8),true,(261821/1000000)⟩, ⟨areaIndex (3,7,9),true,(25639/200000)⟩, ⟨areaIndex (4,7,9),true,(109013/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(46739/250000)⟩, ⟨areaIndex (2,7,9),true,(95121/1000000)⟩, ⟨areaIndex (2,3,4),false,(59983/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[20, 117],⟨areaIndex (2,4,5),true,(175377/250000)⟩⟩, .regular ⟨.polynomial 17,[2, 146, 134],⟨areaIndex (0,2,4),true,(354617/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[149, 11, 130],⟨areaIndex (0,3,5),true,(93239/250000)⟩⟩, .regular ⟨.polynomial 34,[147, 8, 124],⟨areaIndex (0,4,5),true,(18113/62500)⟩⟩,
   .regular ⟨.polynomial 20,[132, 11, 27],⟨areaIndex (3,5,9),true,(378251/1000000)⟩⟩, .regular ⟨.polynomial 21,[130, 12, 121],⟨areaIndex (3,8,9),true,(62839/200000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 14, 122],⟨areaIndex (4,8,9),true,(18557/62500)⟩⟩, .regular ⟨.polynomial 22,[159, 6, 20, 37, 122],⟨areaIndex (1,2,5),true,(6929/62500)⟩⟩,
   .regular ⟨.polynomial 23,[21, 37, 156, 7, 123],⟨areaIndex (2,5,9),true,(6929/62500)⟩⟩, .regular ⟨.polynomial 24,[150, 8, 1, 146, 21],⟨areaIndex (1,2,4),true,(56723/500000)⟩⟩,
   .regular ⟨.polynomial 25,[147, 1, 145, 9, 22],⟨areaIndex (2,4,9),true,(56723/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 140, 0, 28, 119],⟨areaIndex (2,3,4),true,(29677/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(29677/250000)⟩, ⟨areaIndex (2,4,9),true,(56723/500000)⟩, ⟨areaIndex (1,2,4),true,(56723/500000)⟩,
   ⟨areaIndex (2,5,9),true,(6929/62500)⟩, ⟨areaIndex (1,2,5),true,(6929/62500)⟩, ⟨areaIndex (4,8,9),true,(18557/62500)⟩,
   ⟨areaIndex (3,8,9),true,(62839/200000)⟩, ⟨areaIndex (3,5,9),true,(378251/1000000)⟩, ⟨areaIndex (0,4,5),true,(18113/62500)⟩,
   ⟨areaIndex (0,3,5),true,(93239/250000)⟩, ⟨areaIndex (0,2,4),true,(354617/1000000)⟩, ⟨areaIndex (2,4,5),true,(175377/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 3,[145, 132, 1, 27, 122],⟨areaIndex (4,7,9),true,(109359/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 134, 9, 140, 122],⟨areaIndex (0,5,8),true,(1649/15625)⟩⟩,
   .regular ⟨.polynomial 4,[150, 135, 13, 141, 123],⟨areaIndex (2,5,8),true,(177943/1000000)⟩⟩, .regular ⟨.polynomial 5,[142, 135, 10, 136, 124],⟨areaIndex (5,8,9),true,(85371/500000)⟩⟩,
   .regular ⟨.polynomial 6,[143, 9, 10, 137, 18],⟨areaIndex (3,4,8),true,(124797/1000000)⟩⟩, .regular ⟨.polynomial 7,[134, 6, 133, 16, 1, 150, 103],⟨areaIndex (5,7,9),true,(78759/500000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 28, 13, 151, 147, 18, 126],⟨areaIndex (2,3,7),true,(2517/25000)⟩⟩, .regular ⟨.polynomial 35,[152, 146, 39, 36, 37, 147, 31],⟨areaIndex (4,7,8),true,(48501/500000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 136, 11, 0, 9, 137, 128],⟨areaIndex (2,7,8),true,(102411/1000000)⟩⟩, .regular ⟨.polynomial 32,[165, 7, 142],⟨areaIndex (0,4,5),true,(18221/62500)⟩⟩,
   .regular ⟨.polynomial 33,[155, 1, 2],⟨areaIndex (2,4,8),true,(292413/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 150, 144],⟨areaIndex (3,4,5),true,(310797/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(310797/1000000)⟩, ⟨areaIndex (2,4,8),true,(292413/1000000)⟩, ⟨areaIndex (0,4,5),true,(18221/62500)⟩,
   ⟨areaIndex (2,7,8),true,(102411/1000000)⟩, ⟨areaIndex (4,7,8),true,(48501/500000)⟩, ⟨areaIndex (2,3,7),true,(2517/25000)⟩,
   ⟨areaIndex (5,7,9),true,(78759/500000)⟩, ⟨areaIndex (3,4,8),true,(124797/1000000)⟩, ⟨areaIndex (5,8,9),true,(85371/500000)⟩,
   ⟨areaIndex (2,5,8),true,(177943/1000000)⟩, ⟨areaIndex (0,5,8),true,(1649/15625)⟩, ⟨areaIndex (4,7,9),true,(109359/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[152, 31, 6],⟨areaIndex (3,5,9),true,(378713/1000000)⟩⟩, .regular ⟨.polynomial 36,[146, 5, 142],⟨areaIndex (4,5,7),true,(141501/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 13, 142],⟨areaIndex (4,8,9),true,(299361/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,2,5),true,(18221/62500)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,5),false,(689203/1000000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (2,4,5),false,(220323/250000)⟩⟩,
   .regular ⟨.polynomial 15,[29],⟨areaIndex (2,3,4),false,(74623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[145, 161, 176, 178, 179, 166, 20],⟨areaIndex (2,7,9),true,(2381/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 157, 11, 13, 4, 29, 18],⟨areaIndex (0,5,7),true,(95853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[3, 7, 33, 166, 22, 153],⟨areaIndex (4,7,9),true,(21933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[120, 14, 13, 167, 169, 163, 28],⟨areaIndex (3,7,9),true,(128347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[144, 156, 162, 18, 185, 33, 7],⟨areaIndex (0,2,8),true,(263/1000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(263/1000)⟩, ⟨areaIndex (3,7,9),true,(128347/1000000)⟩, ⟨areaIndex (4,7,9),true,(21933/200000)⟩,
   ⟨areaIndex (0,5,7),true,(95853/500000)⟩, ⟨areaIndex (2,7,9),true,(2381/25000)⟩, ⟨areaIndex (2,3,4),false,(74623/250000)⟩,
   ⟨areaIndex (2,4,5),false,(220323/250000)⟩, ⟨areaIndex (2,3,5),false,(689203/1000000)⟩, ⟨areaIndex (0,2,5),true,(18221/62500)⟩,
   ⟨areaIndex (4,8,9),true,(299361/1000000)⟩, ⟨areaIndex (4,5,7),true,(141501/500000)⟩, ⟨areaIndex (3,5,9),true,(378713/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[145, 157, 163, 19, 33, 14],⟨areaIndex (0,5,8),true,(105811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[146, 158, 164, 20, 6, 8],⟨areaIndex (2,3,8),false,(517241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[147, 159, 165, 21, 26, 8],⟨areaIndex (2,4,8),false,(581721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[148, 160, 166, 22, 14, 159],⟨areaIndex (5,8,9),true,(34163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[148, 0, 13, 161, 148],⟨areaIndex (5,8,9),false,(452711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[126, 157, 7, 21, 39, 5, 189],⟨areaIndex (0,2,7),true,(169583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[127, 158, 8, 22, 41, 27, 33],⟨areaIndex (2,5,7),true,(44373/200000)⟩⟩, .regular ⟨.polynomial 16,[22, 160],⟨areaIndex (2,4,5),true,(702261/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 189, 177],⟨areaIndex (0,2,4),true,(355583/1000000)⟩⟩, .regular ⟨.polynomial 18,[192, 12, 173],⟨areaIndex (0,3,5),true,(188853/500000)⟩⟩,
   .regular ⟨.polynomial 34,[190, 9, 167],⟨areaIndex (0,4,5),true,(291811/1000000)⟩⟩, .regular ⟨.polynomial 20,[175, 12, 29],⟨areaIndex (3,5,9),true,(75773/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(75773/200000)⟩, ⟨areaIndex (0,4,5),true,(291811/1000000)⟩, ⟨areaIndex (0,3,5),true,(188853/500000)⟩,
   ⟨areaIndex (0,2,4),true,(355583/1000000)⟩, ⟨areaIndex (2,4,5),true,(702261/1000000)⟩, ⟨areaIndex (2,5,7),true,(44373/200000)⟩,
   ⟨areaIndex (0,2,7),true,(169583/1000000)⟩, ⟨areaIndex (5,8,9),false,(452711/1000000)⟩, ⟨areaIndex (5,8,9),true,(34163/200000)⟩,
   ⟨areaIndex (2,4,8),false,(581721/1000000)⟩, ⟨areaIndex (2,3,8),false,(517241/1000000)⟩, ⟨areaIndex (0,5,8),true,(105811/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[173, 13, 164],⟨areaIndex (3,8,9),true,(314347/1000000)⟩⟩, .regular ⟨.polynomial 37,[29, 15, 165],⟨areaIndex (4,8,9),true,(299667/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[202, 6, 22, 40, 165],⟨areaIndex (1,2,5),true,(111599/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 40, 199, 7, 166],⟨areaIndex (2,5,9),true,(111599/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[193, 8, 1, 40, 23],⟨areaIndex (1,2,4),true,(113983/1000000)⟩⟩, .regular ⟨.polynomial 25,[41, 1, 188, 9, 24],⟨areaIndex (2,4,9),true,(113983/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 183, 0, 30, 162],⟨areaIndex (2,3,4),true,(119203/1000000)⟩⟩, .regular ⟨.polynomial 3,[188, 175, 1, 29, 25],⟨areaIndex (4,7,9),true,(54919/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 177, 9, 183, 165],⟨areaIndex (0,5,8),true,(106611/1000000)⟩⟩, .regular ⟨.polynomial 5,[184, 177, 9, 178, 166],⟨areaIndex (5,8,9),true,(170839/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[185, 8, 9, 179, 17],⟨areaIndex (3,4,8),true,(15767/125000)⟩⟩, .regular ⟨.polynomial 7,[176, 5, 175, 15, 1, 192, 20],⟨areaIndex (5,7,9),true,(31561/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(31561/200000)⟩, ⟨areaIndex (3,4,8),true,(15767/125000)⟩, ⟨areaIndex (5,8,9),true,(170839/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(106611/1000000)⟩, ⟨areaIndex (4,7,9),true,(54919/500000)⟩, ⟨areaIndex (2,3,4),true,(119203/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(113983/1000000)⟩, ⟨areaIndex (1,2,4),true,(113983/1000000)⟩, ⟨areaIndex (2,5,9),true,(111599/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(111599/1000000)⟩, ⟨areaIndex (4,8,9),true,(299667/1000000)⟩, ⟨areaIndex (3,8,9),true,(314347/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[36, 28, 12, 193, 189, 17, 168],⟨areaIndex (2,3,7),true,(101137/1000000)⟩⟩, .regular ⟨.polynomial 35,[194, 188, 40, 37, 38, 189, 32],⟨areaIndex (4,7,8),true,(98189/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 178, 10, 0, 8, 179, 170],⟨areaIndex (2,7,8),true,(51397/500000)⟩⟩, .regular ⟨.polynomial 32,[207, 6, 184],⟨areaIndex (0,4,5),true,(292611/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 21, 192],⟨areaIndex (2,3,5),true,(208001/500000)⟩⟩, .regular ⟨.polynomial 33,[198, 2, 3],⟨areaIndex (2,4,8),true,(293983/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 193, 187],⟨areaIndex (3,4,5),true,(39017/125000)⟩⟩, .regular ⟨.polynomial 11,[195, 32, 7],⟨areaIndex (3,5,9),true,(23697/62500)⟩⟩,
   .regular ⟨.polynomial 36,[189, 6, 185],⟨areaIndex (4,5,7),true,(284189/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 13, 185],⟨areaIndex (4,8,9),true,(301027/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (0,2,5),true,(292611/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,5),false,(85983/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(85983/125000)⟩, ⟨areaIndex (0,2,5),true,(292611/1000000)⟩, ⟨areaIndex (4,8,9),true,(301027/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(284189/1000000)⟩, ⟨areaIndex (3,5,9),true,(23697/62500)⟩, ⟨areaIndex (3,4,5),true,(39017/125000)⟩,
   ⟨areaIndex (2,4,8),true,(293983/1000000)⟩, ⟨areaIndex (2,3,5),true,(208001/500000)⟩, ⟨areaIndex (0,4,5),true,(292611/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(51397/500000)⟩, ⟨areaIndex (4,7,8),true,(98189/1000000)⟩, ⟨areaIndex (2,3,7),true,(101137/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[7],⟨areaIndex (3,4,5),false,(291999/500000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (2,4,5),false,(880797/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[30],⟨areaIndex (2,3,4),false,(297739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[189, 205, 220, 222, 223, 210, 21],⟨areaIndex (2,7,9),true,(47649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[38, 201, 13, 15, 5, 30, 19],⟨areaIndex (0,5,7),true,(193929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[3, 8, 34, 210, 23, 197],⟨areaIndex (4,7,9),true,(110053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[39, 16, 15, 211, 213, 207, 29],⟨areaIndex (3,7,9),true,(64193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[6, 200, 206, 20, 229, 34, 8],⟨areaIndex (0,2,8),true,(263529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[7, 201, 207, 21, 34, 16],⟨areaIndex (0,5,8),true,(53373/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[8, 202, 208, 22, 6, 9],⟨areaIndex (2,3,8),false,(258099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[9, 203, 209, 23, 27, 8],⟨areaIndex (2,4,8),false,(290643/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 204, 210, 24, 18, 39],⟨areaIndex (2,5,8),true,(1113/6250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1113/6250)⟩, ⟨areaIndex (2,4,8),false,(290643/500000)⟩, ⟨areaIndex (2,3,8),false,(258099/500000)⟩,
   ⟨areaIndex (0,5,8),true,(53373/500000)⟩, ⟨areaIndex (0,2,8),true,(263529/1000000)⟩, ⟨areaIndex (3,7,9),true,(64193/500000)⟩,
   ⟨areaIndex (4,7,9),true,(110053/1000000)⟩, ⟨areaIndex (0,5,7),true,(193929/1000000)⟩, ⟨areaIndex (2,7,9),true,(47649/500000)⟩,
   ⟨areaIndex (2,3,4),false,(297739/1000000)⟩, ⟨areaIndex (2,4,5),false,(880797/1000000)⟩, ⟨areaIndex (3,4,5),false,(291999/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[11, 205, 211, 25, 213, 192],⟨areaIndex (4,8,9),false,(70139/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[12, 206, 212, 26, 17, 205],⟨areaIndex (5,8,9),true,(10681/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[194, 0, 16, 207, 194],⟨areaIndex (5,8,9),false,(90209/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[2, 203, 9, 25, 42, 7, 235],⟨areaIndex (0,2,7),true,(169967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[3, 204, 10, 26, 44, 4, 36],⟨areaIndex (2,5,7),true,(44507/200000)⟩⟩, .regular ⟨.polynomial 16,[26, 206],⟨areaIndex (2,4,5),true,(175661/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 235, 223],⟨areaIndex (0,2,4),true,(355967/1000000)⟩⟩, .regular ⟨.polynomial 18,[238, 14, 219],⟨areaIndex (0,3,5),true,(379929/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[236, 11, 213],⟨areaIndex (0,4,5),true,(146373/500000)⟩⟩, .regular ⟨.polynomial 20,[221, 14, 33],⟨areaIndex (3,5,9),true,(379191/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[219, 15, 210],⟨areaIndex (3,8,9),true,(157193/500000)⟩⟩, .regular ⟨.polynomial 37,[33, 17, 211],⟨areaIndex (4,8,9),true,(150621/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(150621/500000)⟩, ⟨areaIndex (3,8,9),true,(157193/500000)⟩, ⟨areaIndex (3,5,9),true,(379191/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(146373/500000)⟩, ⟨areaIndex (0,3,5),true,(379929/1000000)⟩, ⟨areaIndex (0,2,4),true,(355967/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(175661/250000)⟩, ⟨areaIndex (2,5,7),true,(44507/200000)⟩, ⟨areaIndex (0,2,7),true,(169967/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(90209/200000)⟩, ⟨areaIndex (5,8,9),true,(10681/62500)⟩, ⟨areaIndex (4,8,9),false,(70139/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[248, 6, 25, 43, 211],⟨areaIndex (1,2,5),true,(27989/250000)⟩⟩, .regular ⟨.polynomial 23,[26, 43, 245, 7, 212],⟨areaIndex (2,5,9),true,(27989/250000)⟩⟩,
   .regular ⟨.polynomial 24,[239, 8, 1, 43, 26],⟨areaIndex (1,2,4),true,(114399/1000000)⟩⟩, .regular ⟨.polynomial 25,[44, 1, 234, 9, 27],⟨areaIndex (2,4,9),true,(114399/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 229, 0, 33, 208],⟨areaIndex (2,3,4),true,(5979/50000)⟩⟩, .regular ⟨.polynomial 3,[234, 221, 1, 32, 27],⟨areaIndex (4,7,9),true,(110187/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 223, 9, 229, 29],⟨areaIndex (0,5,8),true,(107121/1000000)⟩⟩, .regular ⟨.polynomial 5,[230, 223, 9, 224, 30],⟨areaIndex (5,8,9),true,(85451/500000)⟩⟩,
   .regular ⟨.polynomial 6,[231, 8, 9, 225, 17],⟨areaIndex (3,4,8),true,(25387/200000)⟩⟩, .regular ⟨.polynomial 7,[222, 5, 221, 15, 1, 238, 22],⟨areaIndex (5,7,9),true,(158061/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 30, 12, 239, 235, 17, 214],⟨areaIndex (2,3,7),true,(101419/1000000)⟩⟩, .regular ⟨.polynomial 35,[240, 234, 44, 40, 41, 235, 35],⟨areaIndex (4,7,8),true,(19793/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(19793/200000)⟩, ⟨areaIndex (2,3,7),true,(101419/1000000)⟩, ⟨areaIndex (5,7,9),true,(158061/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25387/200000)⟩, ⟨areaIndex (5,8,9),true,(85451/500000)⟩, ⟨areaIndex (0,5,8),true,(107121/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(110187/1000000)⟩, ⟨areaIndex (2,3,4),true,(5979/50000)⟩, ⟨areaIndex (2,4,9),true,(114399/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(114399/1000000)⟩, ⟨areaIndex (2,5,9),true,(27989/250000)⟩, ⟨areaIndex (1,2,5),true,(27989/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 8,[18, 224, 10, 0, 8, 225, 216],⟨areaIndex (2,7,8),true,(51513/500000)⟩⟩, .regular ⟨.polynomial 32,[253, 6, 230],⟨areaIndex (0,4,5),true,(293121/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 21, 238],⟨areaIndex (2,3,5),true,(208477/500000)⟩⟩, .regular ⟨.polynomial 33,[244, 2, 3],⟨areaIndex (2,4,8),true,(294991/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 239, 233],⟨areaIndex (3,4,5),true,(62587/200000)⟩⟩, .regular ⟨.polynomial 11,[241, 34, 7],⟨areaIndex (3,5,9),true,(379447/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[235, 6, 231],⟨areaIndex (4,5,7),true,(56993/200000)⟩⟩, .regular ⟨.polynomial 12,[7, 13, 231],⟨areaIndex (4,8,9),true,(37769/125000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (0,2,5),true,(293121/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,5),false,(137413/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7],⟨areaIndex (3,4,5),false,(291523/500000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (2,4,5),false,(44021/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(44021/50000)⟩, ⟨areaIndex (3,4,5),false,(291523/500000)⟩, ⟨areaIndex (2,3,5),false,(137413/200000)⟩,
   ⟨areaIndex (0,2,5),true,(293121/1000000)⟩, ⟨areaIndex (4,8,9),true,(37769/125000)⟩, ⟨areaIndex (4,5,7),true,(56993/200000)⟩,
   ⟨areaIndex (3,5,9),true,(379447/1000000)⟩, ⟨areaIndex (3,4,5),true,(62587/200000)⟩, ⟨areaIndex (2,4,8),true,(294991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(208477/500000)⟩, ⟨areaIndex (0,4,5),true,(293121/1000000)⟩, ⟨areaIndex (2,7,8),true,(51513/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[30],⟨areaIndex (2,3,4),false,(74339/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[235, 251, 266, 268, 269, 256, 21],⟨areaIndex (2,7,9),true,(5959/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 247, 13, 15, 5, 30, 19],⟨areaIndex (0,5,7),true,(4877/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[3, 8, 34, 256, 23, 243],⟨areaIndex (4,7,9),true,(22067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[41, 16, 15, 257, 259, 253, 29],⟨areaIndex (3,7,9),true,(128419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[6, 246, 252, 20, 275, 34, 8],⟨areaIndex (0,2,8),true,(131921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[7, 247, 253, 21, 34, 16],⟨areaIndex (0,5,8),true,(26839/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[8, 248, 254, 22, 6, 9],⟨areaIndex (2,3,8),false,(32207/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[9, 249, 255, 23, 27, 8],⟨areaIndex (2,4,8),false,(1814/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 250, 256, 24, 18, 39],⟨areaIndex (2,5,8),true,(178583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[11, 251, 257, 25, 259, 238],⟨areaIndex (4,8,9),false,(70081/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[12, 252, 258, 26, 17, 251],⟨areaIndex (5,8,9),true,(85611/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(85611/500000)⟩, ⟨areaIndex (4,8,9),false,(70081/125000)⟩, ⟨areaIndex (2,5,8),true,(178583/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(1814/3125)⟩, ⟨areaIndex (2,3,8),false,(32207/62500)⟩, ⟨areaIndex (0,5,8),true,(26839/250000)⟩,
   ⟨areaIndex (0,2,8),true,(131921/500000)⟩, ⟨areaIndex (3,7,9),true,(128419/1000000)⟩, ⟨areaIndex (4,7,9),true,(22067/200000)⟩,
   ⟨areaIndex (0,5,7),true,(4877/25000)⟩, ⟨areaIndex (2,7,9),true,(5959/62500)⟩, ⟨areaIndex (2,3,4),false,(74339/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[240, 0, 16, 253, 240],⟨areaIndex (5,8,9),false,(1406/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[2, 249, 9, 25, 42, 7, 281],⟨areaIndex (0,2,7),true,(85121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[3, 250, 10, 26, 44, 4, 36],⟨areaIndex (2,5,7),true,(223051/1000000)⟩⟩, .regular ⟨.polynomial 16,[26, 252],⟨areaIndex (2,4,5),true,(175719/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 281, 269],⟨areaIndex (0,2,4),true,(178121/500000)⟩⟩, .regular ⟨.polynomial 18,[284, 14, 265],⟨areaIndex (0,3,5),true,(9527/25000)⟩⟩,
   .regular ⟨.polynomial 34,[282, 11, 259],⟨areaIndex (0,4,5),true,(73339/250000)⟩⟩, .regular ⟨.polynomial 20,[267, 14, 33],⟨areaIndex (3,5,9),true,(9487/25000)⟩⟩,
   .regular ⟨.polynomial 21,[265, 15, 256],⟨areaIndex (3,8,9),true,(314419/1000000)⟩⟩, .regular ⟨.polynomial 37,[33, 17, 257],⟨areaIndex (4,8,9),true,(3023/10000)⟩⟩,
   .regular ⟨.polynomial 22,[294, 6, 25, 43, 257],⟨areaIndex (1,2,5),true,(22437/200000)⟩⟩, .regular ⟨.polynomial 23,[26, 43, 291, 7, 258],⟨areaIndex (2,5,9),true,(22437/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(22437/200000)⟩, ⟨areaIndex (1,2,5),true,(22437/200000)⟩, ⟨areaIndex (4,8,9),true,(3023/10000)⟩,
   ⟨areaIndex (3,8,9),true,(314419/1000000)⟩, ⟨areaIndex (3,5,9),true,(9487/25000)⟩, ⟨areaIndex (0,4,5),true,(73339/250000)⟩,
   ⟨areaIndex (0,3,5),true,(9527/25000)⟩, ⟨areaIndex (0,2,4),true,(178121/500000)⟩, ⟨areaIndex (2,4,5),true,(175719/250000)⟩,
   ⟨areaIndex (2,5,7),true,(223051/1000000)⟩, ⟨areaIndex (0,2,7),true,(85121/500000)⟩, ⟨areaIndex (5,8,9),false,(1406/3125)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 24,[285, 8, 1, 43, 26],⟨areaIndex (1,2,4),true,(22933/200000)⟩⟩, .regular ⟨.polynomial 25,[44, 1, 280, 9, 27],⟨areaIndex (2,4,9),true,(22933/200000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 275, 0, 33, 254],⟨areaIndex (2,3,4),true,(29953/250000)⟩⟩, .regular ⟨.polynomial 3,[280, 267, 1, 32, 27],⟨areaIndex (4,7,9),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 269, 9, 275, 29],⟨areaIndex (0,5,8),true,(107577/1000000)⟩⟩, .regular ⟨.polynomial 5,[276, 269, 9, 270, 30],⟨areaIndex (5,8,9),true,(171227/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[277, 8, 9, 271, 17],⟨areaIndex (3,4,8),true,(127477/1000000)⟩⟩, .regular ⟨.polynomial 7,[268, 5, 267, 15, 1, 284, 22],⟨areaIndex (5,7,9),true,(39603/250000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 30, 12, 285, 281, 17, 260],⟨areaIndex (2,3,7),true,(50807/500000)⟩⟩, .regular ⟨.polynomial 35,[286, 280, 44, 40, 41, 281, 35],⟨areaIndex (4,7,8),true,(49721/500000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 270, 10, 0, 8, 271, 262],⟨areaIndex (2,7,8),true,(103171/1000000)⟩⟩, .regular ⟨.polynomial 32,[299, 6, 276],⟨areaIndex (0,4,5),true,(293577/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(293577/1000000)⟩, ⟨areaIndex (2,7,8),true,(103171/1000000)⟩, ⟨areaIndex (4,7,8),true,(49721/500000)⟩,
   ⟨areaIndex (2,3,7),true,(50807/500000)⟩, ⟨areaIndex (5,7,9),true,(39603/250000)⟩, ⟨areaIndex (3,4,8),true,(127477/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(171227/1000000)⟩, ⟨areaIndex (0,5,8),true,(107577/1000000)⟩, ⟨areaIndex (4,7,9),true,(110421/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(29953/250000)⟩, ⟨areaIndex (2,4,9),true,(22933/200000)⟩, ⟨areaIndex (1,2,4),true,(22933/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[3, 21, 284],⟨areaIndex (2,3,5),true,(83533/200000)⟩⟩, .regular ⟨.polynomial 33,[290, 2, 3],⟨areaIndex (2,4,8),true,(295613/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 285, 279],⟨areaIndex (3,4,5),true,(313477/1000000)⟩⟩, .regular ⟨.polynomial 11,[287, 34, 7],⟨areaIndex (3,5,9),true,(379831/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[281, 6, 277],⟨areaIndex (4,5,7),true,(142721/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 13, 277],⟨areaIndex (4,8,9),true,(302863/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (0,2,5),true,(293577/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,5),false,(686523/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7],⟨areaIndex (3,4,5),false,(116467/200000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (2,4,5),false,(220047/250000)⟩⟩,
   .regular ⟨.polynomial 15,[30],⟨areaIndex (2,3,4),false,(74281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[281, 297, 312, 314, 315, 302, 21],⟨areaIndex (2,7,9),true,(95373/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(95373/1000000)⟩, ⟨areaIndex (2,3,4),false,(74281/250000)⟩, ⟨areaIndex (2,4,5),false,(220047/250000)⟩,
   ⟨areaIndex (3,4,5),false,(116467/200000)⟩, ⟨areaIndex (2,3,5),false,(686523/1000000)⟩, ⟨areaIndex (0,2,5),true,(293577/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(302863/1000000)⟩, ⟨areaIndex (4,5,7),true,(142721/500000)⟩, ⟨areaIndex (3,5,9),true,(379831/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(313477/1000000)⟩, ⟨areaIndex (2,4,8),true,(295613/1000000)⟩, ⟨areaIndex (2,3,5),true,(83533/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 293, 13, 15, 5, 30, 19],⟨areaIndex (0,5,7),true,(195903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[3, 8, 34, 302, 23, 289],⟨areaIndex (4,7,9),true,(6907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[41, 16, 15, 303, 305, 299, 29],⟨areaIndex (3,7,9),true,(64237/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[6, 292, 298, 20, 321, 34, 8],⟨areaIndex (0,2,8),true,(132043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[7, 293, 299, 21, 34, 16],⟨areaIndex (0,5,8),true,(107743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[8, 294, 300, 22, 6, 9],⟨areaIndex (2,3,8),false,(514697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[9, 295, 301, 23, 27, 8],⟨areaIndex (2,4,8),false,(579919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 296, 302, 24, 18, 39],⟨areaIndex (2,5,8),true,(22369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[11, 297, 303, 25, 305, 284],⟨areaIndex (4,8,9),false,(560301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[12, 298, 304, 26, 17, 297],⟨areaIndex (5,8,9),true,(42873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[286, 0, 16, 299, 286],⟨areaIndex (5,8,9),false,(449209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[2, 295, 9, 25, 42, 7, 327],⟨areaIndex (0,2,7),true,(170437/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(170437/1000000)⟩, ⟨areaIndex (5,8,9),false,(449209/1000000)⟩, ⟨areaIndex (5,8,9),true,(42873/250000)⟩,
   ⟨areaIndex (4,8,9),false,(560301/1000000)⟩, ⟨areaIndex (2,5,8),true,(22369/125000)⟩, ⟨areaIndex (2,4,8),false,(579919/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(514697/1000000)⟩, ⟨areaIndex (0,5,8),true,(107743/1000000)⟩, ⟨areaIndex (0,2,8),true,(132043/500000)⟩,
   ⟨areaIndex (3,7,9),true,(64237/500000)⟩, ⟨areaIndex (4,7,9),true,(6907/62500)⟩, ⟨areaIndex (0,5,7),true,(195903/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[3, 296, 10, 26, 44, 4, 36],⟨areaIndex (2,5,7),true,(111699/500000)⟩⟩, .regular ⟨.polynomial 16,[26, 298],⟨areaIndex (2,4,5),true,(703021/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 327, 315],⟨areaIndex (0,2,4),true,(356437/1000000)⟩⟩, .regular ⟨.polynomial 18,[330, 14, 311],⟨areaIndex (0,3,5),true,(381903/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[328, 11, 305],⟨areaIndex (0,4,5),true,(293743/1000000)⟩⟩, .regular ⟨.polynomial 20,[313, 14, 33],⟨areaIndex (3,5,9),true,(189943/500000)⟩⟩,
   .regular ⟨.polynomial 21,[311, 15, 302],⟨areaIndex (3,8,9),true,(157237/500000)⟩⟩, .regular ⟨.polynomial 37,[33, 17, 303],⟨areaIndex (4,8,9),true,(151477/500000)⟩⟩,
   .regular ⟨.polynomial 22,[340, 6, 25, 43, 303],⟨areaIndex (1,2,5),true,(28087/250000)⟩⟩, .regular ⟨.polynomial 23,[26, 43, 337, 7, 304],⟨areaIndex (2,5,9),true,(28087/250000)⟩⟩,
   .regular ⟨.polynomial 24,[331, 8, 1, 43, 26],⟨areaIndex (1,2,4),true,(114841/1000000)⟩⟩, .regular ⟨.polynomial 25,[44, 1, 326, 9, 27],⟨areaIndex (2,4,9),true,(114841/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(114841/1000000)⟩, ⟨areaIndex (1,2,4),true,(114841/1000000)⟩, ⟨areaIndex (2,5,9),true,(28087/250000)⟩,
   ⟨areaIndex (1,2,5),true,(28087/250000)⟩, ⟨areaIndex (4,8,9),true,(151477/500000)⟩, ⟨areaIndex (3,8,9),true,(157237/500000)⟩,
   ⟨areaIndex (3,5,9),true,(189943/500000)⟩, ⟨areaIndex (0,4,5),true,(293743/1000000)⟩, ⟨areaIndex (0,3,5),true,(381903/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(356437/1000000)⟩, ⟨areaIndex (2,4,5),true,(703021/1000000)⟩, ⟨areaIndex (2,5,7),true,(111699/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[10, 321, 0, 33, 300],⟨areaIndex (2,3,4),true,(119967/1000000)⟩⟩, .regular ⟨.polynomial 3,[326, 313, 1, 32, 27],⟨areaIndex (4,7,9),true,(11057/100000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 315, 9, 321, 29],⟨areaIndex (0,5,8),true,(107901/1000000)⟩⟩, .regular ⟨.polynomial 5,[322, 315, 9, 316, 30],⟨areaIndex (5,8,9),true,(171501/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[323, 8, 9, 317, 17],⟨areaIndex (3,4,8),true,(63913/500000)⟩⟩, .regular ⟨.polynomial 7,[314, 5, 313, 15, 1, 330, 22],⟨areaIndex (5,7,9),true,(158661/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 30, 12, 331, 327, 17, 306],⟨areaIndex (2,3,7),true,(101769/1000000)⟩⟩, .regular ⟨.polynomial 35,[332, 326, 44, 40, 41, 327, 35],⟨areaIndex (4,7,8),true,(99753/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 316, 10, 0, 8, 317, 308],⟨areaIndex (2,7,8),true,(103267/1000000)⟩⟩, .regular ⟨.polynomial 32,[345, 6, 322],⟨areaIndex (0,4,5),true,(293901/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 21, 330],⟨areaIndex (2,3,5),true,(418167/1000000)⟩⟩, .regular ⟨.polynomial 33,[336, 2, 3],⟨areaIndex (2,4,8),true,(14801/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14801/50000)⟩, ⟨areaIndex (2,3,5),true,(418167/1000000)⟩, ⟨areaIndex (0,4,5),true,(293901/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(103267/1000000)⟩, ⟨areaIndex (4,7,8),true,(99753/1000000)⟩, ⟨areaIndex (2,3,7),true,(101769/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(158661/1000000)⟩, ⟨areaIndex (3,4,8),true,(63913/500000)⟩, ⟨areaIndex (5,8,9),true,(171501/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(107901/1000000)⟩, ⟨areaIndex (4,7,9),true,(11057/100000)⟩, ⟨areaIndex (2,3,4),true,(119967/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[7, 331, 325],⟨areaIndex (3,4,5),true,(156913/500000)⟩⟩, .regular ⟨.polynomial 11,[333, 34, 7],⟨areaIndex (3,5,9),true,(76027/200000)⟩⟩,
   .regular ⟨.polynomial 36,[327, 6, 323],⟨areaIndex (4,5,7),true,(285753/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 13, 323],⟨areaIndex (4,8,9),true,(303323/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (0,2,5),true,(293901/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,5),false,(343087/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7],⟨areaIndex (3,4,5),false,(581833/1000000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (2,4,5),false,(880033/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[30],⟨areaIndex (2,3,4),false,(296979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[327, 343, 358, 360, 361, 348, 21],⟨areaIndex (2,7,9),true,(2981/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 339, 13, 15, 5, 30, 19],⟨areaIndex (0,5,7),true,(196483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[3, 8, 34, 348, 23, 335],⟨areaIndex (4,7,9),true,(11063/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(11063/100000)⟩, ⟨areaIndex (0,5,7),true,(196483/1000000)⟩, ⟨areaIndex (2,7,9),true,(2981/31250)⟩,
   ⟨areaIndex (2,3,4),false,(296979/1000000)⟩, ⟨areaIndex (2,4,5),false,(880033/1000000)⟩, ⟨areaIndex (3,4,5),false,(581833/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(343087/500000)⟩, ⟨areaIndex (0,2,5),true,(293901/1000000)⟩, ⟨areaIndex (4,8,9),true,(303323/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(285753/1000000)⟩, ⟨areaIndex (3,5,9),true,(76027/200000)⟩, ⟨areaIndex (3,4,5),true,(156913/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[41, 16, 15, 349, 351, 345, 29],⟨areaIndex (3,7,9),true,(128517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[6, 338, 344, 20, 367, 34, 8],⟨areaIndex (0,2,8),true,(4129/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[7, 339, 345, 21, 34, 16],⟨areaIndex (0,5,8),true,(5401/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[8, 340, 346, 22, 6, 9],⟨areaIndex (2,3,8),false,(32143/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[9, 341, 347, 23, 27, 8],⟨areaIndex (2,4,8),false,(57953/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 342, 348, 24, 18, 39],⟨areaIndex (2,5,8),true,(17921/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[11, 343, 349, 25, 351, 330],⟨areaIndex (4,8,9),false,(112011/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[12, 344, 350, 26, 17, 343],⟨areaIndex (5,8,9),true,(171689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[332, 0, 16, 345, 332],⟨areaIndex (5,8,9),false,(448749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[2, 341, 9, 25, 42, 7, 373],⟨areaIndex (0,2,7),true,(170573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[3, 342, 10, 26, 44, 4, 36],⟨areaIndex (2,5,7),true,(223639/1000000)⟩⟩, .regular ⟨.polynomial 16,[26, 344],⟨areaIndex (2,4,5),true,(703117/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(703117/1000000)⟩, ⟨areaIndex (2,5,7),true,(223639/1000000)⟩, ⟨areaIndex (0,2,7),true,(170573/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(448749/1000000)⟩, ⟨areaIndex (5,8,9),true,(171689/1000000)⟩, ⟨areaIndex (4,8,9),false,(112011/200000)⟩,
   ⟨areaIndex (2,5,8),true,(17921/100000)⟩, ⟨areaIndex (2,4,8),false,(57953/100000)⟩, ⟨areaIndex (2,3,8),false,(32143/62500)⟩,
   ⟨areaIndex (0,5,8),true,(5401/50000)⟩, ⟨areaIndex (0,2,8),true,(4129/15625)⟩, ⟨areaIndex (3,7,9),true,(128517/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[2, 373, 361],⟨areaIndex (0,2,4),true,(356573/1000000)⟩⟩, .regular ⟨.polynomial 18,[376, 14, 357],⟨areaIndex (0,3,5),true,(382483/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[374, 11, 351],⟨areaIndex (0,4,5),true,(14701/50000)⟩⟩, .regular ⟨.polynomial 20,[359, 14, 33],⟨areaIndex (3,5,9),true,(190089/500000)⟩⟩,
   .regular ⟨.polynomial 21,[357, 15, 348],⟨areaIndex (3,8,9),true,(314517/1000000)⟩⟩, .regular ⟨.polynomial 37,[33, 17, 349],⟨areaIndex (4,8,9),true,(303383/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[386, 6, 25, 43, 349],⟨areaIndex (1,2,5),true,(112459/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 43, 383, 7, 350],⟨areaIndex (2,5,9),true,(112459/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[377, 8, 1, 43, 26],⟨areaIndex (1,2,4),true,(57479/500000)⟩⟩, .regular ⟨.polynomial 25,[44, 1, 372, 9, 27],⟨areaIndex (2,4,9),true,(57479/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 367, 0, 33, 346],⟨areaIndex (2,3,4),true,(30017/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 360, 8, 366, 28],⟨areaIndex (0,5,8),true,(27033/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27033/250000)⟩, ⟨areaIndex (2,3,4),true,(30017/250000)⟩, ⟨areaIndex (2,4,9),true,(57479/500000)⟩,
   ⟨areaIndex (1,2,4),true,(57479/500000)⟩, ⟨areaIndex (2,5,9),true,(112459/1000000)⟩, ⟨areaIndex (1,2,5),true,(112459/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(303383/1000000)⟩, ⟨areaIndex (3,8,9),true,(314517/1000000)⟩, ⟨areaIndex (3,5,9),true,(190089/500000)⟩,
   ⟨areaIndex (0,4,5),true,(14701/50000)⟩, ⟨areaIndex (0,3,5),true,(382483/1000000)⟩, ⟨areaIndex (0,2,4),true,(356573/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 5,[367, 360, 8, 361, 29],⟨areaIndex (5,8,9),true,(10731/62500)⟩⟩, .regular ⟨.polynomial 6,[368, 7, 8, 362, 16],⟨areaIndex (3,4,8),true,(25611/200000)⟩⟩,
   .regular ⟨.polynomial 7,[359, 4, 358, 14, 1, 375, 21],⟨areaIndex (5,7,9),true,(158833/1000000)⟩⟩, .regular ⟨.polynomial 30,[38, 29, 11, 376, 372, 16, 351],⟨areaIndex (2,3,7),true,(50937/500000)⟩⟩,
   .regular ⟨.polynomial 35,[377, 371, 43, 39, 40, 372, 34],⟨areaIndex (4,7,8),true,(19991/200000)⟩⟩, .regular ⟨.polynomial 40,[378, 13, 31, 40, 7, 373, 35],⟨areaIndex (4,7,9),true,(22147/200000)⟩⟩,
   .regular ⟨.polynomial 41,[396, 363, 16, 45, 37, 371, 36],⟨areaIndex (0,7,8),true,(12857/100000)⟩⟩, .regular ⟨.polynomial 8,[19, 363, 11, 2, 9, 364, 355],⟨areaIndex (2,7,8),true,(10333/100000)⟩⟩,
   .regular ⟨.polynomial 42,[395, 1, 373],⟨areaIndex (0,3,8),true,(31457/100000)⟩⟩, .regular ⟨.polynomial 32,[393, 9, 370],⟨areaIndex (0,4,5),true,(73533/250000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 23, 378],⟨areaIndex (2,3,5),true,(418513/1000000)⟩⟩, .regular ⟨.polynomial 33,[384, 3, 6],⟨areaIndex (2,4,8),true,(59257/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(59257/200000)⟩, ⟨areaIndex (2,3,5),true,(418513/1000000)⟩, ⟨areaIndex (0,4,5),true,(73533/250000)⟩,
   ⟨areaIndex (0,3,8),true,(31457/100000)⟩, ⟨areaIndex (2,7,8),true,(10333/100000)⟩, ⟨areaIndex (0,7,8),true,(12857/100000)⟩,
   ⟨areaIndex (4,7,9),true,(22147/200000)⟩, ⟨areaIndex (4,7,8),true,(19991/200000)⟩, ⟨areaIndex (2,3,7),true,(50937/500000)⟩,
   ⟨areaIndex (5,7,9),true,(158833/1000000)⟩, ⟨areaIndex (3,4,8),true,(25611/200000)⟩, ⟨areaIndex (5,8,9),true,(10731/62500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 10,[10, 379, 373],⟨areaIndex (3,4,5),true,(62811/200000)⟩⟩, .regular ⟨.polynomial 11,[381, 36, 10],⟨areaIndex (3,5,9),true,(7607/20000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 8, 370],⟨areaIndex (4,8,9),true,(30369/100000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,2,5),true,(73533/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,5),false,(137189/200000)⟩⟩, .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(581487/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19],⟨areaIndex (2,4,5),false,(219983/250000)⟩⟩, .regular ⟨.polynomial 15,[31],⟨areaIndex (2,3,4),false,(296883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[374, 390, 405, 407, 408, 395, 22],⟨areaIndex (2,7,9),true,(19081/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[41, 386, 13, 17, 5, 31, 21],⟨areaIndex (0,5,7),true,(196889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[41, 17, 14, 395, 397, 391, 29],⟨areaIndex (3,7,9),true,(128547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[5, 384, 390, 21, 413, 34, 7],⟨areaIndex (0,2,8),true,(132187/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(132187/500000)⟩, ⟨areaIndex (3,7,9),true,(128547/1000000)⟩, ⟨areaIndex (0,5,7),true,(196889/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19081/200000)⟩, ⟨areaIndex (2,3,4),false,(296883/1000000)⟩, ⟨areaIndex (2,4,5),false,(219983/250000)⟩,
   ⟨areaIndex (3,4,5),false,(581487/1000000)⟩, ⟨areaIndex (2,3,5),false,(137189/200000)⟩, ⟨areaIndex (0,2,5),true,(73533/250000)⟩,
   ⟨areaIndex (4,8,9),true,(30369/100000)⟩, ⟨areaIndex (3,5,9),true,(7607/20000)⟩, ⟨areaIndex (3,4,5),true,(62811/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[6, 385, 391, 22, 34, 14],⟨areaIndex (0,5,8),true,(54107/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[7, 386, 392, 23, 5, 8],⟨areaIndex (2,3,8),false,(257007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[8, 387, 393, 24, 27, 7],⟨areaIndex (2,4,8),false,(289633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[9, 388, 394, 25, 16, 39],⟨areaIndex (2,5,8),true,(179387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[10, 389, 395, 26, 397, 376],⟨areaIndex (4,8,9),false,(279943/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[11, 390, 396, 27, 15, 389],⟨areaIndex (5,8,9),true,(6873/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[378, 0, 15, 391, 378],⟨areaIndex (5,8,9),false,(224191/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 387, 25, 26, 43, 3, 35],⟨areaIndex (2,5,7),true,(223807/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 389],⟨areaIndex (2,4,5),true,(35159/50000)⟩⟩, .regular ⟨.polynomial 18,[420, 11, 401],⟨areaIndex (0,3,5),true,(382889/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[418, 9, 395],⟨areaIndex (0,4,5),true,(147107/500000)⟩⟩, .regular ⟨.polynomial 20,[403, 12, 32],⟨areaIndex (3,5,9),true,(19019/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(19019/50000)⟩, ⟨areaIndex (0,4,5),true,(147107/500000)⟩, ⟨areaIndex (0,3,5),true,(382889/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(35159/50000)⟩, ⟨areaIndex (2,5,7),true,(223807/1000000)⟩, ⟨areaIndex (5,8,9),false,(224191/500000)⟩,
   ⟨areaIndex (5,8,9),true,(6873/40000)⟩, ⟨areaIndex (4,8,9),false,(279943/500000)⟩, ⟨areaIndex (2,5,8),true,(179387/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(289633/500000)⟩, ⟨areaIndex (2,3,8),false,(257007/500000)⟩, ⟨areaIndex (0,5,8),true,(54107/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[401, 13, 392],⟨areaIndex (3,8,9),true,(314547/1000000)⟩⟩, .regular ⟨.polynomial 22,[429, 4, 21, 40, 392],⟨areaIndex (1,2,5),true,(22507/200000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 40, 426, 5, 393],⟨areaIndex (2,5,9),true,(22507/200000)⟩⟩, .regular ⟨.polynomial 24,[420, 6, 1, 40, 22],⟨areaIndex (1,2,4),true,(57517/500000)⟩⟩,
   .regular ⟨.polynomial 25,[41, 1, 415, 7, 23],⟨areaIndex (2,4,9),true,(57517/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 402, 6, 408, 23],⟨areaIndex (0,5,8),true,(27073/250000)⟩⟩,
   .regular ⟨.polynomial 5,[409, 402, 6, 403, 24],⟨areaIndex (5,8,9),true,(17183/100000)⟩⟩, .regular ⟨.polynomial 6,[410, 28, 6, 404, 12],⟨areaIndex (3,4,8),true,(12823/100000)⟩⟩,
   .regular ⟨.polynomial 7,[401, 3, 400, 11, 1, 417, 17],⟨areaIndex (5,7,9),true,(158949/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 24, 9, 418, 414, 13, 393],⟨areaIndex (2,3,7),true,(50973/500000)⟩⟩,
   .regular ⟨.polynomial 35,[419, 413, 38, 33, 34, 414, 29],⟨areaIndex (4,7,8),true,(100087/1000000)⟩⟩, .regular ⟨.polynomial 40,[420, 11, 26, 34, 6, 415, 30],⟨areaIndex (4,7,9),true,(1732/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(1732/15625)⟩, ⟨areaIndex (4,7,8),true,(100087/1000000)⟩, ⟨areaIndex (2,3,7),true,(50973/500000)⟩,
   ⟨areaIndex (5,7,9),true,(158949/1000000)⟩, ⟨areaIndex (3,4,8),true,(12823/100000)⟩, ⟨areaIndex (5,8,9),true,(17183/100000)⟩,
   ⟨areaIndex (0,5,8),true,(27073/250000)⟩, ⟨areaIndex (2,4,9),true,(57517/500000)⟩, ⟨areaIndex (1,2,4),true,(57517/500000)⟩,
   ⟨areaIndex (2,5,9),true,(22507/200000)⟩, ⟨areaIndex (1,2,5),true,(22507/200000)⟩, ⟨areaIndex (3,8,9),true,(314547/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 8,[15, 404, 9, 1, 7, 405, 396],⟨areaIndex (2,7,8),true,(25843/250000)⟩⟩, .regular ⟨.polynomial 43,[439, 405, 40, 28, 25, 26, 23],⟨areaIndex (0,7,9),true,(83059/500000)⟩⟩,
   .regular ⟨.polynomial 32,[434, 8, 411],⟨areaIndex (0,4,5),true,(73573/250000)⟩⟩, .regular ⟨.polynomial 39,[5, 19, 419],⟨areaIndex (2,3,5),true,(418753/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[425, 3, 5],⟨areaIndex (2,4,8),true,(296459/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 420, 414],⟨areaIndex (3,4,5),true,(31423/100000)⟩⟩,
   .regular ⟨.polynomial 11,[422, 31, 9],⟨areaIndex (3,5,9),true,(23781/62500)⟩⟩, .regular ⟨.polynomial 36,[416, 8, 412],⟨areaIndex (4,5,7),true,(286087/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (0,2,5),true,(73573/250000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,5),false,(68577/100000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(581247/1000000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (2,3,4),false,(14841/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(14841/50000)⟩, ⟨areaIndex (3,4,5),false,(581247/1000000)⟩, ⟨areaIndex (2,3,5),false,(68577/100000)⟩,
   ⟨areaIndex (0,2,5),true,(73573/250000)⟩, ⟨areaIndex (4,5,7),true,(286087/1000000)⟩, ⟨areaIndex (3,5,9),true,(23781/62500)⟩,
   ⟨areaIndex (3,4,5),true,(31423/100000)⟩, ⟨areaIndex (2,4,8),true,(296459/1000000)⟩, ⟨areaIndex (2,3,5),true,(418753/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73573/250000)⟩, ⟨areaIndex (0,7,9),true,(83059/500000)⟩, ⟨areaIndex (2,7,8),true,(25843/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 425, 11, 14, 3, 26, 18],⟨areaIndex (0,5,7),true,(12323/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[2, 422, 428, 17, 27, 10],⟨areaIndex (0,5,8),true,(108349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[3, 423, 429, 18, 7, 422],⟨areaIndex (5,8,9),true,(2149/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[411, 18, 15, 7, 23, 25, 441],⟨areaIndex (1,2,7),true,(49853/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49853/500000)⟩, ⟨areaIndex (5,8,9),true,(2149/12500)⟩, ⟨areaIndex (0,5,8),true,(108349/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(12323/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(73573/250000)⟩,
   ⟨areaIndex (0,3,5),true,(382889/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(73573/250000)⟩,
   ⟨areaIndex (0,5,7),true,(12323/62500)⟩, ⟨areaIndex (0,5,8),true,(108349/1000000)⟩, ⟨areaIndex (0,7,9),true,(83059/500000)⟩,
   ⟨areaIndex (1,2,7),true,(49853/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(14841/50000)⟩,
   ⟨areaIndex (2,3,5),false,(68577/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(35159/50000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(296459/1000000)⟩, ⟨areaIndex (3,4,5),true,(31423/100000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(23781/62500)⟩, ⟨areaIndex (3,8,9),true,(314547/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(286087/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,7,8),true,(100087/1000000)⟩, ⟨areaIndex (5,8,9),true,(2149/12500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmStage0
