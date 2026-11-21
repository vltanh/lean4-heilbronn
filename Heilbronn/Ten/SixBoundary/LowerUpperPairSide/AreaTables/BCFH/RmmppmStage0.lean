module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmStage0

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
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (87759157513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 2 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 0 2 3 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 1 3 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 0 1 3 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,3,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (4,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 3 2 4 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .affine (0,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .six 1 7 2 3 5 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 3 1 2 5 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 20],⟨areaIndex (0,7,8),false,(138871/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 33, 22],⟨areaIndex (0,1,8),false,(63199/125000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 37, 34],⟨areaIndex (2,3,8),false,(263413/500000)⟩⟩, .regular ⟨.polynomial 3,[41, 35, 38, 37, 8],⟨areaIndex (0,4,8),true,(25803/250000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 20, 43, 27, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 26, 37, 0, 11],⟨areaIndex (2,3,8),true,(231809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 25, 33, 27, 4],⟨areaIndex (3,8,9),true,(1283/12500)⟩⟩, .regular ⟨.polynomial 7,[42, 15, 3, 19, 6],⟨areaIndex (2,4,8),true,(127981/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 37, 19, 43, 23, 40, 9],⟨areaIndex (0,4,8),true,(13217/125000)⟩⟩, .regular ⟨.polynomial 9,[48, 29, 41, 34, 44, 31, 6],⟨areaIndex (0,1,7),true,(188179/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 23, 31, 47, 42, 36, 11],⟨areaIndex (0,1,8),true,(237743/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 23, 32, 47, 43, 36, 9],⟨areaIndex (2,3,7),true,(196083/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(196083/1000000)⟩, ⟨areaIndex (0,1,8),true,(237743/1000000)⟩, ⟨areaIndex (0,1,7),true,(188179/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13217/125000)⟩, ⟨areaIndex (2,4,8),true,(127981/1000000)⟩, ⟨areaIndex (3,8,9),true,(1283/12500)⟩,
   ⟨areaIndex (2,3,8),true,(231809/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,4,8),true,(25803/250000)⟩,
   ⟨areaIndex (2,3,8),false,(263413/500000)⟩, ⟨areaIndex (0,1,8),false,(63199/125000)⟩, ⟨areaIndex (0,7,8),false,(138871/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 44, 43, 6, 49, 22, 16],⟨areaIndex (3,5,8),true,(26869/250000)⟩⟩, .regular ⟨.polynomial 13,[52, 21, 31, 41, 47, 25, 17],⟨areaIndex (3,7,8),true,(96377/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 3, 46],⟨areaIndex (1,3,8),false,(546849/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 50, 7],⟨areaIndex (0,4,8),false,(118649/250000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 43, 9],⟨areaIndex (0,3,9),true,(902/3125)⟩⟩, .regular ⟨.polynomial 17,[39, 37, 3],⟨areaIndex (1,3,8),true,(282377/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 4, 25],⟨areaIndex (3,5,7),true,(296853/1000000)⟩⟩, .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [43, 4] ⟨areaIndex (1,2,3),true,(129859/1000000)⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (1,2,5),true,(129859/1000000)⟩⟩, .regular ⟨.polynomial 21,[32],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[39],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[38],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(129859/1000000)⟩, ⟨areaIndex (1,2,3),true,(129859/1000000)⟩, ⟨areaIndex (3,5,7),true,(296853/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(282377/1000000)⟩, ⟨areaIndex (0,3,9),true,(902/3125)⟩, ⟨areaIndex (0,4,8),false,(118649/250000)⟩,
   ⟨areaIndex (1,3,8),false,(546849/1000000)⟩, ⟨areaIndex (3,7,8),true,(96377/1000000)⟩, ⟨areaIndex (3,5,8),true,(26869/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[30, 6, 56, 13, 66, 29],⟨areaIndex (0,2,8),false,(504511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[31, 7, 57, 14, 64, 5],⟨areaIndex (2,3,8),true,(47413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[32, 8, 58, 15, 63, 5, 4],⟨areaIndex (2,5,8),false,(475359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[32, 1, 59, 62, 33, 7],⟨areaIndex (1,3,8),false,(31309/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[33, 2, 60, 63, 59, 43, 39],⟨areaIndex (4,5,8),true,(9699/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[33, 21, 20, 64, 12, 45, 38],⟨areaIndex (3,8,9),true,(121401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,4, false⟩,[5, 42, 58, 66, 34, 14],⟨areaIndex (0,4,7),false,(644049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 43, 59, 67, 14, 47, 1],⟨areaIndex (3,7,9),true,(134299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,4, false⟩,[1, 40, 60, 23, 1],⟨areaIndex (0,4,8),false,(458049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 41, 61, 24, 16, 42, 1],⟨areaIndex (3,8,9),true,(12803/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[12, 15, 48, 22, 39, 67],⟨areaIndex (0,3,7),false,(592243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 22, 48, 9, 77, 76, 75],⟨areaIndex (0,1,8),true,(17367/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(17367/62500)⟩, ⟨areaIndex (0,3,7),false,(592243/1000000)⟩, ⟨areaIndex (3,8,9),true,(12803/100000)⟩,
   ⟨areaIndex (0,4,8),false,(458049/1000000)⟩, ⟨areaIndex (3,7,9),true,(134299/1000000)⟩, ⟨areaIndex (0,4,7),false,(644049/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(121401/1000000)⟩, ⟨areaIndex (4,5,8),true,(9699/62500)⟩, ⟨areaIndex (1,3,8),false,(31309/62500)⟩,
   ⟨areaIndex (2,5,8),false,(475359/1000000)⟩, ⟨areaIndex (2,3,8),true,(47413/200000)⟩, ⟨areaIndex (0,2,8),false,(504511/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 23, 49, 10, 14],⟨areaIndex (2,3,8),false,(130131/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[15, 24, 50, 11, 37, 14],⟨areaIndex (4,5,8),false,(237053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[11, 45, 50, 52, 42, 69, 5],⟨areaIndex (0,4,7),false,(12161/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 46, 51, 53, 54, 31],⟨areaIndex (2,4,7),true,(160813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[13, 47, 52, 54, 40, 2],⟨areaIndex (4,5,7),false,(314693/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 48, 49, 12, 72, 2],⟨areaIndex (0,4,8),false,(207307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[1, 49, 50, 13, 57, 2],⟨areaIndex (2,4,8),true,(71099/500000)⟩⟩, .regular ⟨.polynomial 23,[55, 29],⟨areaIndex (0,2,3),true,(696227/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[76, 71, 10],⟨areaIndex (0,3,9),true,(31403/100000)⟩⟩, .regular ⟨.polynomial 25,[16, 53, 52],⟨areaIndex (4,5,7),true,(5331/15625)⟩⟩,
   .regular ⟨.polynomial 26,[61, 58, 3, 60, 19],⟨areaIndex (2,4,7),true,(32719/200000)⟩⟩, .regular ⟨.polynomial 5,[3, 29, 79, 27, 53],⟨areaIndex (2,3,8),true,(237781/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(237781/1000000)⟩, ⟨areaIndex (2,4,7),true,(32719/200000)⟩, ⟨areaIndex (4,5,7),true,(5331/15625)⟩,
   ⟨areaIndex (0,3,9),true,(31403/100000)⟩, ⟨areaIndex (0,2,3),true,(696227/1000000)⟩, ⟨areaIndex (2,4,8),true,(71099/500000)⟩,
   ⟨areaIndex (0,4,8),false,(207307/500000)⟩, ⟨areaIndex (4,5,7),false,(314693/500000)⟩, ⟨areaIndex (2,4,7),true,(160813/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(12161/20000)⟩, ⟨areaIndex (4,5,8),false,(237053/500000)⟩, ⟨areaIndex (2,3,8),false,(130131/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[38, 60, 84, 68, 47],⟨areaIndex (1,2,7),true,(1883/20000)⟩⟩, .regular ⟨.polynomial 28,[2, 81, 57, 5, 61, 83, 14],⟨areaIndex (2,4,8),true,(30181/200000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 79, 61, 85, 65, 82, 28],⟨areaIndex (0,4,8),true,(111909/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 71, 83, 2, 86, 73, 14],⟨areaIndex (0,1,7),true,(191061/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[67, 84, 83, 4, 89, 62, 56],⟨areaIndex (3,5,8),true,(54053/500000)⟩⟩, .regular ⟨.polynomial 13,[9, 61, 71, 81, 87, 65, 57],⟨areaIndex (3,7,8),true,(24153/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 74, 66],⟨areaIndex (1,2,8),true,(5603/20000)⟩⟩, .regular ⟨.polynomial 17,[77, 75, 1],⟨areaIndex (1,3,8),true,(70653/250000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 69, 3],⟨areaIndex (2,3,8),false,(259947/500000)⟩⟩, .regular ⟨.polynomial 31,[57, 10, 71],⟨areaIndex (4,5,7),false,(312491/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 66, 65],⟨areaIndex (4,5,8),false,(219491/500000)⟩⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 32] ⟨areaIndex (1,2,5),true,(37493/250000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(37493/250000)⟩, ⟨areaIndex (4,5,8),false,(219491/500000)⟩, ⟨areaIndex (4,5,7),false,(312491/500000)⟩,
   ⟨areaIndex (2,3,8),false,(259947/500000)⟩, ⟨areaIndex (1,3,8),true,(70653/250000)⟩, ⟨areaIndex (1,2,8),true,(5603/20000)⟩,
   ⟨areaIndex (3,7,8),true,(24153/250000)⟩, ⟨areaIndex (3,5,8),true,(54053/500000)⟩, ⟨areaIndex (0,1,7),true,(191061/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(111909/1000000)⟩, ⟨areaIndex (2,4,8),true,(30181/200000)⟩, ⟨areaIndex (1,2,7),true,(1883/20000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 32] ⟨areaIndex (1,2,3),true,(28593/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[67, 5, 93, 25, 103, 66],⟨areaIndex (0,2,8),false,(50427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,3, false⟩,[68, 6, 94, 26, 68],⟨areaIndex (0,3,8),false,(79277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[69, 7, 95, 27, 19, 2],⟨areaIndex (2,3,8),true,(239357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[70, 8, 96, 28, 101, 4, 42],⟨areaIndex (2,5,8),false,(1478/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[70, 1, 97, 100, 71, 4],⟨areaIndex (1,3,8),false,(124897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[70, 16, 15, 101, 21, 82, 75],⟨areaIndex (3,8,9),true,(26167/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 79, 95, 103, 22, 83, 0],⟨areaIndex (3,7,9),true,(140741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[29, 76, 96, 17, 23, 77, 0],⟨areaIndex (3,8,9),true,(16949/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[4, 76, 81, 83, 74, 102, 6],⟨areaIndex (0,3,7),false,(294707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[5, 77, 82, 84, 74, 101, 28],⟨areaIndex (0,4,7),false,(299061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 78, 83, 85, 86, 21],⟨areaIndex (2,4,7),true,(166137/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(166137/1000000)⟩, ⟨areaIndex (0,4,7),false,(299061/500000)⟩, ⟨areaIndex (0,3,7),false,(294707/500000)⟩,
   ⟨areaIndex (3,8,9),true,(16949/125000)⟩, ⟨areaIndex (3,7,9),true,(140741/1000000)⟩, ⟨areaIndex (3,8,9),true,(26167/200000)⟩,
   ⟨areaIndex (1,3,8),false,(124897/250000)⟩, ⟨areaIndex (2,5,8),false,(1478/3125)⟩, ⟨areaIndex (2,3,8),true,(239357/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(79277/250000)⟩, ⟨areaIndex (0,2,8),false,(50427/100000)⟩, ⟨areaIndex (1,2,3),true,(28593/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[7, 79, 84, 86, 72, 13],⟨areaIndex (4,5,7),false,(1553/2500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 80, 81, 44, 104, 2],⟨areaIndex (0,4,8),false,(405109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 81, 82, 45, 1],⟨areaIndex (4,5,8),false,(272/625)⟩⟩, .regular ⟨.polynomial 23,[87, 21],⟨areaIndex (0,2,3),true,(348231/500000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 103, 7],⟨areaIndex (0,3,9),true,(40199/125000)⟩⟩, .regular ⟨.polynomial 5,[1, 21, 109, 16, 83],⟨areaIndex (2,3,8),true,(29929/125000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 90, 114, 98, 77],⟨areaIndex (1,2,7),true,(19023/200000)⟩⟩, .regular ⟨.polynomial 28,[7, 111, 87, 3, 91, 113, 9],⟨areaIndex (2,4,8),true,(152067/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 100, 112, 1, 115, 102, 23],⟨areaIndex (0,1,7),true,(191507/1000000)⟩⟩, .regular ⟨.polynomial 12,[96, 113, 112, 3, 118, 91, 85],⟨areaIndex (3,5,8),true,(108281/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 90, 100, 110, 116, 94, 86],⟨areaIndex (3,7,8),true,(96637/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 103, 95],⟨areaIndex (1,2,8),true,(56223/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(56223/200000)⟩, ⟨areaIndex (3,7,8),true,(96637/1000000)⟩, ⟨areaIndex (3,5,8),true,(108281/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(191507/1000000)⟩, ⟨areaIndex (2,4,8),true,(152067/1000000)⟩, ⟨areaIndex (1,2,7),true,(19023/200000)⟩,
   ⟨areaIndex (2,3,8),true,(29929/125000)⟩, ⟨areaIndex (0,3,9),true,(40199/125000)⟩, ⟨areaIndex (0,2,3),true,(348231/500000)⟩,
   ⟨areaIndex (4,5,8),false,(272/625)⟩, ⟨areaIndex (0,4,8),false,(405109/1000000)⟩, ⟨areaIndex (4,5,7),false,(1553/2500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[106, 104, 1],⟨areaIndex (1,3,8),true,(282637/1000000)⟩⟩, .regular ⟨.polynomial 30,[63, 98, 3],⟨areaIndex (2,3,8),false,(519719/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 21] ⟨areaIndex (1,2,5),true,(37787/250000)⟩, .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 21] ⟨areaIndex (1,2,3),true,(14383/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[94, 3, 120, 52, 130, 93],⟨areaIndex (0,2,8),false,(100849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,3, false⟩,[95, 4, 121, 53, 95],⟨areaIndex (0,3,8),false,(317083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[96, 5, 122, 54, 14, 2],⟨areaIndex (2,3,8),true,(29943/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[97, 6, 123, 55, 128, 4, 69],⟨areaIndex (2,5,8),false,(472807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[97, 1, 124, 127, 98, 4],⟨areaIndex (1,3,8),false,(249749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 105, 121, 129, 16, 109, 24],⟨areaIndex (3,7,9),true,(28603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[23, 102, 122, 43, 17, 103, 0],⟨areaIndex (3,8,9),true,(1379/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[3, 102, 107, 109, 100, 128, 5],⟨areaIndex (0,3,7),false,(589309/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(589309/1000000)⟩, ⟨areaIndex (3,8,9),true,(1379/10000)⟩, ⟨areaIndex (3,7,9),true,(28603/200000)⟩,
   ⟨areaIndex (1,3,8),false,(249749/500000)⟩, ⟨areaIndex (2,5,8),false,(472807/1000000)⟩, ⟨areaIndex (2,3,8),true,(29943/125000)⟩,
   ⟨areaIndex (0,3,8),false,(317083/1000000)⟩, ⟨areaIndex (0,2,8),false,(100849/200000)⟩, ⟨areaIndex (1,2,3),true,(14383/100000)⟩,
   ⟨areaIndex (1,2,5),true,(37787/250000)⟩, ⟨areaIndex (2,3,8),false,(519719/1000000)⟩, ⟨areaIndex (1,3,8),true,(282637/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[4, 103, 108, 110, 100, 127, 22],⟨areaIndex (0,4,7),false,(1863/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 104, 109, 111, 112, 17],⟨areaIndex (2,4,7),true,(166419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 105, 110, 112, 98, 23],⟨areaIndex (4,5,7),false,(155093/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 106, 107, 70, 130, 2],⟨areaIndex (0,4,8),false,(201739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 107, 108, 71, 1],⟨areaIndex (4,5,8),false,(108593/250000)⟩⟩, .regular ⟨.polynomial 23,[113, 18],⟨areaIndex (0,2,3),true,(696487/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 129, 7],⟨areaIndex (0,3,9),true,(3239/10000)⟩⟩, .regular ⟨.polynomial 5,[1, 18, 135, 15, 109],⟨areaIndex (2,3,8),true,(3743/15625)⟩⟩,
   .regular ⟨.polynomial 27,[23, 116, 140, 124, 103],⟨areaIndex (1,2,7),true,(19053/200000)⟩⟩, .regular ⟨.polynomial 28,[7, 137, 113, 3, 117, 139, 9],⟨areaIndex (2,4,8),true,(152143/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 126, 138, 1, 141, 128, 20],⟨areaIndex (0,1,7),true,(191603/1000000)⟩⟩, .regular ⟨.polynomial 12,[122, 139, 138, 3, 144, 117, 111],⟨areaIndex (3,5,8),true,(108293/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(108293/1000000)⟩, ⟨areaIndex (0,1,7),true,(191603/1000000)⟩, ⟨areaIndex (2,4,8),true,(152143/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19053/200000)⟩, ⟨areaIndex (2,3,8),true,(3743/15625)⟩, ⟨areaIndex (0,3,9),true,(3239/10000)⟩,
   ⟨areaIndex (0,2,3),true,(696487/1000000)⟩, ⟨areaIndex (4,5,8),false,(108593/250000)⟩, ⟨areaIndex (0,4,8),false,(201739/500000)⟩,
   ⟨areaIndex (4,5,7),false,(155093/250000)⟩, ⟨areaIndex (2,4,7),true,(166419/1000000)⟩, ⟨areaIndex (0,4,7),false,(1863/3125)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[6, 116, 126, 136, 142, 120, 112],⟨areaIndex (3,7,8),true,(302/3125)⟩⟩, .regular ⟨.polynomial 34,[141, 137, 0],⟨areaIndex (0,3,7),true,(3533/12500)⟩⟩,
   .regular ⟨.polynomial 29,[5, 130, 122],⟨areaIndex (1,2,8),true,(56253/200000)⟩⟩, .regular ⟨.polynomial 17,[133, 131, 2],⟨areaIndex (1,3,8),true,(3533/12500)⟩⟩,
   .regular ⟨.polynomial 30,[90, 125, 4],⟨areaIndex (2,3,8),false,(519707/1000000)⟩⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 21] ⟨areaIndex (1,2,5),true,(15127/100000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 21] ⟨areaIndex (1,2,3),true,(35983/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[121, 3, 147, 79, 121],⟨areaIndex (0,1,8),false,(7843/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[122, 4, 148, 80, 158, 121],⟨areaIndex (0,2,8),false,(252121/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,3, false⟩,[123, 5, 149, 81, 123],⟨areaIndex (0,3,8),false,(7927/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[124, 6, 150, 82, 155, 4, 96],⟨areaIndex (2,5,8),false,(47279/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 131, 147, 155, 16, 135, 24],⟨areaIndex (3,7,9),true,(143867/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(143867/1000000)⟩, ⟨areaIndex (2,5,8),false,(47279/100000)⟩, ⟨areaIndex (0,3,8),false,(7927/25000)⟩,
   ⟨areaIndex (0,2,8),false,(252121/500000)⟩, ⟨areaIndex (0,1,8),false,(7843/15625)⟩, ⟨areaIndex (1,2,3),true,(35983/250000)⟩,
   ⟨areaIndex (1,2,5),true,(15127/100000)⟩, ⟨areaIndex (2,3,8),false,(519707/1000000)⟩, ⟨areaIndex (1,3,8),true,(3533/12500)⟩,
   ⟨areaIndex (1,2,8),true,(56253/200000)⟩, ⟨areaIndex (0,3,7),true,(3533/12500)⟩, ⟨areaIndex (3,7,8),true,(302/3125)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[23, 128, 148, 69, 17, 129, 0],⟨areaIndex (3,8,9),true,(17321/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[2, 128, 133, 135, 126, 154, 3],⟨areaIndex (0,3,7),false,(589297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[3, 129, 134, 136, 126, 153, 22],⟨areaIndex (0,4,7),false,(595829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 130, 135, 137, 138, 17],⟨areaIndex (2,4,7),true,(4161/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 131, 136, 138, 124, 23],⟨areaIndex (4,5,7),false,(3101/5000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 132, 133, 96, 156, 2],⟨areaIndex (0,4,8),false,(403193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 133, 134, 97, 1],⟨areaIndex (4,5,8),false,(2171/5000)⟩⟩, .regular ⟨.polynomial 23,[139, 18],⟨areaIndex (0,2,3),true,(69649/100000)⟩⟩,
   .regular ⟨.polynomial 35,[140, 19],⟨areaIndex (2,3,5),true,(69649/100000)⟩⟩, .regular ⟨.polynomial 24,[161, 156, 8],⟨areaIndex (0,3,9),true,(40571/125000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 18, 162, 15, 136],⟨areaIndex (2,3,8),true,(119783/500000)⟩⟩, .regular ⟨.polynomial 27,[24, 143, 167, 151, 130],⟨areaIndex (1,2,7),true,(95297/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(95297/1000000)⟩, ⟨areaIndex (2,3,8),true,(119783/500000)⟩, ⟨areaIndex (0,3,9),true,(40571/125000)⟩,
   ⟨areaIndex (2,3,5),true,(69649/100000)⟩, ⟨areaIndex (0,2,3),true,(69649/100000)⟩, ⟨areaIndex (4,5,8),false,(2171/5000)⟩,
   ⟨areaIndex (0,4,8),false,(403193/1000000)⟩, ⟨areaIndex (4,5,7),false,(3101/5000)⟩, ⟨areaIndex (2,4,7),true,(4161/25000)⟩,
   ⟨areaIndex (0,4,7),false,(595829/1000000)⟩, ⟨areaIndex (0,3,7),false,(589297/1000000)⟩, ⟨areaIndex (3,8,9),true,(17321/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[8, 164, 140, 4, 144, 166, 10],⟨areaIndex (2,4,8),true,(3043/20000)⟩⟩, .regular ⟨.polynomial 9,[5, 153, 165, 1, 168, 155, 20],⟨areaIndex (0,1,7),true,(95807/500000)⟩⟩,
   .regular ⟨.polynomial 12,[149, 166, 165, 3, 171, 144, 138],⟨areaIndex (3,5,8),true,(21659/200000)⟩⟩, .regular ⟨.polynomial 29,[3, 155, 147],⟨areaIndex (1,2,8),true,(281297/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[114, 149, 1],⟨areaIndex (2,3,8),false,(103941/200000)⟩⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [1, 18] ⟨areaIndex (1,2,5),true,(37823/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[144, 26, 170, 102, 175, 0, 116],⟨areaIndex (2,5,8),false,(118197/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[22, 151, 167, 175, 9, 155, 18],⟨areaIndex (3,7,9),true,(144113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[17, 148, 168, 89, 10, 149, 0],⟨areaIndex (3,8,9),true,(17343/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[2, 148, 153, 155, 145, 172, 15],⟨areaIndex (0,4,7),false,(148943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 149, 154, 156, 157, 9],⟨areaIndex (2,4,7),true,(83221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[4, 150, 155, 157, 143, 16],⟨areaIndex (4,5,7),false,(124033/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(124033/200000)⟩, ⟨areaIndex (2,4,7),true,(83221/500000)⟩, ⟨areaIndex (0,4,7),false,(148943/250000)⟩,
   ⟨areaIndex (3,8,9),true,(17343/125000)⟩, ⟨areaIndex (3,7,9),true,(144113/1000000)⟩, ⟨areaIndex (2,5,8),false,(118197/250000)⟩,
   ⟨areaIndex (1,2,5),true,(37823/250000)⟩, ⟨areaIndex (2,3,8),false,(103941/200000)⟩, ⟨areaIndex (1,2,8),true,(281297/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(21659/200000)⟩, ⟨areaIndex (0,1,7),true,(95807/500000)⟩, ⟨areaIndex (2,4,8),true,(3043/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 151, 152, 115, 175, 2],⟨areaIndex (0,4,8),false,(201571/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 152, 153, 116, 1],⟨areaIndex (4,5,8),false,(86833/200000)⟩⟩,
   .regular ⟨.polynomial 24,[178, 173, 5],⟨areaIndex (0,3,9),true,(40593/125000)⟩⟩, .regular ⟨.polynomial 27,[13, 159, 183, 167, 146],⟨areaIndex (1,2,7),true,(95301/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 168, 180, 0, 183, 170, 11],⟨areaIndex (0,1,7),true,(38323/200000)⟩⟩, .regular ⟨.polynomial 36,[20, 169, 14, 1, 162, 171, 12],⟨areaIndex (1,5,7),true,(9721/50000)⟩⟩,
   .regular ⟨.polynomial 11,[191, 162, 38, 186, 182, 2, 34],⟨areaIndex (2,3,7),true,(39721/200000)⟩⟩, .regular ⟨.polynomial 29,[3, 171, 163],⟨areaIndex (1,2,8),true,(281301/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [0, 13] ⟨areaIndex (1,2,5),true,(30259/200000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[36, 165, 181, 189, 6, 169, 12],⟨areaIndex (3,7,9),true,(72089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[12, 162, 182, 103, 7, 163, 0],⟨areaIndex (3,8,9),true,(34697/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[16, 162, 167, 169, 159, 186, 10],⟨areaIndex (0,4,7),false,(297881/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(297881/500000)⟩, ⟨areaIndex (3,8,9),true,(34697/250000)⟩, ⟨areaIndex (3,7,9),true,(72089/500000)⟩,
   ⟨areaIndex (1,2,5),true,(30259/200000)⟩, ⟨areaIndex (1,2,8),true,(281301/1000000)⟩, ⟨areaIndex (2,3,7),true,(39721/200000)⟩,
   ⟨areaIndex (1,5,7),true,(9721/50000)⟩, ⟨areaIndex (0,1,7),true,(38323/200000)⟩, ⟨areaIndex (1,2,7),true,(95301/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(40593/125000)⟩, ⟨areaIndex (4,5,8),false,(86833/200000)⟩, ⟨areaIndex (0,4,8),false,(201571/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[17, 163, 168, 170, 156, 10],⟨areaIndex (4,5,7),false,(310079/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 164, 165, 128, 188, 1],⟨areaIndex (0,4,8),false,(403133/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[190, 185, 3],⟨areaIndex (0,3,9),true,(81197/250000)⟩⟩, .regular ⟨.polynomial 37,[6, 191, 172, 200, 7, 192, 164],⟨areaIndex (1,5,8),true,(260181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[43, 172, 188, 196, 1, 176, 5],⟨areaIndex (3,7,9),true,(72097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[5, 169, 189, 110, 2, 170, 0],⟨areaIndex (3,8,9),true,(138799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[23, 169, 174, 176, 166, 193, 4],⟨areaIndex (0,4,7),false,(7447/12500)⟩⟩, .regular ⟨.polynomial 24,[195, 190, 1],⟨areaIndex (0,3,9),true,(324799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[47, 176, 192, 200, 0, 180, 2],⟨areaIndex (3,7,9),true,(72099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 173, 193, 114, 1, 174, 0],⟨areaIndex (3,8,9),true,(138801/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[198, 193, 0],⟨areaIndex (0,3,9),true,(324801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[50, 179, 195, 203, 0, 183, 1],⟨areaIndex (3,7,9),true,(144199/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(144199/1000000)⟩, ⟨areaIndex (0,3,9),true,(324801/1000000)⟩, ⟨areaIndex (3,8,9),true,(138801/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(72099/500000)⟩, ⟨areaIndex (0,3,9),true,(324799/1000000)⟩, ⟨areaIndex (0,4,7),false,(7447/12500)⟩,
   ⟨areaIndex (3,8,9),true,(138799/1000000)⟩, ⟨areaIndex (3,7,9),true,(72097/500000)⟩, ⟨areaIndex (1,5,8),true,(260181/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(81197/250000)⟩, ⟨areaIndex (0,4,8),false,(403133/1000000)⟩, ⟨areaIndex (4,5,7),false,(310079/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[5, 176, 196, 117, 1, 177, 0],⟨areaIndex (3,8,9),true,(69401/500000)⟩⟩, .regular ⟨.polynomial 24,[201, 196, 0],⟨areaIndex (0,3,9),true,(162401/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(162401/500000)⟩, ⟨areaIndex (3,8,9),true,(69401/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(38323/200000)⟩,
   ⟨areaIndex (0,2,3),true,(69649/100000)⟩, ⟨areaIndex (0,3,7),true,(3533/12500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(162401/500000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(95301/1000000)⟩, ⟨areaIndex (1,2,8),true,(281301/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(9721/50000)⟩, ⟨areaIndex (1,5,8),true,(260181/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,7),true,(39721/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(83221/500000)⟩,
   ⟨areaIndex (2,4,8),true,(3043/20000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(5331/15625)⟩,
   ⟨areaIndex (4,5,8),true,(9699/62500)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmStage0
