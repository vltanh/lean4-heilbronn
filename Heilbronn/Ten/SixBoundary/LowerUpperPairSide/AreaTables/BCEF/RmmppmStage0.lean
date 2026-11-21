module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(43882325211/50000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898855084049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (43882325211/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 2 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 5 0 1 3 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 0 1 3 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 5 0 2 3 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 1 3 4

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,1,3,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (2,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,5) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 3 1 4 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 7 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 8 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 1 3 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 4 3 5 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 7 0 1 3 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,4,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (1,2,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 4 0 1 3 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 0 3 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 1 3 5 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,2,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,2,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,4,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 7 0 2 3 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 7 0 1 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,1,3,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (2,3,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms67 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,4,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 36, 25],⟨areaIndex (0,1,8),false,(505647/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 25, 43, 29, 2],⟨areaIndex (0,1,4),true,(139237/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 22, 43, 31, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 28, 39, 0, 10],⟨areaIndex (2,3,8),true,(115897/500000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 17, 42, 32, 5],⟨areaIndex (0,3,4),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 30, 41, 33, 12],⟨areaIndex (3,4,8),true,(57491/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 31, 42, 33, 13],⟨areaIndex (3,5,8),true,(1611/15625)⟩⟩, .regular ⟨.polynomial 7,[40, 43, 24, 50, 37, 2, 13],⟨areaIndex (1,4,8),true,(8821/62500)⟩⟩,
   .regular ⟨.polynomial 8,[51, 23, 33, 48, 44, 40, 8],⟨areaIndex (0,1,8),true,(7417/31250)⟩⟩, .regular ⟨.polynomial 9,[52, 23, 34, 48, 45, 40, 8],⟨areaIndex (2,3,7),true,(196061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 45, 47, 29, 49, 23, 16],⟨areaIndex (4,5,7),true,(116507/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 20, 6, 34, 9, 22, 13],⟨areaIndex (0,7,8),true,(50101/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(50101/500000)⟩, ⟨areaIndex (4,5,7),true,(116507/1000000)⟩, ⟨areaIndex (2,3,7),true,(196061/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(7417/31250)⟩, ⟨areaIndex (1,4,8),true,(8821/62500)⟩, ⟨areaIndex (3,5,8),true,(1611/15625)⟩,
   ⟨areaIndex (3,4,8),true,(57491/500000)⟩, ⟨areaIndex (0,3,4),true,(26073/200000)⟩, ⟨areaIndex (2,3,8),true,(115897/500000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,1,4),true,(139237/1000000)⟩, ⟨areaIndex (0,1,8),false,(505647/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[19, 3, 48],⟨areaIndex (1,3,8),false,(547303/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 1, 27],⟨areaIndex (0,2,8),true,(143101/500000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 2, 25],⟨areaIndex (0,3,7),true,(143101/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 32, 9],⟨areaIndex (2,3,4),true,(13743/31250)⟩⟩,
   .regular ⟨.polynomial 16,[34, 32, 5],⟨areaIndex (2,4,5),true,(302507/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 28, 25],⟨areaIndex (3,5,7),true,(18069/62500)⟩⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [48, 5] ⟨areaIndex (1,2,3),true,(25947/200000)⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (1,2,5),true,(25947/200000)⟩⟩,
   .regular ⟨.polynomial 20,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[42],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(17507/31250)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(697493/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(697493/1000000)⟩, ⟨areaIndex (2,4,5),false,(17507/31250)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(25947/200000)⟩, ⟨areaIndex (1,2,3),true,(25947/200000)⟩,
   ⟨areaIndex (3,5,7),true,(18069/62500)⟩, ⟨areaIndex (2,4,5),true,(302507/1000000)⟩, ⟨areaIndex (2,3,4),true,(13743/31250)⟩,
   ⟨areaIndex (0,3,7),true,(143101/500000)⟩, ⟨areaIndex (0,2,8),true,(143101/500000)⟩, ⟨areaIndex (1,3,8),false,(547303/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[31, 49, 60, 15, 66, 25],⟨areaIndex (1,5,8),false,(270457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[32, 50, 61, 16, 66, 6],⟨areaIndex (2,3,8),true,(117183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[33, 51, 62, 17, 66, 6, 5],⟨areaIndex (2,5,8),false,(479247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[33, 17, 12, 66, 62, 10, 40],⟨areaIndex (4,5,7),true,(39927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[34, 2, 64, 14, 35, 9],⟨areaIndex (1,3,8),false,(493969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[0, 40, 52, 55, 57, 21],⟨areaIndex (1,4,7),true,(157231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 24, 47, 4, 6],⟨areaIndex (2,3,8),false,(489511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 24, 46, 5, 75, 74, 73],⟨areaIndex (0,1,8),true,(17367/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[9, 4, 48, 50, 38, 27, 70],⟨areaIndex (0,3,7),false,(563347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 5, 49, 51, 9, 11],⟨areaIndex (3,4,7),false,(129179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 42, 48, 50, 3, 27],⟨areaIndex (3,7,8),false,(1747/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 44, 46, 29, 63, 5],⟨areaIndex (1,4,8),true,(31979/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(31979/200000)⟩, ⟨areaIndex (3,7,8),false,(1747/6250)⟩, ⟨areaIndex (3,4,7),false,(129179/250000)⟩,
   ⟨areaIndex (0,3,7),false,(563347/1000000)⟩, ⟨areaIndex (0,1,8),true,(17367/62500)⟩, ⟨areaIndex (2,3,8),false,(489511/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(157231/1000000)⟩, ⟨areaIndex (1,3,8),false,(493969/1000000)⟩, ⟨areaIndex (4,5,7),true,(39927/250000)⟩,
   ⟨areaIndex (2,5,8),false,(479247/1000000)⟩, ⟨areaIndex (2,3,8),true,(117183/500000)⟩, ⟨areaIndex (1,5,8),false,(270457/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[24, 59],⟨areaIndex (0,1,3),true,(175013/250000)⟩⟩, .regular ⟨.polynomial 23,[11, 54, 31],⟨areaIndex (2,3,4),true,(110587/250000)⟩⟩,
   .regular ⟨.polynomial 24,[56, 54, 10],⟨areaIndex (2,4,5),true,(86427/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 63, 81, 67, 40],⟨areaIndex (0,1,4),true,(139883/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[68, 63, 66, 4, 11],⟨areaIndex (1,4,7),true,(160763/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 54, 79, 69, 42],⟨areaIndex (0,3,4),true,(130933/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 67, 78, 70, 49],⟨areaIndex (3,4,8),true,(57581/500000)⟩⟩, .regular ⟨.polynomial 26,[83, 56, 78, 64, 20],⟨areaIndex (0,3,5),true,(26129/200000)⟩⟩,
   .regular ⟨.polynomial 27,[70, 58, 67, 34, 9],⟨areaIndex (1,2,7),true,(48087/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 81, 54, 8, 68, 3, 12],⟨areaIndex (1,4,8),true,(81861/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 80, 59, 85, 7, 31, 25],⟨areaIndex (0,4,7),true,(163979/1000000)⟩⟩, .regular ⟨.polynomial 30,[60, 15, 82, 72, 3, 1, 22],⟨areaIndex (0,3,4),true,(67643/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(67643/500000)⟩, ⟨areaIndex (0,4,7),true,(163979/1000000)⟩, ⟨areaIndex (1,4,8),true,(81861/500000)⟩,
   ⟨areaIndex (1,2,7),true,(48087/500000)⟩, ⟨areaIndex (0,3,5),true,(26129/200000)⟩, ⟨areaIndex (3,4,8),true,(57581/500000)⟩,
   ⟨areaIndex (0,3,4),true,(130933/1000000)⟩, ⟨areaIndex (1,4,7),true,(160763/1000000)⟩, ⟨areaIndex (0,1,4),true,(139883/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(86427/250000)⟩, ⟨areaIndex (2,3,4),true,(110587/250000)⟩, ⟨areaIndex (0,1,3),true,(175013/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[74, 65, 71, 10, 73, 66, 51],⟨areaIndex (3,7,8),true,(97569/1000000)⟩⟩, .regular ⟨.polynomial 32,[31, 66, 0, 10, 42, 67, 25],⟨areaIndex (5,7,8),true,(50327/500000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 66, 6, 5, 92, 40, 51],⟨areaIndex (0,2,7),true,(48427/500000)⟩⟩, .regular ⟨.polynomial 9,[14, 65, 76, 0, 87, 6, 50],⟨areaIndex (2,3,7),true,(39977/200000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 61, 4, 75, 12, 3, 54],⟨areaIndex (0,7,8),true,(817/8000)⟩⟩, .regular ⟨.polynomial 34,[2, 6, 71],⟨areaIndex (0,2,4),true,(353833/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 1, 68],⟨areaIndex (0,2,8),true,(291979/1000000)⟩⟩, .regular ⟨.polynomial 14,[91, 2, 6],⟨areaIndex (0,3,7),true,(146347/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 15, 74],⟨areaIndex (1,2,4),true,(349937/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 80, 71],⟨areaIndex (1,2,8),true,(141087/500000)⟩⟩,
   .regular ⟨.polynomial 37,[84, 81, 9],⟨areaIndex (1,3,8),true,(283569/1000000)⟩⟩, .regular ⟨.polynomial 15,[33, 76, 16],⟨areaIndex (2,3,4),true,(13829/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(13829/31250)⟩, ⟨areaIndex (1,3,8),true,(283569/1000000)⟩, ⟨areaIndex (1,2,8),true,(141087/500000)⟩,
   ⟨areaIndex (1,2,4),true,(349937/1000000)⟩, ⟨areaIndex (0,3,7),true,(146347/500000)⟩, ⟨areaIndex (0,2,8),true,(291979/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(353833/1000000)⟩, ⟨areaIndex (0,7,8),true,(817/8000)⟩, ⟨areaIndex (2,3,7),true,(39977/200000)⟩,
   ⟨areaIndex (0,2,7),true,(48427/500000)⟩, ⟨areaIndex (5,7,8),true,(50327/500000)⟩, ⟨areaIndex (3,7,8),true,(97569/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[17, 11, 69],⟨areaIndex (3,4,7),true,(305731/1000000)⟩⟩, .support 39 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 38] ⟨areaIndex (1,2,5),true,(158301/1000000)⟩,
   .support 40 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [1, 29] ⟨areaIndex (0,3,4),true,(13737/100000)⟩, .support 18 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 34] ⟨areaIndex (1,2,3),true,(72961/500000)⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(17421/31250)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (2,3,4),false,(163573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[73, 7, 102, 34, 73],⟨areaIndex (0,1,8),false,(250539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[74, 8, 103, 35, 108, 3],⟨areaIndex (2,3,8),true,(47939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[75, 9, 104, 36, 108, 6, 47],⟨areaIndex (2,5,8),false,(235507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[76, 10, 105, 37, 6, 97],⟨areaIndex (3,4,8),true,(29481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[77, 11, 106, 38, 26, 97],⟨areaIndex (3,5,8),true,(115751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[77, 19, 15, 20, 106, 32, 84],⟨areaIndex (4,5,7),true,(175289/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(175289/1000000)⟩, ⟨areaIndex (3,5,8),true,(115751/1000000)⟩, ⟨areaIndex (3,4,8),true,(29481/250000)⟩,
   ⟨areaIndex (2,5,8),false,(235507/500000)⟩, ⟨areaIndex (2,3,8),true,(47939/200000)⟩, ⟨areaIndex (0,1,8),false,(250539/500000)⟩,
   ⟨areaIndex (2,3,4),false,(163573/250000)⟩, ⟨areaIndex (2,4,5),false,(17421/31250)⟩, ⟨areaIndex (1,2,3),true,(72961/500000)⟩,
   ⟨areaIndex (0,3,4),true,(13737/100000)⟩, ⟨areaIndex (1,2,5),true,(158301/1000000)⟩, ⟨areaIndex (3,4,7),true,(305731/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[78, 4, 108, 17, 79, 8],⟨areaIndex (1,3,8),false,(243327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[75, 3, 27, 14, 115, 29, 108],⟨areaIndex (0,5,8),true,(99891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 25, 97, 100, 116, 30, 0],⟨areaIndex (0,5,7),true,(10151/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[2, 26, 98, 101, 103, 29],⟨areaIndex (1,4,7),true,(163911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 6, 93, 8, 10],⟨areaIndex (2,3,8),false,(55421/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 5, 93, 95, 11, 55],⟨areaIndex (3,4,7),false,(487037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[9, 28, 92, 94, 1, 7],⟨areaIndex (3,7,8),false,(245431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 88, 30, 9, 35, 114, 4],⟨areaIndex (0,5,8),true,(12781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 89, 31, 10, 108, 4],⟨areaIndex (1,4,8),true,(86103/500000)⟩⟩, .regular ⟨.polynomial 22,[28, 104],⟨areaIndex (0,1,3),true,(28079/40000)⟩⟩,
   .regular ⟨.polynomial 41,[96, 33],⟨areaIndex (0,2,3),true,(697419/1000000)⟩⟩, .regular ⟨.polynomial 42,[106, 33],⟨areaIndex (1,3,5),true,(87563/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(87563/125000)⟩, ⟨areaIndex (0,2,3),true,(697419/1000000)⟩, ⟨areaIndex (0,1,3),true,(28079/40000)⟩,
   ⟨areaIndex (1,4,8),true,(86103/500000)⟩, ⟨areaIndex (0,5,8),true,(12781/125000)⟩, ⟨areaIndex (3,7,8),false,(245431/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(487037/1000000)⟩, ⟨areaIndex (2,3,8),false,(55421/125000)⟩, ⟨areaIndex (1,4,7),true,(163911/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(10151/100000)⟩, ⟨areaIndex (0,5,8),true,(99891/1000000)⟩, ⟨areaIndex (1,3,8),false,(243327/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 43,[98, 35],⟨areaIndex (2,3,5),true,(697419/1000000)⟩⟩, .regular ⟨.polynomial 44,[40, 9, 103],⟨areaIndex (1,2,4),true,(70617/200000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 103, 16],⟨areaIndex (2,3,4),true,(450619/1000000)⟩⟩, .regular ⟨.polynomial 24,[105, 103, 15],⟨areaIndex (2,4,5),true,(361289/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 39, 38],⟨areaIndex (3,5,7),true,(156987/500000)⟩⟩, .regular ⟨.polynomial 25,[117, 112, 115, 8, 16],⟨areaIndex (1,4,7),true,(41383/250000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 31, 126, 26, 97],⟨areaIndex (2,3,8),true,(240799/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 104, 47, 119, 92],⟨areaIndex (0,3,4),true,(78749/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 33, 128, 120, 99],⟨areaIndex (3,4,8),true,(124427/1000000)⟩⟩, .regular ⟨.polynomial 6,[49, 34, 129, 9, 100],⟨areaIndex (3,5,8),true,(2911/25000)⟩⟩,
   .regular ⟨.polynomial 46,[122, 103, 4, 1, 16],⟨areaIndex (1,4,8),true,(174809/1000000)⟩⟩, .regular ⟨.polynomial 26,[135, 108, 130, 10, 30],⟨areaIndex (0,3,5),true,(131861/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(131861/1000000)⟩, ⟨areaIndex (1,4,8),true,(174809/1000000)⟩, ⟨areaIndex (3,5,8),true,(2911/25000)⟩,
   ⟨areaIndex (3,4,8),true,(124427/1000000)⟩, ⟨areaIndex (0,3,4),true,(78749/500000)⟩, ⟨areaIndex (2,3,8),true,(240799/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(41383/250000)⟩, ⟨areaIndex (3,5,7),true,(156987/500000)⟩, ⟨areaIndex (2,4,5),true,(361289/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(450619/1000000)⟩, ⟨areaIndex (1,2,4),true,(70617/200000)⟩, ⟨areaIndex (2,3,5),true,(697419/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[122, 110, 119, 44, 17],⟨areaIndex (1,2,7),true,(110981/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 22, 110, 46, 9, 41, 76],⟨areaIndex (0,4,7),true,(176953/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 115, 39, 44, 134, 12, 32],⟨areaIndex (0,1,8),true,(60663/200000)⟩⟩, .regular ⟨.polynomial 48,[43, 116, 50, 45, 135, 117, 33],⟨areaIndex (0,7,8),true,(53793/500000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 117, 6, 14, 41, 12, 34],⟨areaIndex (1,5,8),true,(159493/500000)⟩⟩, .regular ⟨.polynomial 31,[127, 118, 124, 14, 42, 119, 104],⟨areaIndex (3,7,8),true,(24777/250000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 119, 0, 14, 8, 120, 36],⟨areaIndex (5,7,8),true,(1811/15625)⟩⟩, .regular ⟨.polynomial 33,[21, 119, 7, 6, 145, 51, 104],⟨areaIndex (0,2,7),true,(24871/250000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 118, 45, 0, 140, 7, 37],⟨areaIndex (2,3,7),true,(12949/62500)⟩⟩, .regular ⟨.polynomial 12,[112, 6, 141],⟨areaIndex (1,3,8),false,(120333/250000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 8, 124],⟨areaIndex (0,2,4),true,(369437/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 7, 121],⟨areaIndex (0,2,8),true,(30007/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(30007/100000)⟩, ⟨areaIndex (0,2,4),true,(369437/1000000)⟩, ⟨areaIndex (1,3,8),false,(120333/250000)⟩,
   ⟨areaIndex (2,3,7),true,(12949/62500)⟩, ⟨areaIndex (0,2,7),true,(24871/250000)⟩, ⟨areaIndex (5,7,8),true,(1811/15625)⟩,
   ⟨areaIndex (3,7,8),true,(24777/250000)⟩, ⟨areaIndex (1,5,8),true,(159493/500000)⟩, ⟨areaIndex (0,7,8),true,(53793/500000)⟩,
   ⟨areaIndex (0,1,8),true,(60663/200000)⟩, ⟨areaIndex (0,4,7),true,(176953/1000000)⟩, ⟨areaIndex (1,2,7),true,(110981/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[144, 8, 6],⟨areaIndex (0,3,7),true,(149847/500000)⟩⟩, .regular ⟨.polynomial 35,[12, 19, 127],⟨areaIndex (1,2,4),true,(369513/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 133, 124],⟨areaIndex (1,2,8),true,(296981/1000000)⟩⟩, .regular ⟨.polynomial 50,[52, 10, 17],⟨areaIndex (1,3,5),true,(143799/200000)⟩⟩,
   .regular ⟨.polynomial 37,[138, 135, 10],⟨areaIndex (1,3,8),true,(71277/250000)⟩⟩, .regular ⟨.polynomial 15,[22, 130, 20],⟨areaIndex (2,3,4),true,(229113/500000)⟩⟩,
   .support 39 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 49] ⟨areaIndex (1,2,5),true,(168151/1000000)⟩, .support 18 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 9] ⟨areaIndex (1,2,3),true,(2457/15625)⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (3,4,5),false,(302581/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(270887/500000)⟩⟩,
   .regular ⟨.polynomial 21,[30],⟨areaIndex (2,3,4),false,(638711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[126, 6, 155, 20, 126],⟨areaIndex (0,1,8),false,(499539/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(499539/1000000)⟩, ⟨areaIndex (2,3,4),false,(638711/1000000)⟩, ⟨areaIndex (2,4,5),false,(270887/500000)⟩,
   ⟨areaIndex (3,4,5),false,(302581/1000000)⟩, ⟨areaIndex (1,2,3),true,(2457/15625)⟩, ⟨areaIndex (1,2,5),true,(168151/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(229113/500000)⟩, ⟨areaIndex (1,3,8),true,(71277/250000)⟩, ⟨areaIndex (1,3,5),true,(143799/200000)⟩,
   ⟨areaIndex (1,2,8),true,(296981/1000000)⟩, ⟨areaIndex (1,2,4),true,(369513/1000000)⟩, ⟨areaIndex (0,3,7),true,(149847/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[127, 7, 156, 21, 164, 126],⟨areaIndex (0,2,8),false,(125439/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[128, 8, 157, 22, 38, 5],⟨areaIndex (2,3,8),true,(121611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[129, 9, 158, 23, 162, 7, 101],⟨areaIndex (2,5,8),false,(468217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[130, 10, 159, 24, 31, 151],⟨areaIndex (3,4,8),true,(124703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[131, 11, 160, 25, 28, 12],⟨areaIndex (3,5,8),true,(7439/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[131, 20, 16, 21, 160, 37, 138],⟨areaIndex (4,5,7),true,(45613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[132, 4, 162, 18, 133, 10],⟨areaIndex (1,3,8),false,(238791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[0, 25, 150, 153, 169, 31, 47],⟨areaIndex (0,5,7),true,(3199/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[1, 26, 151, 154, 156, 33],⟨areaIndex (1,4,7),true,(5287/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 5, 146, 7, 10],⟨areaIndex (2,3,8),false,(26313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 4, 146, 148, 11, 13],⟨areaIndex (3,4,7),false,(117843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[8, 28, 145, 147, 1, 6],⟨areaIndex (3,7,8),false,(230121/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(230121/1000000)⟩, ⟨areaIndex (3,4,7),false,(117843/250000)⟩, ⟨areaIndex (2,3,8),false,(26313/62500)⟩,
   ⟨areaIndex (1,4,7),true,(5287/31250)⟩, ⟨areaIndex (0,5,7),true,(3199/31250)⟩, ⟨areaIndex (1,3,8),false,(238791/500000)⟩,
   ⟨areaIndex (4,5,7),true,(45613/250000)⟩, ⟨areaIndex (3,5,8),true,(7439/62500)⟩, ⟨areaIndex (3,4,8),true,(124703/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(468217/1000000)⟩, ⟨areaIndex (2,3,8),true,(121611/500000)⟩, ⟨areaIndex (0,2,8),false,(125439/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 141, 30, 8, 36, 167, 4],⟨areaIndex (0,5,8),true,(20629/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 142, 31, 9, 161, 4],⟨areaIndex (1,4,8),true,(181681/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[34, 157],⟨areaIndex (0,1,3),true,(176859/250000)⟩⟩, .regular ⟨.polynomial 41,[149, 33],⟨areaIndex (0,2,3),true,(349479/500000)⟩⟩,
   .regular ⟨.polynomial 43,[150, 34],⟨areaIndex (2,3,5),true,(349479/500000)⟩⟩, .regular ⟨.polynomial 44,[40, 8, 155],⟨areaIndex (1,2,4),true,(74633/200000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 37, 13],⟨areaIndex (1,3,5),true,(361559/500000)⟩⟩, .regular ⟨.polynomial 23,[17, 156, 15],⟨areaIndex (2,3,4),true,(18437/40000)⟩⟩,
   .regular ⟨.polynomial 24,[158, 156, 14],⟨areaIndex (2,4,5),true,(92113/250000)⟩⟩, .regular ⟨.polynomial 45,[16, 39, 38],⟨areaIndex (3,5,7),true,(83509/250000)⟩⟩,
   .regular ⟨.polynomial 25,[170, 165, 168, 8, 15],⟨areaIndex (1,4,7),true,(85261/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 30, 179, 27, 150],⟨areaIndex (2,3,8),true,(121861/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(121861/500000)⟩, ⟨areaIndex (1,4,7),true,(85261/500000)⟩, ⟨areaIndex (3,5,7),true,(83509/250000)⟩,
   ⟨areaIndex (2,4,5),true,(92113/250000)⟩, ⟨areaIndex (2,3,4),true,(18437/40000)⟩, ⟨areaIndex (1,3,5),true,(361559/500000)⟩,
   ⟨areaIndex (1,2,4),true,(74633/200000)⟩, ⟨areaIndex (2,3,5),true,(349479/500000)⟩, ⟨areaIndex (0,2,3),true,(349479/500000)⟩,
   ⟨areaIndex (0,1,3),true,(176859/250000)⟩, ⟨areaIndex (1,4,8),true,(181681/1000000)⟩, ⟨areaIndex (0,5,8),true,(20629/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[9, 157, 48, 172, 145],⟨areaIndex (0,3,4),true,(9929/62500)⟩⟩, .regular ⟨.polynomial 5,[0, 32, 181, 173, 152],⟨areaIndex (3,4,8),true,(125147/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 33, 182, 7, 153],⟨areaIndex (3,5,8),true,(119461/1000000)⟩⟩, .regular ⟨.polynomial 46,[175, 156, 4, 1, 16],⟨areaIndex (1,4,8),true,(45549/250000)⟩⟩,
   .regular ⟨.polynomial 26,[188, 161, 183, 11, 30],⟨areaIndex (0,3,5),true,(67973/500000)⟩⟩, .regular ⟨.polynomial 27,[175, 163, 172, 44, 17],⟨areaIndex (1,2,7),true,(60657/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 22, 163, 46, 9, 41, 129],⟨areaIndex (0,4,7),true,(183967/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 168, 38, 44, 187, 13, 32],⟨areaIndex (0,1,8),true,(322251/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 169, 50, 45, 188, 170, 33],⟨areaIndex (0,7,8),true,(114503/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 170, 6, 15, 40, 12, 34],⟨areaIndex (1,5,8),true,(169777/500000)⟩⟩,
   .regular ⟨.polynomial 31,[180, 171, 177, 14, 41, 172, 157],⟨areaIndex (3,7,8),true,(100527/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 172, 0, 14, 8, 173, 36],⟨areaIndex (5,7,8),true,(62011/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(62011/500000)⟩, ⟨areaIndex (3,7,8),true,(100527/1000000)⟩, ⟨areaIndex (1,5,8),true,(169777/500000)⟩,
   ⟨areaIndex (0,7,8),true,(114503/1000000)⟩, ⟨areaIndex (0,1,8),true,(322251/1000000)⟩, ⟨areaIndex (0,4,7),true,(183967/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(60657/500000)⟩, ⟨areaIndex (0,3,5),true,(67973/500000)⟩, ⟨areaIndex (1,4,8),true,(45549/250000)⟩,
   ⟨areaIndex (3,5,8),true,(119461/1000000)⟩, ⟨areaIndex (3,4,8),true,(125147/1000000)⟩, ⟨areaIndex (0,3,4),true,(9929/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[21, 172, 7, 6, 198, 51, 157],⟨areaIndex (0,2,7),true,(102559/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 171, 44, 0, 193, 7, 37],⟨areaIndex (2,3,7),true,(26603/125000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 37, 47],⟨areaIndex (0,1,2),true,(29369/250000)⟩⟩, .regular ⟨.polynomial 12,[166, 7, 195],⟨areaIndex (1,3,8),false,(115599/250000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 9, 178],⟨areaIndex (0,2,4),true,(189763/500000)⟩⟩, .regular ⟨.polynomial 14,[197, 8, 6],⟨areaIndex (0,3,7),true,(30803/100000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 19, 180],⟨areaIndex (1,2,4),true,(96209/250000)⟩⟩, .regular ⟨.polynomial 36,[13, 186, 177],⟨areaIndex (1,2,8),true,(153657/500000)⟩⟩,
   .regular ⟨.polynomial 50,[51, 10, 17],⟨areaIndex (1,3,5),true,(744123/1000000)⟩⟩, .regular ⟨.polynomial 37,[191, 188, 10],⟨areaIndex (1,3,8),true,(286527/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 183, 20],⟨areaIndex (2,3,4),true,(461869/1000000)⟩⟩, .support 39 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 49] ⟨areaIndex (1,2,5),true,(181029/1000000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(181029/1000000)⟩, ⟨areaIndex (2,3,4),true,(461869/1000000)⟩, ⟨areaIndex (1,3,8),true,(286527/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(744123/1000000)⟩, ⟨areaIndex (1,2,8),true,(153657/500000)⟩, ⟨areaIndex (1,2,4),true,(96209/250000)⟩,
   ⟨areaIndex (0,3,7),true,(30803/100000)⟩, ⟨areaIndex (0,2,4),true,(189763/500000)⟩, ⟨areaIndex (1,3,8),false,(115599/250000)⟩,
   ⟨areaIndex (0,1,2),true,(29369/250000)⟩, ⟨areaIndex (2,3,7),true,(26603/125000)⟩, ⟨areaIndex (0,2,7),true,(102559/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 18 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 8] ⟨areaIndex (1,2,3),true,(21051/125000)⟩, .regular ⟨.polynomial 20,[32],⟨areaIndex (3,4,5),false,(150521/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(538131/1000000)⟩⟩, .regular ⟨.polynomial 21,[30],⟨areaIndex (2,3,4),false,(157887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[179, 6, 208, 20, 179],⟨areaIndex (0,1,8),false,(12453/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[180, 7, 209, 21, 14, 179],⟨areaIndex (0,2,8),false,(497709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[181, 8, 210, 22, 38, 5],⟨areaIndex (2,3,8),true,(49207/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[182, 9, 211, 23, 215, 7, 154],⟨areaIndex (2,5,8),false,(93047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[183, 10, 212, 24, 31, 204],⟨areaIndex (3,4,8),true,(31351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[184, 11, 213, 25, 28, 12],⟨areaIndex (3,5,8),true,(123233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[184, 20, 16, 21, 213, 37, 191],⟨areaIndex (4,5,7),true,(37479/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[19, 24, 202, 205, 221, 30, 46],⟨areaIndex (0,5,7),true,(103677/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(103677/1000000)⟩, ⟨areaIndex (4,5,7),true,(37479/200000)⟩, ⟨areaIndex (3,5,8),true,(123233/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(31351/250000)⟩, ⟨areaIndex (2,5,8),false,(93047/200000)⟩, ⟨areaIndex (2,3,8),true,(49207/200000)⟩,
   ⟨areaIndex (0,2,8),false,(497709/1000000)⟩, ⟨areaIndex (0,1,8),false,(12453/25000)⟩, ⟨areaIndex (2,3,4),false,(157887/250000)⟩,
   ⟨areaIndex (2,4,5),false,(538131/1000000)⟩, ⟨areaIndex (3,4,5),false,(150521/500000)⟩, ⟨areaIndex (1,2,3),true,(21051/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[20, 25, 203, 206, 208, 32],⟨areaIndex (1,4,7),true,(88113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 4, 198, 6, 9],⟨areaIndex (2,3,8),false,(51643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 3, 198, 200, 10, 12],⟨areaIndex (3,4,7),false,(232643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 27, 197, 199, 1, 5],⟨areaIndex (3,7,8),false,(27917/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 193, 29, 7, 35, 219, 4],⟨areaIndex (0,5,8),true,(104461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 194, 30, 8, 213, 4],⟨areaIndex (1,4,8),true,(186211/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[33, 209],⟨areaIndex (0,1,3),true,(714353/1000000)⟩⟩, .regular ⟨.polynomial 41,[201, 32],⟨areaIndex (0,2,3),true,(700377/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[202, 33],⟨areaIndex (2,3,5),true,(700377/1000000)⟩⟩, .regular ⟨.polynomial 44,[39, 8, 207],⟨areaIndex (1,2,4),true,(19527/50000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 36, 12],⟨areaIndex (1,3,5),true,(374657/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 208, 14],⟨areaIndex (2,3,4),true,(464439/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(464439/1000000)⟩, ⟨areaIndex (1,3,5),true,(374657/500000)⟩, ⟨areaIndex (1,2,4),true,(19527/50000)⟩,
   ⟨areaIndex (2,3,5),true,(700377/1000000)⟩, ⟨areaIndex (0,2,3),true,(700377/1000000)⟩, ⟨areaIndex (0,1,3),true,(714353/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(186211/1000000)⟩, ⟨areaIndex (0,5,8),true,(104461/1000000)⟩, ⟨areaIndex (3,7,8),false,(27917/125000)⟩,
   ⟨areaIndex (3,4,7),false,(232643/500000)⟩, ⟨areaIndex (2,3,8),false,(51643/125000)⟩, ⟨areaIndex (1,4,7),true,(88113/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[210, 208, 13],⟨areaIndex (2,4,5),true,(74679/200000)⟩⟩, .regular ⟨.polynomial 45,[15, 38, 37],⟨areaIndex (3,5,7),true,(173891/500000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 217, 220, 8, 34],⟨areaIndex (1,4,7),true,(177033/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 29, 231, 26, 202],⟨areaIndex (2,3,8),true,(123249/500000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 209, 47, 224, 197],⟨areaIndex (0,3,4),true,(20297/125000)⟩⟩, .regular ⟨.polynomial 5,[0, 31, 233, 225, 204],⟨areaIndex (3,4,8),true,(126551/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 32, 234, 7, 205],⟨areaIndex (3,5,8),true,(123783/1000000)⟩⟩, .regular ⟨.polynomial 46,[227, 208, 4, 1, 16],⟨areaIndex (1,4,8),true,(37373/200000)⟩⟩,
   .regular ⟨.polynomial 26,[240, 213, 235, 11, 29],⟨areaIndex (0,3,5),true,(137111/1000000)⟩⟩, .regular ⟨.polynomial 27,[227, 215, 224, 43, 17],⟨areaIndex (1,2,7),true,(127349/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 22, 215, 45, 9, 40, 181],⟨areaIndex (0,4,7),true,(38083/200000)⟩⟩, .regular ⟨.polynomial 47,[16, 220, 37, 42, 239, 13, 31],⟨areaIndex (0,1,8),true,(33489/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(33489/100000)⟩, ⟨areaIndex (0,4,7),true,(38083/200000)⟩, ⟨areaIndex (1,2,7),true,(127349/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(137111/1000000)⟩, ⟨areaIndex (1,4,8),true,(37373/200000)⟩, ⟨areaIndex (3,5,8),true,(123783/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(126551/1000000)⟩, ⟨areaIndex (0,3,4),true,(20297/125000)⟩, ⟨areaIndex (2,3,8),true,(123249/500000)⟩,
   ⟨areaIndex (1,4,7),true,(177033/1000000)⟩, ⟨areaIndex (3,5,7),true,(173891/500000)⟩, ⟨areaIndex (2,4,5),true,(74679/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[42, 221, 49, 43, 240, 222, 32],⟨areaIndex (0,7,8),true,(23893/200000)⟩⟩, .regular ⟨.polynomial 49,[14, 222, 6, 15, 39, 12, 33],⟨areaIndex (1,5,8),true,(356293/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[232, 223, 229, 14, 40, 224, 209],⟨areaIndex (3,7,8),true,(50559/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 224, 0, 14, 8, 225, 35],⟨areaIndex (5,7,8),true,(64613/500000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 224, 7, 6, 250, 50, 209],⟨areaIndex (0,2,7),true,(104717/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 223, 43, 0, 245, 7, 36],⟨areaIndex (2,3,7),true,(108691/500000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 36, 46],⟨areaIndex (0,1,2),true,(28899/200000)⟩⟩, .regular ⟨.polynomial 12,[218, 7, 247],⟨areaIndex (1,3,8),false,(449757/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 9, 230],⟨areaIndex (0,2,4),true,(97033/250000)⟩⟩, .regular ⟨.polynomial 14,[249, 8, 6],⟨areaIndex (0,3,7),true,(313583/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[50, 8, 38],⟨areaIndex (1,2,5),true,(49593/250000)⟩⟩, .regular ⟨.polynomial 36,[13, 238, 229],⟨areaIndex (1,2,8),true,(313349/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(313349/1000000)⟩, ⟨areaIndex (1,2,5),true,(49593/250000)⟩, ⟨areaIndex (0,3,7),true,(313583/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(97033/250000)⟩, ⟨areaIndex (1,3,8),false,(449757/1000000)⟩, ⟨areaIndex (0,1,2),true,(28899/200000)⟩,
   ⟨areaIndex (2,3,7),true,(108691/500000)⟩, ⟨areaIndex (0,2,7),true,(104717/1000000)⟩, ⟨areaIndex (5,7,8),true,(64613/500000)⟩,
   ⟨areaIndex (3,7,8),true,(50559/500000)⟩, ⟨areaIndex (1,5,8),true,(356293/1000000)⟩, ⟨areaIndex (0,7,8),true,(23893/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[50, 10, 17],⟨areaIndex (1,3,5),true,(766603/1000000)⟩⟩, .regular ⟨.polynomial 37,[243, 240, 10],⟨areaIndex (1,3,8),true,(143559/500000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 235, 20],⟨areaIndex (2,3,4),true,(466049/1000000)⟩⟩, .support 18 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 7] ⟨areaIndex (1,2,3),true,(87793/500000)⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (3,4,5),false,(299623/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(533951/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[29],⟨areaIndex (2,3,4),false,(125321/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[230, 5, 259, 19, 230],⟨areaIndex (0,1,8),false,(497529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[231, 6, 260, 20, 13, 230],⟨areaIndex (0,2,8),false,(3089/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[232, 7, 261, 21, 37, 5],⟨areaIndex (2,3,8),true,(247731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[233, 8, 262, 22, 266, 11, 205],⟨areaIndex (2,5,8),false,(115681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[234, 9, 263, 23, 30, 255],⟨areaIndex (3,4,8),true,(6333/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(6333/50000)⟩, ⟨areaIndex (2,5,8),false,(115681/250000)⟩, ⟨areaIndex (2,3,8),true,(247731/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(3089/6250)⟩, ⟨areaIndex (0,1,8),false,(497529/1000000)⟩, ⟨areaIndex (2,3,4),false,(125321/200000)⟩,
   ⟨areaIndex (2,4,5),false,(533951/1000000)⟩, ⟨areaIndex (3,4,5),false,(299623/1000000)⟩, ⟨areaIndex (1,2,3),true,(87793/500000)⟩,
   ⟨areaIndex (2,3,4),true,(466049/1000000)⟩, ⟨areaIndex (1,3,8),true,(143559/500000)⟩, ⟨areaIndex (1,3,5),true,(766603/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[235, 10, 264, 24, 27, 11],⟨areaIndex (3,5,8),true,(15761/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[235, 19, 15, 20, 264, 36, 242],⟨areaIndex (4,5,7),true,(190821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[18, 23, 253, 256, 272, 29, 45],⟨areaIndex (0,5,7),true,(104491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[19, 24, 254, 257, 259, 31],⟨areaIndex (1,4,7),true,(182143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 4, 249, 6, 9],⟨areaIndex (2,3,8),false,(81389/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 3, 249, 251, 10, 12],⟨areaIndex (3,4,7),false,(115129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 26, 248, 250, 1, 5],⟨areaIndex (3,7,8),false,(8721/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 244, 28, 7, 34, 270, 4],⟨areaIndex (0,5,8),true,(26267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 245, 29, 8, 264, 4],⟨areaIndex (1,4,8),true,(190247/1000000)⟩⟩, .regular ⟨.polynomial 22,[32, 260],⟨areaIndex (0,1,3),true,(143863/200000)⟩⟩,
   .regular ⟨.polynomial 41,[252, 31],⟨areaIndex (0,2,3),true,(87621/125000)⟩⟩, .regular ⟨.polynomial 43,[253, 32],⟨areaIndex (2,3,5),true,(87621/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(87621/125000)⟩, ⟨areaIndex (0,2,3),true,(87621/125000)⟩, ⟨areaIndex (0,1,3),true,(143863/200000)⟩,
   ⟨areaIndex (1,4,8),true,(190247/1000000)⟩, ⟨areaIndex (0,5,8),true,(26267/250000)⟩, ⟨areaIndex (3,7,8),false,(8721/40000)⟩,
   ⟨areaIndex (3,4,7),false,(115129/250000)⟩, ⟨areaIndex (2,3,8),false,(81389/200000)⟩, ⟨areaIndex (1,4,7),true,(182143/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(104491/1000000)⟩, ⟨areaIndex (4,5,7),true,(190821/1000000)⟩, ⟨areaIndex (3,5,8),true,(15761/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[38, 8, 258],⟨areaIndex (1,2,4),true,(100623/250000)⟩⟩, .regular ⟨.polynomial 51,[23, 35, 12],⟨areaIndex (1,3,5),true,(769499/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 259, 14],⟨areaIndex (2,3,4),true,(467391/1000000)⟩⟩, .regular ⟨.polynomial 24,[261, 259, 13],⟨areaIndex (2,4,5),true,(376821/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 37, 36],⟨areaIndex (3,5,7),true,(22277/62500)⟩⟩, .regular ⟨.polynomial 54,[34, 44, 287, 6, 252],⟨areaIndex (0,2,5),true,(24213/250000)⟩⟩,
   .regular ⟨.polynomial 25,[274, 269, 272, 9, 34],⟨areaIndex (1,4,7),true,(182843/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 29, 283, 27, 254],⟨areaIndex (2,3,8),true,(61981/250000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 261, 47, 276, 249],⟨areaIndex (0,3,4),true,(163659/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 31, 285, 277, 256],⟨areaIndex (3,4,8),true,(3177/25000)⟩⟩,
   .regular ⟨.polynomial 46,[278, 259, 3, 0, 16],⟨areaIndex (1,4,8),true,(190607/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 264, 286, 11, 29],⟨areaIndex (0,3,5),true,(69479/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(69479/500000)⟩, ⟨areaIndex (1,4,8),true,(190607/1000000)⟩, ⟨areaIndex (3,4,8),true,(3177/25000)⟩,
   ⟨areaIndex (0,3,4),true,(163659/1000000)⟩, ⟨areaIndex (2,3,8),true,(61981/250000)⟩, ⟨areaIndex (1,4,7),true,(182843/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(24213/250000)⟩, ⟨areaIndex (3,5,7),true,(22277/62500)⟩, ⟨areaIndex (2,4,5),true,(376821/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(467391/1000000)⟩, ⟨areaIndex (1,3,5),true,(769499/1000000)⟩, ⟨areaIndex (1,2,4),true,(100623/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[278, 266, 275, 42, 17],⟨areaIndex (1,2,7),true,(26479/200000)⟩⟩, .regular ⟨.polynomial 55,[289, 47, 17, 35, 29],⟨areaIndex (3,5,8),true,(127233/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 23, 267, 45, 10, 40, 233],⟨areaIndex (0,4,7),true,(194863/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 272, 37, 42, 291, 14, 32],⟨areaIndex (0,1,8),true,(43043/125000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 273, 49, 43, 292, 274, 33],⟨areaIndex (0,7,8),true,(122979/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 274, 3, 16, 39, 13, 34],⟨areaIndex (1,5,8),true,(184299/500000)⟩⟩,
   .regular ⟨.polynomial 31,[284, 275, 281, 15, 40, 276, 261],⟨areaIndex (3,7,8),true,(50771/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 276, 0, 15, 5, 277, 36],⟨areaIndex (5,7,8),true,(132849/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 276, 8, 7, 302, 50, 261],⟨areaIndex (0,2,7),true,(106557/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 275, 43, 0, 297, 8, 37],⟨areaIndex (2,3,7),true,(220697/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 37, 46],⟨areaIndex (0,1,2),true,(163453/1000000)⟩⟩, .regular ⟨.polynomial 12,[270, 7, 299],⟨areaIndex (1,3,8),false,(440303/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(440303/1000000)⟩, ⟨areaIndex (0,1,2),true,(163453/1000000)⟩, ⟨areaIndex (2,3,7),true,(220697/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106557/1000000)⟩, ⟨areaIndex (5,7,8),true,(132849/1000000)⟩, ⟨areaIndex (3,7,8),true,(50771/500000)⟩,
   ⟨areaIndex (1,5,8),true,(184299/500000)⟩, ⟨areaIndex (0,7,8),true,(122979/1000000)⟩, ⟨areaIndex (0,1,8),true,(43043/125000)⟩,
   ⟨areaIndex (0,4,7),true,(194863/1000000)⟩, ⟨areaIndex (3,5,8),true,(127233/1000000)⟩, ⟨areaIndex (1,2,7),true,(26479/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 34,[3, 9, 282],⟨areaIndex (0,2,4),true,(19721/50000)⟩⟩, .regular ⟨.polynomial 13,[4, 8, 279],⟨areaIndex (0,2,8),true,(40317/125000)⟩⟩,
   .regular ⟨.polynomial 14,[302, 9, 7],⟨areaIndex (0,3,7),true,(317521/1000000)⟩⟩, .regular ⟨.polynomial 53,[51, 9, 40],⟨areaIndex (1,2,5),true,(219223/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 291, 282],⟨areaIndex (1,2,8),true,(63679/200000)⟩⟩, .regular ⟨.polynomial 50,[51, 11, 15],⟨areaIndex (1,3,5),true,(782949/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[296, 293, 11],⟨areaIndex (1,3,8),true,(143771/500000)⟩⟩, .regular ⟨.polynomial 15,[23, 288, 21],⟨areaIndex (2,3,4),true,(117001/250000)⟩⟩,
   .regular ⟨.polynomial 56,[288, 286, 12],⟨areaIndex (2,5,8),true,(318849/1000000)⟩⟩, .support 18 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 9] ⟨areaIndex (1,2,3),true,(45339/250000)⟩,
   .regular ⟨.polynomial 20,[34],⟨areaIndex (3,4,5),false,(37379/125000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(132999/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(132999/250000)⟩, ⟨areaIndex (3,4,5),false,(37379/125000)⟩, ⟨areaIndex (1,2,3),true,(45339/250000)⟩,
   ⟨areaIndex (2,5,8),true,(318849/1000000)⟩, ⟨areaIndex (2,3,4),true,(117001/250000)⟩, ⟨areaIndex (1,3,8),true,(143771/500000)⟩,
   ⟨areaIndex (1,3,5),true,(782949/1000000)⟩, ⟨areaIndex (1,2,8),true,(63679/200000)⟩, ⟨areaIndex (1,2,5),true,(219223/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(317521/1000000)⟩, ⟨areaIndex (0,2,8),true,(40317/125000)⟩, ⟨areaIndex (0,2,4),true,(19721/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 21,[32],⟨areaIndex (2,3,4),false,(623179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[284, 6, 313, 21, 284],⟨areaIndex (0,1,8),false,(99421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[285, 7, 314, 22, 15, 284],⟨areaIndex (0,2,8),false,(491797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[286, 8, 315, 23, 321, 280],⟨areaIndex (1,5,8),false,(132593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[287, 9, 316, 24, 41, 6],⟨areaIndex (2,3,8),true,(124437/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[288, 10, 317, 25, 35, 13, 260],⟨areaIndex (2,5,8),false,(45877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[289, 11, 318, 26, 33, 310],⟨areaIndex (3,4,8),true,(127159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[290, 12, 319, 27, 31, 13],⟨areaIndex (3,5,8),true,(128491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[290, 22, 17, 23, 319, 40, 297],⟨areaIndex (4,5,7),true,(193259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[21, 26, 308, 311, 327, 33, 49],⟨areaIndex (0,5,7),true,(13157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[22, 27, 309, 312, 314, 35],⟨areaIndex (1,4,7),true,(37369/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 4, 304, 6, 10],⟨areaIndex (2,3,8),false,(20151/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(20151/50000)⟩, ⟨areaIndex (1,4,7),true,(37369/200000)⟩, ⟨areaIndex (0,5,7),true,(13157/125000)⟩,
   ⟨areaIndex (4,5,7),true,(193259/1000000)⟩, ⟨areaIndex (3,5,8),true,(128491/1000000)⟩, ⟨areaIndex (3,4,8),true,(127159/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(45877/100000)⟩, ⟨areaIndex (2,3,8),true,(124437/500000)⟩, ⟨areaIndex (1,5,8),false,(132593/250000)⟩,
   ⟨areaIndex (0,2,8),false,(491797/1000000)⟩, ⟨areaIndex (0,1,8),false,(99421/200000)⟩, ⟨areaIndex (2,3,4),false,(623179/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 3, 304, 306, 11, 13],⟨areaIndex (3,4,7),false,(228787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 29, 303, 305, 1, 5],⟨areaIndex (3,7,8),false,(26697/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 299, 31, 7, 38, 325, 4],⟨areaIndex (0,5,8),true,(52873/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 300, 32, 8, 319, 4],⟨areaIndex (1,4,8),true,(12061/62500)⟩⟩,
   .regular ⟨.polynomial 41,[306, 33],⟨areaIndex (0,2,3),true,(43837/62500)⟩⟩, .regular ⟨.polynomial 43,[307, 34],⟨areaIndex (2,3,5),true,(43837/62500)⟩⟩,
   .regular ⟨.polynomial 0,[38, 330, 23],⟨areaIndex (0,1,3),true,(362443/500000)⟩⟩, .regular ⟨.polynomial 44,[42, 8, 313],⟨areaIndex (1,2,4),true,(5153/12500)⟩⟩,
   .regular ⟨.polynomial 51,[25, 38, 12],⟨areaIndex (1,3,5),true,(784631/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 314, 14],⟨areaIndex (2,3,4),true,(469033/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[316, 314, 13],⟨areaIndex (2,4,5),true,(379259/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 40, 308],⟨areaIndex (3,4,7),true,(321701/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(321701/1000000)⟩, ⟨areaIndex (2,4,5),true,(379259/1000000)⟩, ⟨areaIndex (2,3,4),true,(469033/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(784631/1000000)⟩, ⟨areaIndex (1,2,4),true,(5153/12500)⟩, ⟨areaIndex (0,1,3),true,(362443/500000)⟩,
   ⟨areaIndex (2,3,5),true,(43837/62500)⟩, ⟨areaIndex (0,2,3),true,(43837/62500)⟩, ⟨areaIndex (1,4,8),true,(12061/62500)⟩,
   ⟨areaIndex (0,5,8),true,(52873/500000)⟩, ⟨areaIndex (3,7,8),false,(26697/125000)⟩, ⟨areaIndex (3,4,7),false,(228787/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[16, 41, 40],⟨areaIndex (3,5,7),true,(181441/500000)⟩⟩, .regular ⟨.polynomial 54,[38, 49, 343, 8, 308],⟨areaIndex (0,2,5),true,(50101/500000)⟩⟩,
   .regular ⟨.polynomial 25,[330, 325, 328, 10, 38],⟨areaIndex (1,4,7),true,(37469/200000)⟩⟩, .regular ⟨.polynomial 4,[8, 316, 51, 331, 304],⟨areaIndex (0,3,4),true,(165477/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 33, 340, 332, 311],⟨areaIndex (3,4,8),true,(63877/500000)⟩⟩, .regular ⟨.polynomial 46,[333, 314, 2, 0, 16],⟨areaIndex (1,4,8),true,(193359/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 319, 341, 12, 30],⟨areaIndex (0,3,5),true,(140129/1000000)⟩⟩, .regular ⟨.polynomial 27,[333, 321, 330, 45, 17],⟨areaIndex (1,2,7),true,(34149/250000)⟩⟩,
   .regular ⟨.polynomial 55,[344, 50, 17, 37, 30],⟨areaIndex (3,5,8),true,(1041/8000)⟩⟩, .regular ⟨.polynomial 58,[40, 0, 38, 36, 29],⟨areaIndex (2,3,8),true,(250981/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 333, 346, 2, 44, 336, 22],⟨areaIndex (0,1,7),true,(267799/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 328, 40, 46, 347, 15, 34],⟨areaIndex (0,1,8),true,(43961/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(43961/125000)⟩, ⟨areaIndex (0,1,7),true,(267799/1000000)⟩, ⟨areaIndex (2,3,8),true,(250981/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1041/8000)⟩, ⟨areaIndex (1,2,7),true,(34149/250000)⟩, ⟨areaIndex (0,3,5),true,(140129/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(193359/1000000)⟩, ⟨areaIndex (3,4,8),true,(63877/500000)⟩, ⟨areaIndex (0,3,4),true,(165477/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(37469/200000)⟩, ⟨areaIndex (0,2,5),true,(50101/500000)⟩, ⟨areaIndex (3,5,7),true,(181441/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[45, 329, 53, 47, 348, 330, 35],⟨areaIndex (0,7,8),true,(125531/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 330, 4, 17, 42, 14, 36],⟨areaIndex (1,5,8),true,(378167/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[340, 331, 337, 16, 43, 332, 317],⟨areaIndex (3,7,8),true,(10179/100000)⟩⟩, .regular ⟨.polynomial 32,[14, 332, 0, 16, 6, 333, 38],⟨areaIndex (5,7,8),true,(135521/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 332, 9, 8, 358, 54, 317],⟨areaIndex (0,2,7),true,(54071/500000)⟩⟩, .regular ⟨.polynomial 9,[22, 331, 46, 0, 353, 9, 39],⟨areaIndex (2,3,7),true,(223721/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 33, 11, 15, 360, 18, 319],⟨areaIndex (0,4,7),true,(198209/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 40, 50],⟨areaIndex (0,1,2),true,(89143/500000)⟩⟩,
   .regular ⟨.polynomial 61,[327, 9, 346],⟨areaIndex (0,3,7),false,(32303/62500)⟩⟩, .regular ⟨.polynomial 12,[328, 9, 357],⟨areaIndex (1,3,8),false,(432959/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 3, 340],⟨areaIndex (0,2,4),true,(399351/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 10, 337],⟨areaIndex (0,2,8),true,(326673/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(326673/1000000)⟩, ⟨areaIndex (0,2,4),true,(399351/1000000)⟩, ⟨areaIndex (1,3,8),false,(432959/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(32303/62500)⟩, ⟨areaIndex (0,1,2),true,(89143/500000)⟩, ⟨areaIndex (0,4,7),true,(198209/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(223721/1000000)⟩, ⟨areaIndex (0,2,7),true,(54071/500000)⟩, ⟨areaIndex (5,7,8),true,(135521/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(10179/100000)⟩, ⟨areaIndex (1,5,8),true,(378167/1000000)⟩, ⟨areaIndex (0,7,8),true,(125531/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 14,[360, 11, 9],⟨areaIndex (0,3,7),true,(320321/1000000)⟩⟩, .regular ⟨.polynomial 53,[56, 11, 43],⟨areaIndex (1,2,5),true,(7431/31250)⟩⟩,
   .regular ⟨.polynomial 36,[18, 349, 340],⟨areaIndex (1,2,8),true,(80649/250000)⟩⟩, .regular ⟨.polynomial 50,[56, 13, 18],⟨areaIndex (1,3,5),true,(397917/500000)⟩⟩,
   .regular ⟨.polynomial 37,[354, 351, 13],⟨areaIndex (1,3,8),true,(28779/100000)⟩⟩, .regular ⟨.polynomial 15,[19, 346, 24],⟨areaIndex (2,3,4),true,(94347/200000)⟩⟩,
   .regular ⟨.polynomial 56,[346, 344, 14],⟨areaIndex (2,5,8),true,(321521/1000000)⟩⟩, .regular ⟨.polynomial 20,[37],⟨areaIndex (3,4,5),false,(18663/62500)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(105653/200000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (2,3,4),false,(620741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[341, 5, 370, 22, 341],⟨areaIndex (0,1,8),false,(496857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[342, 6, 371, 23, 15, 341],⟨areaIndex (0,2,8),false,(122493/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(122493/250000)⟩, ⟨areaIndex (0,1,8),false,(496857/1000000)⟩, ⟨areaIndex (2,3,4),false,(620741/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(105653/200000)⟩, ⟨areaIndex (3,4,5),false,(18663/62500)⟩, ⟨areaIndex (2,5,8),true,(321521/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(94347/200000)⟩, ⟨areaIndex (1,3,8),true,(28779/100000)⟩, ⟨areaIndex (1,3,5),true,(397917/500000)⟩,
   ⟨areaIndex (1,2,8),true,(80649/250000)⟩, ⟨areaIndex (1,2,5),true,(7431/31250)⟩, ⟨areaIndex (0,3,7),true,(320321/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[343, 7, 372, 24, 378, 337],⟨areaIndex (1,5,8),false,(265033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[344, 8, 373, 25, 35, 11, 316],⟨areaIndex (2,5,8),false,(22771/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[345, 9, 374, 26, 34, 366],⟨areaIndex (3,4,8),true,(127801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[346, 10, 375, 27, 32, 11],⟨areaIndex (3,5,8),true,(3257/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[346, 22, 15, 23, 375, 41, 353],⟨areaIndex (4,5,7),true,(48753/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[19, 26, 364, 367, 383, 34, 50],⟨areaIndex (0,5,7),true,(105861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[20, 27, 365, 368, 370, 36],⟨areaIndex (1,4,7),true,(38121/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 4, 360, 33, 9],⟨areaIndex (2,3,8),false,(19997/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 3, 360, 362, 10, 12],⟨areaIndex (3,4,7),false,(1819/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 29, 359, 361, 1, 5],⟨areaIndex (3,7,8),false,(41999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 355, 31, 7, 39, 381, 4],⟨areaIndex (0,5,8),true,(26563/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 356, 32, 8, 375, 4],⟨areaIndex (1,4,8),true,(39099/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(39099/200000)⟩, ⟨areaIndex (0,5,8),true,(26563/250000)⟩, ⟨areaIndex (3,7,8),false,(41999/200000)⟩,
   ⟨areaIndex (3,4,7),false,(1819/4000)⟩, ⟨areaIndex (2,3,8),false,(19997/50000)⟩, ⟨areaIndex (1,4,7),true,(38121/200000)⟩,
   ⟨areaIndex (0,5,7),true,(105861/1000000)⟩, ⟨areaIndex (4,5,7),true,(48753/250000)⟩, ⟨areaIndex (3,5,8),true,(3257/25000)⟩,
   ⟨areaIndex (3,4,8),true,(127801/1000000)⟩, ⟨areaIndex (2,5,8),false,(22771/50000)⟩, ⟨areaIndex (1,5,8),false,(265033/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[362, 33],⟨areaIndex (0,2,3),true,(17541/25000)⟩⟩, .regular ⟨.polynomial 0,[37, 385, 20],⟨areaIndex (0,1,3),true,(366239/500000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 7, 368],⟨areaIndex (1,2,4),true,(420201/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 37, 11],⟨areaIndex (1,3,5),true,(796237/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[42, 369, 13],⟨areaIndex (2,3,4),true,(235891/500000)⟩⟩, .regular ⟨.polynomial 62,[43, 22, 13],⟨areaIndex (2,3,5),true,(351391/500000)⟩⟩,
   .regular ⟨.polynomial 24,[372, 370, 13],⟨areaIndex (2,4,5),true,(95253/250000)⟩⟩, .regular ⟨.polynomial 57,[16, 40, 364],⟨areaIndex (3,4,7),true,(322591/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 41, 40],⟨areaIndex (3,5,7),true,(367591/1000000)⟩⟩, .regular ⟨.polynomial 25,[385, 380, 383, 9, 35],⟨areaIndex (1,4,7),true,(23883/125000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 371, 51, 386, 359],⟨areaIndex (0,3,4),true,(167011/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 30, 395, 387, 366],⟨areaIndex (3,4,8),true,(8019/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(8019/62500)⟩, ⟨areaIndex (0,3,4),true,(167011/1000000)⟩, ⟨areaIndex (1,4,7),true,(23883/125000)⟩,
   ⟨areaIndex (3,5,7),true,(367591/1000000)⟩, ⟨areaIndex (3,4,7),true,(322591/1000000)⟩, ⟨areaIndex (2,4,5),true,(95253/250000)⟩,
   ⟨areaIndex (2,3,5),true,(351391/500000)⟩, ⟨areaIndex (2,3,4),true,(235891/500000)⟩, ⟨areaIndex (1,3,5),true,(796237/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(420201/1000000)⟩, ⟨areaIndex (0,1,3),true,(366239/500000)⟩, ⟨areaIndex (0,2,3),true,(17541/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 63,[402, 29, 13, 34, 23],⟨areaIndex (0,2,5),true,(26019/250000)⟩⟩, .regular ⟨.polynomial 26,[0, 374, 396, 7, 28],⟨areaIndex (0,3,5),true,(28409/200000)⟩⟩,
   .regular ⟨.polynomial 27,[388, 376, 385, 44, 16],⟨areaIndex (1,2,7),true,(28053/200000)⟩⟩, .regular ⟨.polynomial 55,[399, 49, 16, 34, 28],⟨areaIndex (3,5,8),true,(132327/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 0, 35, 33, 27],⟨areaIndex (2,3,8),true,(255097/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 401, 374, 15, 388, 6, 44],⟨areaIndex (1,4,8),true,(19623/100000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 389, 402, 3, 42, 392, 22],⟨areaIndex (0,1,7),true,(54347/200000)⟩⟩, .regular ⟨.polynomial 47,[17, 384, 38, 44, 403, 16, 33],⟨areaIndex (0,1,8),true,(357843/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 385, 53, 45, 404, 386, 34],⟨areaIndex (0,7,8),true,(12741/100000)⟩⟩, .regular ⟨.polynomial 49,[17, 386, 5, 18, 40, 14, 35],⟨areaIndex (1,5,8),true,(77103/200000)⟩⟩,
   .regular ⟨.polynomial 31,[396, 387, 393, 17, 41, 388, 373],⟨areaIndex (3,7,8),true,(102149/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 388, 0, 16, 7, 389, 37],⟨areaIndex (5,7,8),true,(137597/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(137597/1000000)⟩, ⟨areaIndex (3,7,8),true,(102149/1000000)⟩, ⟨areaIndex (1,5,8),true,(77103/200000)⟩,
   ⟨areaIndex (0,7,8),true,(12741/100000)⟩, ⟨areaIndex (0,1,8),true,(357843/1000000)⟩, ⟨areaIndex (0,1,7),true,(54347/200000)⟩,
   ⟨areaIndex (1,4,8),true,(19623/100000)⟩, ⟨areaIndex (2,3,8),true,(255097/1000000)⟩, ⟨areaIndex (3,5,8),true,(132327/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(28053/200000)⟩, ⟨areaIndex (0,3,5),true,(28409/200000)⟩, ⟨areaIndex (0,2,5),true,(26019/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[22, 388, 10, 9, 414, 54, 373],⟨areaIndex (0,2,7),true,(10993/100000)⟩⟩, .regular ⟨.polynomial 9,[23, 387, 44, 0, 409, 10, 38],⟨areaIndex (2,3,7),true,(22703/100000)⟩⟩,
   .regular ⟨.polynomial 60,[24, 33, 12, 16, 416, 18, 375],⟨areaIndex (0,4,7),true,(201967/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 39, 48],⟨areaIndex (0,1,2),true,(190467/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[383, 9, 402],⟨areaIndex (0,3,7),false,(32057/62500)⟩⟩, .regular ⟨.polynomial 12,[384, 9, 413],⟨areaIndex (1,3,8),false,(106701/250000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 3, 396],⟨areaIndex (0,2,4),true,(404897/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 10, 393],⟨areaIndex (0,2,8),true,(16517/50000)⟩⟩,
   .regular ⟨.polynomial 14,[416, 11, 9],⟨areaIndex (0,3,7),true,(322559/1000000)⟩⟩, .regular ⟨.polynomial 53,[54, 11, 43],⟨areaIndex (1,2,5),true,(252691/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 405, 396],⟨areaIndex (1,2,8),true,(65253/200000)⟩⟩, .regular ⟨.polynomial 37,[409, 406, 12],⟨areaIndex (1,3,8),true,(288149/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(288149/1000000)⟩, ⟨areaIndex (1,2,8),true,(65253/200000)⟩, ⟨areaIndex (1,2,5),true,(252691/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(322559/1000000)⟩, ⟨areaIndex (0,2,8),true,(16517/50000)⟩, ⟨areaIndex (0,2,4),true,(404897/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(106701/250000)⟩, ⟨areaIndex (0,3,7),false,(32057/62500)⟩, ⟨areaIndex (0,1,2),true,(190467/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(201967/1000000)⟩, ⟨areaIndex (2,3,7),true,(22703/100000)⟩, ⟨areaIndex (0,2,7),true,(10993/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 15,[19, 401, 24],⟨areaIndex (2,3,4),true,(476401/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 54, 21],⟨areaIndex (2,3,5),true,(141789/200000)⟩⟩,
   .regular ⟨.polynomial 56,[402, 400, 14],⟨areaIndex (2,5,8),true,(323597/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 16, 15],⟨areaIndex (3,5,7),true,(372073/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (3,4,5),false,(58211/200000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(523599/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[35],⟨areaIndex (2,3,4),false,(154747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[398, 7, 427, 23, 398],⟨areaIndex (0,1,8),false,(248249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[399, 8, 428, 24, 16, 398],⟨areaIndex (0,2,8),false,(488313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[400, 9, 429, 25, 435, 394],⟨areaIndex (1,5,8),false,(529623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[401, 10, 430, 26, 33, 12, 373],⟨areaIndex (2,5,8),false,(452157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[402, 11, 431, 27, 36, 423],⟨areaIndex (3,4,8),true,(32093/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(32093/250000)⟩, ⟨areaIndex (2,5,8),false,(452157/1000000)⟩, ⟨areaIndex (1,5,8),false,(529623/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(488313/1000000)⟩, ⟨areaIndex (0,1,8),false,(248249/500000)⟩, ⟨areaIndex (2,3,4),false,(154747/250000)⟩,
   ⟨areaIndex (2,4,5),false,(523599/1000000)⟩, ⟨areaIndex (3,4,5),false,(58211/200000)⟩, ⟨areaIndex (3,5,7),true,(372073/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(323597/1000000)⟩, ⟨areaIndex (2,3,5),true,(141789/200000)⟩, ⟨areaIndex (2,3,4),true,(476401/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[402, 22, 15, 23, 431, 41, 409],⟨areaIndex (4,5,7),true,(98177/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[19, 26, 420, 423, 439, 35, 50],⟨areaIndex (0,5,7),true,(53287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[20, 27, 421, 424, 426, 32],⟨areaIndex (1,4,7),true,(193979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 3, 416, 34, 8],⟨areaIndex (2,3,8),false,(24851/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 3, 416, 418, 9, 11],⟨areaIndex (3,4,7),false,(450799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[6, 29, 415, 417, 1, 37],⟨areaIndex (3,7,8),false,(41367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 411, 31, 6, 40, 437, 4],⟨areaIndex (0,5,8),true,(106983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 412, 32, 7, 431, 4],⟨areaIndex (1,4,8),true,(19841/100000)⟩⟩,
   .regular ⟨.polynomial 41,[418, 33],⟨areaIndex (0,2,3),true,(701999/1000000)⟩⟩, .regular ⟨.polynomial 0,[37, 441, 21],⟨areaIndex (0,1,3),true,(46187/62500)⟩⟩,
   .regular ⟨.polynomial 44,[43, 7, 424],⟨areaIndex (1,2,4),true,(106811/250000)⟩⟩, .regular ⟨.polynomial 51,[23, 37, 43],⟨areaIndex (1,3,5),true,(805991/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(805991/1000000)⟩, ⟨areaIndex (1,2,4),true,(106811/250000)⟩, ⟨areaIndex (0,1,3),true,(46187/62500)⟩,
   ⟨areaIndex (0,2,3),true,(701999/1000000)⟩, ⟨areaIndex (1,4,8),true,(19841/100000)⟩, ⟨areaIndex (0,5,8),true,(106983/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(41367/200000)⟩, ⟨areaIndex (3,4,7),false,(450799/1000000)⟩, ⟨areaIndex (2,3,8),false,(24851/62500)⟩,
   ⟨areaIndex (1,4,7),true,(193979/1000000)⟩, ⟨areaIndex (0,5,7),true,(53287/500000)⟩, ⟨areaIndex (4,5,7),true,(98177/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[43, 425, 12],⟨areaIndex (2,3,4),true,(476469/1000000)⟩⟩, .regular ⟨.polynomial 62,[44, 22, 45],⟨areaIndex (2,3,5),true,(711021/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[428, 426, 13],⟨areaIndex (2,4,5),true,(191177/500000)⟩⟩, .regular ⟨.polynomial 57,[15, 40, 420],⟨areaIndex (3,4,7),true,(323521/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[440, 435, 438, 8, 34],⟨areaIndex (1,4,7),true,(97227/500000)⟩⟩, .regular ⟨.polynomial 4,[7, 426, 51, 441, 414],⟨areaIndex (0,3,4),true,(33793/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 30, 450, 442, 421],⟨areaIndex (3,4,8),true,(64507/500000)⟩⟩, .regular ⟨.polynomial 65,[419, 24, 1, 435, 10],⟨areaIndex (3,4,9),false,(671719/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[458, 29, 13, 34, 22],⟨areaIndex (0,2,5),true,(21573/200000)⟩⟩, .regular ⟨.polynomial 26,[0, 430, 452, 7, 27],⟨areaIndex (0,3,5),true,(145447/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[444, 432, 441, 44, 16],⟨areaIndex (1,2,7),true,(17987/125000)⟩⟩, .regular ⟨.polynomial 55,[455, 49, 16, 35, 27],⟨areaIndex (3,5,8),true,(1343/10000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(1343/10000)⟩, ⟨areaIndex (1,2,7),true,(17987/125000)⟩, ⟨areaIndex (0,3,5),true,(145447/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(21573/200000)⟩, ⟨areaIndex (3,4,9),false,(671719/1000000)⟩, ⟨areaIndex (3,4,8),true,(64507/500000)⟩,
   ⟨areaIndex (0,3,4),true,(33793/200000)⟩, ⟨areaIndex (1,4,7),true,(97227/500000)⟩, ⟨areaIndex (3,4,7),true,(323521/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(191177/500000)⟩, ⟨areaIndex (2,3,5),true,(711021/1000000)⟩, ⟨areaIndex (2,3,4),true,(476469/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 58,[37, 0, 36, 33, 26],⟨areaIndex (2,3,8),true,(25879/100000)⟩⟩, .regular ⟨.polynomial 28,[8, 457, 430, 15, 444, 7, 44],⟨areaIndex (1,4,8),true,(99943/500000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 445, 458, 3, 42, 448, 22],⟨areaIndex (0,1,7),true,(137557/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 440, 39, 44, 459, 16, 32],⟨areaIndex (0,1,8),true,(363707/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 441, 53, 45, 460, 442, 33],⟨areaIndex (0,7,8),true,(64627/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 442, 5, 18, 41, 14, 34],⟨areaIndex (1,5,8),true,(195893/500000)⟩⟩,
   .regular ⟨.polynomial 31,[452, 443, 449, 17, 42, 444, 429],⟨areaIndex (3,7,8),true,(102753/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 444, 0, 16, 7, 445, 36],⟨areaIndex (5,7,8),true,(139551/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 444, 10, 9, 470, 54, 429],⟨areaIndex (0,2,7),true,(27967/250000)⟩⟩, .regular ⟨.polynomial 9,[23, 443, 45, 0, 465, 10, 37],⟨areaIndex (2,3,7),true,(230299/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[24, 33, 12, 17, 472, 18, 431],⟨areaIndex (0,4,7),true,(205493/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 38, 48],⟨areaIndex (0,1,2),true,(201659/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(201659/1000000)⟩, ⟨areaIndex (0,4,7),true,(205493/1000000)⟩, ⟨areaIndex (2,3,7),true,(230299/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(27967/250000)⟩, ⟨areaIndex (5,7,8),true,(139551/1000000)⟩, ⟨areaIndex (3,7,8),true,(102753/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(195893/500000)⟩, ⟨areaIndex (0,7,8),true,(64627/500000)⟩, ⟨areaIndex (0,1,8),true,(363707/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(137557/500000)⟩, ⟨areaIndex (1,4,8),true,(99943/500000)⟩, ⟨areaIndex (2,3,8),true,(25879/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 61,[439, 9, 458],⟨areaIndex (0,3,7),false,(509533/1000000)⟩⟩, .regular ⟨.polynomial 12,[440, 9, 469],⟨areaIndex (1,3,8),false,(21047/50000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 3, 452],⟨areaIndex (0,2,4),true,(410361/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 10, 449],⟨areaIndex (0,2,8),true,(167061/500000)⟩⟩,
   .regular ⟨.polynomial 14,[472, 11, 9],⟨areaIndex (0,3,7),true,(325007/1000000)⟩⟩, .regular ⟨.polynomial 53,[54, 11, 42],⟨areaIndex (1,2,5),true,(132947/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 461, 452],⟨areaIndex (1,2,8),true,(41237/125000)⟩⟩, .regular ⟨.polynomial 37,[465, 462, 12],⟨areaIndex (1,3,8),true,(288753/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 457, 25],⟨areaIndex (2,3,4),true,(120201/250000)⟩⟩, .regular ⟨.polynomial 64,[20, 54, 21],⟨areaIndex (2,3,5),true,(716687/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[458, 456, 14],⟨areaIndex (2,5,8),true,(325551/1000000)⟩⟩, .regular ⟨.polynomial 38,[28, 16, 452],⟨areaIndex (3,4,7),true,(324767/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(324767/1000000)⟩, ⟨areaIndex (2,5,8),true,(325551/1000000)⟩, ⟨areaIndex (2,3,5),true,(716687/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(120201/250000)⟩, ⟨areaIndex (1,3,8),true,(288753/1000000)⟩, ⟨areaIndex (1,2,8),true,(41237/125000)⟩,
   ⟨areaIndex (1,2,5),true,(132947/500000)⟩, ⟨areaIndex (0,3,7),true,(325007/1000000)⟩, ⟨areaIndex (0,2,8),true,(167061/500000)⟩,
   ⟨areaIndex (0,2,4),true,(410361/1000000)⟩, ⟨areaIndex (1,3,8),false,(21047/50000)⟩, ⟨areaIndex (0,3,7),false,(509533/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.support 66 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [0, 28] ⟨areaIndex (4,7,9),true,(111519/1000000)⟩, .regular ⟨.polynomial 67,[13],⟨areaIndex (1,2,3),true,(201659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (3,4,5),false,(283313/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(129799/250000)⟩⟩,
   .regular ⟨.polynomial 21,[37],⟨areaIndex (2,3,4),false,(308823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[456, 9, 485, 25, 456],⟨areaIndex (0,1,8),false,(247947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[457, 10, 486, 26, 18, 456],⟨areaIndex (0,2,8),false,(486509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[458, 11, 487, 27, 493, 452],⟨areaIndex (1,5,8),false,(528877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[459, 12, 488, 28, 35, 14, 431],⟨areaIndex (2,5,8),false,(28051/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[460, 13, 489, 29, 39, 481],⟨areaIndex (3,4,8),true,(12913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[460, 24, 17, 25, 489, 43, 467],⟨areaIndex (4,5,7),true,(24703/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[21, 28, 478, 481, 497, 37, 52],⟨areaIndex (0,5,7),true,(26919/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(26919/250000)⟩, ⟨areaIndex (4,5,7),true,(24703/125000)⟩, ⟨areaIndex (3,4,8),true,(12913/100000)⟩,
   ⟨areaIndex (2,5,8),false,(28051/62500)⟩, ⟨areaIndex (1,5,8),false,(528877/1000000)⟩, ⟨areaIndex (0,2,8),false,(486509/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(247947/500000)⟩, ⟨areaIndex (2,3,4),false,(308823/500000)⟩, ⟨areaIndex (2,4,5),false,(129799/250000)⟩,
   ⟨areaIndex (3,4,5),false,(283313/1000000)⟩, ⟨areaIndex (1,2,3),true,(201659/1000000)⟩, ⟨areaIndex (4,7,9),true,(111519/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[22, 29, 479, 482, 484, 34],⟨areaIndex (1,4,7),true,(197489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 3, 474, 36, 8],⟨areaIndex (2,3,8),false,(98879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 3, 474, 476, 9, 11],⟨areaIndex (3,4,7),false,(3577/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[6, 31, 473, 475, 1, 39],⟨areaIndex (3,7,8),false,(203777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 469, 33, 6, 42, 495, 4],⟨areaIndex (0,5,8),true,(108147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 470, 34, 7, 489, 4],⟨areaIndex (1,4,8),true,(201383/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[476, 35],⟨areaIndex (0,2,3),true,(702603/1000000)⟩⟩, .regular ⟨.polynomial 0,[39, 499, 23],⟨areaIndex (0,1,3),true,(37273/50000)⟩⟩,
   .regular ⟨.polynomial 44,[45, 7, 482],⟨areaIndex (1,2,4),true,(86877/200000)⟩⟩, .regular ⟨.polynomial 51,[25, 39, 45],⟨areaIndex (1,3,5),true,(814839/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[45, 483, 12],⟨areaIndex (2,3,4),true,(12023/25000)⟩⟩, .regular ⟨.polynomial 62,[46, 24, 47],⟨areaIndex (2,3,5),true,(718641/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(718641/1000000)⟩, ⟨areaIndex (2,3,4),true,(12023/25000)⟩, ⟨areaIndex (1,3,5),true,(814839/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(86877/200000)⟩, ⟨areaIndex (0,1,3),true,(37273/50000)⟩, ⟨areaIndex (0,2,3),true,(702603/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(201383/1000000)⟩, ⟨areaIndex (0,5,8),true,(108147/1000000)⟩, ⟨areaIndex (3,7,8),false,(203777/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(3577/8000)⟩, ⟨areaIndex (2,3,8),false,(98879/250000)⟩, ⟨areaIndex (1,4,7),true,(197489/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 24,[486, 484, 13],⟨areaIndex (2,4,5),true,(47953/125000)⟩⟩, .regular ⟨.polynomial 25,[497, 492, 495, 7, 35],⟨areaIndex (1,4,7),true,(9891/50000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 483, 52, 498, 471],⟨areaIndex (0,3,4),true,(171957/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 31, 507, 499, 478],⟨areaIndex (3,4,8),true,(26023/200000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 484, 1, 492, 23],⟨areaIndex (0,3,9),true,(131683/1000000)⟩⟩, .regular ⟨.polynomial 68,[27, 485, 501, 493, 24],⟨areaIndex (1,3,9),true,(6743/50000)⟩⟩,
   .regular ⟨.polynomial 63,[516, 31, 13, 36, 22],⟨areaIndex (0,2,5),true,(111617/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 488, 510, 7, 27],⟨areaIndex (0,3,5),true,(74359/500000)⟩⟩,
   .regular ⟨.polynomial 27,[502, 490, 499, 46, 16],⟨areaIndex (1,2,7),true,(147547/1000000)⟩⟩, .regular ⟨.polynomial 55,[513, 51, 16, 37, 27],⟨areaIndex (3,5,8),true,(2132/15625)⟩⟩,
   .regular ⟨.polynomial 58,[39, 0, 38, 35, 26],⟨areaIndex (2,3,8),true,(131427/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 515, 488, 15, 502, 8, 46],⟨areaIndex (1,4,8),true,(203553/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(203553/1000000)⟩, ⟨areaIndex (2,3,8),true,(131427/500000)⟩, ⟨areaIndex (3,5,8),true,(2132/15625)⟩,
   ⟨areaIndex (1,2,7),true,(147547/1000000)⟩, ⟨areaIndex (0,3,5),true,(74359/500000)⟩, ⟨areaIndex (0,2,5),true,(111617/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(6743/50000)⟩, ⟨areaIndex (0,3,9),true,(131683/1000000)⟩, ⟨areaIndex (3,4,8),true,(26023/200000)⟩,
   ⟨areaIndex (0,3,4),true,(171957/1000000)⟩, ⟨areaIndex (1,4,7),true,(9891/50000)⟩, ⟨areaIndex (2,4,5),true,(47953/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 59,[17, 503, 516, 3, 44, 506, 22],⟨areaIndex (0,1,7),true,(4351/15625)⟩⟩, .regular ⟨.polynomial 30,[494, 57, 516, 41, 5, 1, 29],⟨areaIndex (0,3,4),true,(171969/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 499, 42, 47, 518, 17, 33],⟨areaIndex (0,1,8),true,(369497/1000000)⟩⟩, .regular ⟨.polynomial 48,[46, 500, 56, 48, 519, 501, 34],⟨areaIndex (0,7,8),true,(16401/125000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 501, 6, 19, 44, 15, 35],⟨areaIndex (1,5,8),true,(199/500)⟩⟩, .regular ⟨.polynomial 31,[511, 502, 508, 18, 45, 503, 488],⟨areaIndex (3,7,8),true,(103359/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 502, 10, 9, 528, 56, 487],⟨areaIndex (0,2,7),true,(56903/500000)⟩⟩, .regular ⟨.polynomial 9,[23, 501, 47, 0, 523, 10, 37],⟨areaIndex (2,3,7),true,(116871/500000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 37, 49],⟨areaIndex (0,1,2),true,(53221/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 525, 49],⟨areaIndex (0,1,3),true,(601/800)⟩⟩,
   .regular ⟨.polynomial 12,[497, 7, 526],⟨areaIndex (1,3,8),false,(8303/20000)⟩⟩, .regular ⟨.polynomial 13,[4, 7, 505],⟨areaIndex (0,2,8),true,(169007/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(169007/500000)⟩, ⟨areaIndex (1,3,8),false,(8303/20000)⟩, ⟨areaIndex (0,1,3),true,(601/800)⟩,
   ⟨areaIndex (0,1,2),true,(53221/250000)⟩, ⟨areaIndex (2,3,7),true,(116871/500000)⟩, ⟨areaIndex (0,2,7),true,(56903/500000)⟩,
   ⟨areaIndex (3,7,8),true,(103359/1000000)⟩, ⟨areaIndex (1,5,8),true,(199/500)⟩, ⟨areaIndex (0,7,8),true,(16401/125000)⟩,
   ⟨areaIndex (0,1,8),true,(369497/1000000)⟩, ⟨areaIndex (0,3,4),true,(171969/1000000)⟩, ⟨areaIndex (0,1,7),true,(4351/15625)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 14,[528, 8, 6],⟨areaIndex (0,3,7),true,(327567/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 23, 511],⟨areaIndex (1,2,4),true,(438367/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[55, 9, 41],⟨areaIndex (1,2,5),true,(6977/25000)⟩⟩, .regular ⟨.polynomial 36,[18, 518, 509],⟨areaIndex (1,2,8),true,(333547/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[56, 11, 18],⟨areaIndex (1,3,5),true,(823201/1000000)⟩⟩, .regular ⟨.polynomial 37,[523, 520, 11],⟨areaIndex (1,3,8),true,(289359/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 520, 53],⟨areaIndex (1,4,9),true,(402339/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 516, 27],⟨areaIndex (2,3,4),true,(485969/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[21, 57, 22],⟨areaIndex (2,3,5),true,(724853/1000000)⟩⟩, .regular ⟨.polynomial 38,[29, 15, 510],⟨areaIndex (3,4,7),true,(163237/500000)⟩⟩,
   .regular ⟨.polynomial 67,[13],⟨areaIndex (1,2,3),true,(53221/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (3,4,5),false,(275147/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(275147/1000000)⟩, ⟨areaIndex (1,2,3),true,(53221/250000)⟩, ⟨areaIndex (3,4,7),true,(163237/500000)⟩,
   ⟨areaIndex (2,3,5),true,(724853/1000000)⟩, ⟨areaIndex (2,3,4),true,(485969/1000000)⟩, ⟨areaIndex (1,4,9),true,(402339/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(289359/1000000)⟩, ⟨areaIndex (1,3,5),true,(823201/1000000)⟩, ⟨areaIndex (1,2,8),true,(333547/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(6977/25000)⟩, ⟨areaIndex (1,2,4),true,(438367/1000000)⟩, ⟨areaIndex (0,3,7),true,(327567/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(514031/1000000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (2,3,4),false,(77047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[513, 8, 542, 23, 17, 512],⟨areaIndex (0,2,8),false,(242349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[514, 9, 543, 24, 32, 12, 486],⟨areaIndex (2,5,8),false,(11137/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[515, 10, 544, 25, 26, 536],⟨areaIndex (3,4,8),true,(130237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[515, 21, 16, 22, 544, 40, 522],⟨areaIndex (4,5,7),true,(198911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[516, 31, 546, 18, 545, 41, 523],⟨areaIndex (4,5,8),true,(123069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 525, 27, 24, 38, 531, 521],⟨areaIndex (3,7,9),true,(50211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[21, 26, 535, 538, 554, 36, 51],⟨areaIndex (0,5,7),true,(54437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[22, 27, 536, 539, 541, 33],⟨areaIndex (1,4,7),true,(40213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 4, 530, 532, 8, 10],⟨areaIndex (3,4,7),false,(110781/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 524, 29, 6, 543, 1],⟨areaIndex (1,4,8),true,(102373/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(102373/500000)⟩, ⟨areaIndex (3,4,7),false,(110781/250000)⟩, ⟨areaIndex (1,4,7),true,(40213/200000)⟩,
   ⟨areaIndex (0,5,7),true,(54437/500000)⟩, ⟨areaIndex (3,7,9),true,(50211/500000)⟩, ⟨areaIndex (4,5,8),true,(123069/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(198911/1000000)⟩, ⟨areaIndex (3,4,8),true,(130237/1000000)⟩, ⟨areaIndex (2,5,8),false,(11137/25000)⟩,
   ⟨areaIndex (0,2,8),false,(242349/500000)⟩, ⟨areaIndex (2,3,4),false,(77047/125000)⟩, ⟨areaIndex (2,4,5),false,(514031/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(53221/250000)⟩, ⟨areaIndex (0,1,3),true,(601/800)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(4351/15625)⟩, ⟨areaIndex (0,1,8),true,(369497/1000000)⟩, ⟨areaIndex (0,2,3),true,(702603/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(56903/500000)⟩, ⟨areaIndex (0,3,7),true,(327567/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(54437/500000)⟩, ⟨areaIndex (1,2,3),true,(53221/250000)⟩,
   ⟨areaIndex (1,2,4),true,(438367/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(147547/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(333547/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(823201/1000000)⟩, ⟨areaIndex (1,3,8),true,(289359/1000000)⟩, ⟨areaIndex (1,3,9),true,(6743/50000)⟩,
   ⟨areaIndex (1,4,7),true,(40213/200000)⟩, ⟨areaIndex (1,4,8),true,(102373/500000)⟩, ⟨areaIndex (1,4,9),true,(402339/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(199/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(77047/125000)⟩,
   ⟨areaIndex (2,3,5),true,(724853/1000000)⟩, ⟨areaIndex (2,3,7),true,(116871/500000)⟩, ⟨areaIndex (2,3,8),true,(131427/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(47953/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(11137/25000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(163237/500000)⟩, ⟨areaIndex (3,4,8),true,(130237/1000000)⟩, ⟨areaIndex (3,7,9),true,(50211/500000)⟩,
   ⟨areaIndex (4,5,8),true,(123069/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmppmStage0
