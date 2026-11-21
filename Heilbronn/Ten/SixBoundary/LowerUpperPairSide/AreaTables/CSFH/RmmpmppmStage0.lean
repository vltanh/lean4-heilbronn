module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((48571/125000),(168467/200000)), ((152101/1000000),(589857/1000000)), ((93/250),(880671/1000000)), ((88717/200000),(907/1000)), ((152101/1000000),(880671/1000000)), ((546233/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((33143/100000),(880671/1000000)), ((127643/1000000),(151853/250000)), ((152101/1000000),(787671/1000000)), ((137539/500000),(50017/62500)), ((71/100),(1)), ((127643/1000000),(598841/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(847899/1000000)⟩, ⟨areaIndex (1,3,5),false,(985854607/1000000000)⟩, ⟨areaIndex (1,3,4),false,(847899/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(603063859283/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(179856718043/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(152101/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (847899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (985854607/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (847899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (603063859283/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179856718043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (152101/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 1 3 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 1 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 1 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 1 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 7 0 2 3 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 8 1 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 1 3 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,3,4)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,3) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 3 1 5 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 4 1 3 5 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 1 5 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 3 5 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 3 8 0 1 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 8 0 1 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 8 1 3 5 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 7 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,3,4,5)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,4,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((-1),[(3,4,8),(0,3,8)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(0,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((1),[(3,4,8),(3,4,5)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(3,5,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .fan (0,2,4) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,4,7) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,3,8) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 5 1 3 4 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 2 4 0 1 3 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 4 0 1 5 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 4 0 1 7 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 2 4 0 5 7 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 8],⟨areaIndex (3,7,8),false,(248049/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 40, 28],⟨areaIndex (0,1,7),false,(508479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 29, 25],⟨areaIndex (3,4,7),false,(475899/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 29, 25],⟨areaIndex (3,4,8),false,(475899/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 28, 47, 33, 5],⟨areaIndex (0,1,4),true,(8627/50000)⟩⟩, .regular ⟨.polynomial 5,[49, 28, 0, 32, 7],⟨areaIndex (0,1,7),true,(61821/250000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 31, 36, 35, 6],⟨areaIndex (1,2,3),true,(106721/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 30, 34, 31, 9],⟨areaIndex (1,5,7),true,(122521/500000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 35, 47, 1, 13],⟨areaIndex (2,3,7),true,(1339/12500)⟩⟩, .regular ⟨.polynomial 9,[53, 27, 46, 2, 13],⟨areaIndex (1,3,9),true,(1311/12500)⟩⟩,
   .regular ⟨.polynomial 10,[54, 24, 50, 39, 11],⟨areaIndex (0,3,4),true,(16367/125000)⟩⟩, .regular ⟨.polynomial 11,[0, 38, 50, 40, 16],⟨areaIndex (3,4,7),true,(11687/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(11687/50000)⟩, ⟨areaIndex (0,3,4),true,(16367/125000)⟩, ⟨areaIndex (1,3,9),true,(1311/12500)⟩,
   ⟨areaIndex (2,3,7),true,(1339/12500)⟩, ⟨areaIndex (1,5,7),true,(122521/500000)⟩, ⟨areaIndex (1,2,3),true,(106721/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61821/250000)⟩, ⟨areaIndex (0,1,4),true,(8627/50000)⟩, ⟨areaIndex (3,4,8),false,(475899/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(475899/1000000)⟩, ⟨areaIndex (0,1,7),false,(508479/1000000)⟩, ⟨areaIndex (3,7,8),false,(248049/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[17, 9, 1, 39, 41],⟨areaIndex (0,3,7),false,(146557/250000)⟩⟩, .regular ⟨.polynomial 12,[53, 39, 51, 41, 18],⟨areaIndex (3,5,8),true,(25693/250000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 11, 41, 28, 43],⟨areaIndex (3,5,7),false,(663571/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 22, 30, 27, 14],⟨areaIndex (2,5,7),true,(72383/500000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 32, 38, 35, 12],⟨areaIndex (1,2,8),true,(27261/250000)⟩⟩, .regular ⟨.polynomial 16,[24, 61, 28, 60, 3, 11, 2],⟨areaIndex (0,1,8),true,(148597/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 56, 25, 60, 33, 58, 5],⟨areaIndex (2,5,8),true,(18477/125000)⟩⟩, .regular ⟨.polynomial 18,[48, 53, 33, 1, 43, 57, 20],⟨areaIndex (0,4,8),true,(46917/500000)⟩⟩,
   .regular ⟨.polynomial 19,[49, 53, 43, 58, 47, 0, 17],⟨areaIndex (0,1,8),true,(1303/6250)⟩⟩, .regular ⟨.polynomial 20,[65, 29, 48, 1, 60, 43, 19],⟨areaIndex (3,4,8),true,(97561/500000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 29, 41, 57, 60, 6, 7],⟨areaIndex (0,2,8),true,(31331/200000)⟩⟩, .regular ⟨.polynomial 22,[52, 30, 46, 9, 50, 32, 20],⟨areaIndex (1,5,8),true,(107023/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(107023/500000)⟩, ⟨areaIndex (0,2,8),true,(31331/200000)⟩, ⟨areaIndex (3,4,8),true,(97561/500000)⟩,
   ⟨areaIndex (0,1,8),true,(1303/6250)⟩, ⟨areaIndex (0,4,8),true,(46917/500000)⟩, ⟨areaIndex (2,5,8),true,(18477/125000)⟩,
   ⟨areaIndex (0,1,8),true,(148597/1000000)⟩, ⟨areaIndex (1,2,8),true,(27261/250000)⟩, ⟨areaIndex (2,5,7),true,(72383/500000)⟩,
   ⟨areaIndex (3,5,7),false,(663571/1000000)⟩, ⟨areaIndex (3,5,8),true,(25693/250000)⟩, ⟨areaIndex (0,3,7),false,(146557/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[53, 30, 37, 45, 14, 32, 24],⟨areaIndex (3,7,8),true,(97823/1000000)⟩⟩, .regular ⟨.polynomial 24,[30, 28, 54],⟨areaIndex (0,1,4),false,(394771/500000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 20, 53],⟨areaIndex (0,3,7),false,(108039/200000)⟩⟩, .regular ⟨.polynomial 26,[4, 7, 43],⟨areaIndex (0,2,4),true,(343489/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[66, 61, 3],⟨areaIndex (0,3,7),true,(283823/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 51, 45],⟨areaIndex (1,2,4),true,(73761/250000)⟩⟩,
   .regular ⟨.polynomial 29,[57, 51, 5],⟨areaIndex (1,3,8),true,(283823/1000000)⟩⟩, .regular ⟨.polynomial 30,[22, 48, 19],⟨areaIndex (2,3,4),true,(21693/50000)⟩⟩,
   .regular ⟨.polynomial 31,[48, 13, 41],⟨areaIndex (2,4,5),true,(41727/125000)⟩⟩, .regular ⟨.polynomial 32,[19, 8, 40],⟨areaIndex (3,5,7),true,(58719/200000)⟩⟩,
   .regular ⟨.polynomial 33,[27],⟨areaIndex (1,2,5),true,(106721/1000000)⟩⟩, .regular ⟨.polynomial 34,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(106721/1000000)⟩, ⟨areaIndex (3,5,7),true,(58719/200000)⟩,
   ⟨areaIndex (2,4,5),true,(41727/125000)⟩, ⟨areaIndex (2,3,4),true,(21693/50000)⟩, ⟨areaIndex (1,3,8),true,(283823/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(73761/250000)⟩, ⟨areaIndex (0,3,7),true,(283823/1000000)⟩, ⟨areaIndex (0,2,4),true,(343489/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(108039/200000)⟩, ⟨areaIndex (0,1,4),false,(394771/500000)⟩, ⟨areaIndex (3,7,8),true,(97823/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(28307/50000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,4),false,(83273/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[44, 66, 10, 33, 44],⟨areaIndex (0,1,7),false,(62957/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[45, 67, 11, 34, 35, 42],⟨areaIndex (1,4,7),false,(93359/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[46, 68, 12, 35, 83, 34],⟨areaIndex (2,3,7),true,(13463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[47, 69, 13, 36, 31, 71],⟨areaIndex (3,4,7),true,(237541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[48, 12, 81, 22, 83, 71],⟨areaIndex (3,5,8),true,(103281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[17, 19, 77, 82, 80, 58, 54],⟨areaIndex (4,5,8),true,(125021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[47, 2, 68, 72, 50, 34],⟨areaIndex (0,3,7),false,(29989/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[48, 3, 69, 73, 47, 60],⟨areaIndex (3,5,7),false,(543129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 4, 64, 5, 89, 19],⟨areaIndex (0,2,7),true,(4763/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4763/31250)⟩, ⟨areaIndex (3,5,7),false,(543129/1000000)⟩, ⟨areaIndex (0,3,7),false,(29989/62500)⟩,
   ⟨areaIndex (4,5,8),true,(125021/1000000)⟩, ⟨areaIndex (3,5,8),true,(103281/1000000)⟩, ⟨areaIndex (3,4,7),true,(237541/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13463/125000)⟩, ⟨areaIndex (1,4,7),false,(93359/200000)⟩, ⟨areaIndex (0,1,7),false,(62957/125000)⟩,
   ⟨areaIndex (2,3,4),false,(83273/125000)⟩, ⟨areaIndex (2,4,5),false,(28307/50000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 5, 65, 6, 9],⟨areaIndex (3,4,7),false,(11637/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 6, 66, 7, 11, 12],⟨areaIndex (4,5,7),false,(87659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 57, 25, 6, 92, 91, 2],⟨areaIndex (0,2,8),true,(207207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,3, false⟩,[1, 58, 59, 6, 40, 91, 5],⟨areaIndex (0,3,8),false,(45737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 59, 60, 7, 22, 17, 83],⟨areaIndex (1,2,8),true,(69391/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[3, 60, 61, 8, 82, 81, 80],⟨areaIndex (1,3,8),true,(348047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[4, 61, 62, 9, 77, 46],⟨areaIndex (1,7,8),true,(55597/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 62, 63, 10, 18, 6],⟨areaIndex (3,4,8),false,(332873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[6, 63, 64, 11, 70, 9],⟨areaIndex (3,5,8),false,(73227/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[7, 64, 65, 12, 14, 23],⟨areaIndex (3,7,8),true,(112699/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[91, 3],⟨areaIndex (0,1,3),true,(177761/250000)⟩⟩, .regular ⟨.polynomial 0,[1, 67],⟨areaIndex (1,3,4),true,(712549/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(712549/1000000)⟩, ⟨areaIndex (0,1,3),true,(177761/250000)⟩, ⟨areaIndex (3,7,8),true,(112699/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(73227/250000)⟩, ⟨areaIndex (3,4,8),false,(332873/1000000)⟩, ⟨areaIndex (1,7,8),true,(55597/500000)⟩,
   ⟨areaIndex (1,3,8),true,(348047/1000000)⟩, ⟨areaIndex (1,2,8),true,(69391/500000)⟩, ⟨areaIndex (0,3,8),false,(45737/200000)⟩,
   ⟨areaIndex (0,2,8),true,(207207/1000000)⟩, ⟨areaIndex (4,5,7),false,(87659/200000)⟩, ⟨areaIndex (3,4,7),false,(11637/25000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[5, 67],⟨areaIndex (1,3,5),true,(177761/250000)⟩⟩, .regular ⟨.polynomial 38,[66, 99, 7],⟨areaIndex (0,1,8),false,(54929/125000)⟩⟩,
   .regular ⟨.polynomial 39,[100, 95, 4],⟨areaIndex (0,3,7),true,(298699/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 85, 79],⟨areaIndex (1,2,4),true,(162391/500000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 9, 72],⟨areaIndex (1,4,7),true,(148597/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 82, 22],⟨areaIndex (2,3,4),true,(87649/200000)⟩⟩,
   .regular ⟨.polynomial 43,[82, 47, 21],⟨areaIndex (2,4,5),true,(365837/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 9, 74],⟨areaIndex (3,5,7),true,(15449/50000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 76, 75],⟨areaIndex (4,5,7),true,(311021/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 105, 112, 58, 43],⟨areaIndex (0,3,5),true,(12397/125000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 60, 100, 10, 70],⟨areaIndex (1,2,3),true,(14791/125000)⟩⟩, .regular ⟨.polynomial 7,[10, 6, 98, 95, 73],⟨areaIndex (1,5,7),true,(66477/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(66477/250000)⟩, ⟨areaIndex (1,2,3),true,(14791/125000)⟩, ⟨areaIndex (0,3,5),true,(12397/125000)⟩,
   ⟨areaIndex (4,5,7),true,(311021/1000000)⟩, ⟨areaIndex (3,5,7),true,(15449/50000)⟩, ⟨areaIndex (2,4,5),true,(365837/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(87649/200000)⟩, ⟨areaIndex (1,4,7),true,(148597/500000)⟩, ⟨areaIndex (1,2,4),true,(162391/500000)⟩,
   ⟨areaIndex (0,3,7),true,(298699/1000000)⟩, ⟨areaIndex (0,1,8),false,(54929/125000)⟩, ⟨areaIndex (1,3,5),true,(177761/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[114, 99, 9, 1, 77],⟨areaIndex (2,3,7),true,(22689/200000)⟩⟩, .regular ⟨.polynomial 10,[14, 87, 3, 13, 74],⟨areaIndex (0,3,4),true,(138757/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[0, 101, 11, 14, 79],⟨areaIndex (3,4,7),true,(51277/200000)⟩⟩, .regular ⟨.polynomial 47,[15, 6, 34, 38, 26],⟨areaIndex (1,4,5),true,(169241/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[117, 90, 112, 96, 38],⟨areaIndex (0,3,5),true,(404/3125)⟩⟩, .regular ⟨.polynomial 14,[4, 84, 92, 9, 76],⟨areaIndex (2,5,7),true,(79189/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 85, 10, 86, 28],⟨areaIndex (3,7,8),true,(59981/500000)⟩⟩, .regular ⟨.polynomial 50,[117, 55, 113, 25, 17],⟨areaIndex (3,5,8),true,(118959/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[26, 88, 102, 1, 24],⟨areaIndex (1,7,8),true,(26151/200000)⟩⟩, .regular ⟨.polynomial 52,[9, 119, 88, 22, 0, 4, 35],⟨areaIndex (1,5,8),true,(224583/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 120, 89, 124, 97, 5, 36],⟨areaIndex (2,5,8),true,(95133/500000)⟩⟩, .regular ⟨.polynomial 53,[22, 100, 15, 19, 110, 16, 44],⟨areaIndex (1,5,7),true,(300969/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(300969/1000000)⟩, ⟨areaIndex (2,5,8),true,(95133/500000)⟩, ⟨areaIndex (1,5,8),true,(224583/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26151/200000)⟩, ⟨areaIndex (3,5,8),true,(118959/1000000)⟩, ⟨areaIndex (3,7,8),true,(59981/500000)⟩,
   ⟨areaIndex (2,5,7),true,(79189/500000)⟩, ⟨areaIndex (0,3,5),true,(404/3125)⟩, ⟨areaIndex (1,4,5),true,(169241/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(51277/200000)⟩, ⟨areaIndex (0,3,4),true,(138757/1000000)⟩, ⟨areaIndex (2,3,7),true,(22689/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[0, 100, 91, 20, 2, 101, 46],⟨areaIndex (1,7,8),true,(34921/250000)⟩⟩, .regular ⟨.polynomial 55,[17, 101, 92, 19, 5, 102, 47],⟨areaIndex (3,7,8),true,(8893/62500)⟩⟩,
   .regular ⟨.polynomial 56,[10, 124, 122, 32, 129, 64, 29],⟨areaIndex (0,1,4),true,(113097/500000)⟩⟩, .regular ⟨.polynomial 57,[28, 42, 10, 109, 130, 65, 88],⟨areaIndex (0,4,8),true,(120773/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 96, 115, 0, 25, 110, 32],⟨areaIndex (0,1,7),true,(6317/20000)⟩⟩, .regular ⟨.polynomial 20,[30, 97, 116, 1, 26, 111, 49],⟨areaIndex (3,4,8),true,(208749/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 98, 22, 112, 117, 45, 34],⟨areaIndex (1,5,7),true,(319909/1000000)⟩⟩, .regular ⟨.polynomial 59,[133, 98, 14, 106, 132, 5, 55],⟨areaIndex (0,7,8),true,(19801/200000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 3, 119],⟨areaIndex (0,3,7),false,(471629/1000000)⟩⟩, .regular ⟨.polynomial 26,[42, 5, 109],⟨areaIndex (0,2,4),true,(21049/50000)⟩⟩,
   .regular ⟨.polynomial 27,[132, 2, 8],⟨areaIndex (0,3,7),true,(334293/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 3, 103],⟨areaIndex (0,4,7),true,(156389/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(156389/500000)⟩, ⟨areaIndex (0,3,7),true,(334293/1000000)⟩, ⟨areaIndex (0,2,4),true,(21049/50000)⟩,
   ⟨areaIndex (0,3,7),false,(471629/1000000)⟩, ⟨areaIndex (0,7,8),true,(19801/200000)⟩, ⟨areaIndex (1,5,7),true,(319909/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(208749/1000000)⟩, ⟨areaIndex (0,1,7),true,(6317/20000)⟩, ⟨areaIndex (0,4,8),true,(120773/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(113097/500000)⟩, ⟨areaIndex (3,7,8),true,(8893/62500)⟩, ⟨areaIndex (1,7,8),true,(34921/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[36, 97, 59],⟨areaIndex (1,4,5),false,(289653/500000)⟩⟩, .regular ⟨.polynomial 29,[124, 12, 11],⟨areaIndex (1,3,8),true,(93743/250000)⟩⟩,
   .regular ⟨.polynomial 62,[120, 13, 106],⟨areaIndex (1,4,7),true,(81421/250000)⟩⟩, .regular ⟨.polynomial 30,[26, 116, 24],⟨areaIndex (2,3,4),true,(46283/100000)⟩⟩,
   .regular ⟨.polynomial 31,[116, 17, 55],⟨areaIndex (2,4,5),true,(408287/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 15, 108],⟨areaIndex (3,5,7),true,(354247/1000000)⟩⟩,
   .support 63 ⟨areaIndex (3,4,8), areaIndex (0,3,8), areaIndex (0,3,4), (1023/1000)⟩ [12, 50] ⟨areaIndex (0,3,4),true,(40521/250000)⟩, .support 64 ⟨areaIndex (3,4,8), areaIndex (3,4,5), areaIndex (3,5,8), (1023/1000)⟩ [13, 66] ⟨areaIndex (3,5,8),true,(146307/1000000)⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (2,4,5),false,(53717/100000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,4),false,(591713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[111, 133, 11, 17, 111],⟨areaIndex (0,1,7),false,(226593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[112, 134, 12, 18, 20, 109],⟨areaIndex (1,4,7),false,(16501/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(16501/40000)⟩, ⟨areaIndex (0,1,7),false,(226593/500000)⟩, ⟨areaIndex (2,3,4),false,(591713/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(53717/100000)⟩, ⟨areaIndex (3,5,8),true,(146307/1000000)⟩, ⟨areaIndex (0,3,4),true,(40521/250000)⟩,
   ⟨areaIndex (3,5,7),true,(354247/1000000)⟩, ⟨areaIndex (2,4,5),true,(408287/1000000)⟩, ⟨areaIndex (2,3,4),true,(46283/100000)⟩,
   ⟨areaIndex (1,4,7),true,(81421/250000)⟩, ⟨areaIndex (1,3,8),true,(93743/250000)⟩, ⟨areaIndex (1,4,5),false,(289653/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[113, 135, 13, 19, 151, 109],⟨areaIndex (1,5,7),false,(311/625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[114, 136, 14, 20, 151, 38],⟨areaIndex (2,3,7),true,(118229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[115, 137, 15, 21, 7, 50],⟨areaIndex (3,4,7),true,(57531/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[18, 25, 19, 149, 147, 125, 42],⟨areaIndex (4,5,8),true,(135991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[114, 1, 13, 139, 155, 35, 148],⟨areaIndex (0,5,7),true,(21387/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[115, 2, 14, 140, 114, 127],⟨areaIndex (3,5,7),false,(9777/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[116, 24, 136, 16, 157, 37, 150],⟨areaIndex (0,5,8),true,(96979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,4, true⟩,[7, 123, 30, 137, 28, 19],⟨areaIndex (0,4,8),true,(60753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[8, 124, 31, 138, 8],⟨areaIndex (1,7,8),false,(9061/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 6, 134, 7, 159, 23],⟨areaIndex (0,2,7),true,(193191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[12, 7, 135, 8, 12],⟨areaIndex (3,4,7),false,(95121/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 8, 136, 9, 14, 82],⟨areaIndex (4,5,7),false,(196753/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(196753/500000)⟩, ⟨areaIndex (3,4,7),false,(95121/250000)⟩, ⟨areaIndex (0,2,7),true,(193191/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(9061/40000)⟩, ⟨areaIndex (0,4,8),true,(60753/500000)⟩, ⟨areaIndex (0,5,8),true,(96979/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(9777/20000)⟩, ⟨areaIndex (0,5,7),true,(21387/200000)⟩, ⟨areaIndex (4,5,8),true,(135991/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(57531/200000)⟩, ⟨areaIndex (2,3,7),true,(118229/1000000)⟩, ⟨areaIndex (1,5,7),false,(311/625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[6, 127, 34, 16, 162, 161, 2],⟨areaIndex (0,2,8),true,(237321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[1, 128, 129, 9, 25, 8],⟨areaIndex (0,7,8),true,(99193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 129, 130, 10, 25, 13],⟨areaIndex (1,5,8),false,(207079/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[3, 130, 131, 11, 24, 32],⟨areaIndex (1,7,8),true,(152577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 131, 132, 12, 87, 5],⟨areaIndex (3,4,8),false,(272959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[5, 132, 133, 13, 14, 23],⟨areaIndex (3,7,8),true,(30341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[6, 133, 134, 14, 6],⟨areaIndex (4,5,8),false,(103753/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 3],⟨areaIndex (0,1,3),true,(37931/50000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 136],⟨areaIndex (1,3,4),true,(150311/200000)⟩⟩, .regular ⟨.polynomial 65,[8, 13, 145],⟨areaIndex (0,2,4),true,(451827/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[168, 8, 4],⟨areaIndex (0,3,7),true,(171949/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 9, 139],⟨areaIndex (0,4,7),true,(313699/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(313699/1000000)⟩, ⟨areaIndex (0,3,7),true,(171949/500000)⟩, ⟨areaIndex (0,2,4),true,(451827/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(150311/200000)⟩, ⟨areaIndex (0,1,3),true,(37931/50000)⟩, ⟨areaIndex (4,5,8),false,(103753/500000)⟩,
   ⟨areaIndex (3,7,8),true,(30341/200000)⟩, ⟨areaIndex (3,4,8),false,(272959/1000000)⟩, ⟨areaIndex (1,7,8),true,(152577/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(207079/500000)⟩, ⟨areaIndex (0,7,8),true,(99193/1000000)⟩, ⟨areaIndex (0,2,8),true,(237321/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 67,[159, 8, 6],⟨areaIndex (1,3,8),true,(198641/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 150, 22],⟨areaIndex (2,3,4),true,(124721/250000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 8, 141],⟨areaIndex (3,5,7),true,(97753/250000)⟩⟩, .regular ⟨.polynomial 45,[23, 143, 142],⟨areaIndex (4,5,7),true,(321991/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 150, 59, 7, 137],⟨areaIndex (0,3,4),true,(170119/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 164, 6, 8, 142],⟨areaIndex (3,4,7),true,(311511/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 3, 165, 152, 19],⟨areaIndex (1,3,5),true,(397541/500000)⟩⟩, .regular ⟨.polynomial 68,[10, 155, 161, 5, 14],⟨areaIndex (1,2,4),true,(426037/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 148, 162, 2, 15],⟨areaIndex (1,4,7),true,(362197/1000000)⟩⟩, .regular ⟨.polynomial 69,[12, 149, 163, 3, 33],⟨areaIndex (3,4,8),true,(119829/500000)⟩⟩,
   .regular ⟨.polynomial 70,[185, 156, 178, 3, 45],⟨areaIndex (0,3,5),true,(142569/1000000)⟩⟩, .regular ⟨.polynomial 71,[12, 2, 11, 170, 24],⟨areaIndex (0,1,7),true,(80809/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(80809/200000)⟩, ⟨areaIndex (0,3,5),true,(142569/1000000)⟩, ⟨areaIndex (3,4,8),true,(119829/500000)⟩,
   ⟨areaIndex (1,4,7),true,(362197/1000000)⟩, ⟨areaIndex (1,2,4),true,(426037/1000000)⟩, ⟨areaIndex (1,3,5),true,(397541/500000)⟩,
   ⟨areaIndex (3,4,7),true,(311511/1000000)⟩, ⟨areaIndex (0,3,4),true,(170119/1000000)⟩, ⟨areaIndex (4,5,7),true,(321991/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(97753/250000)⟩, ⟨areaIndex (2,3,4),true,(124721/250000)⟩, ⟨areaIndex (1,3,8),true,(198641/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 72,[0, 151, 31, 20, 35],⟨areaIndex (0,7,8),true,(108303/1000000)⟩⟩, .regular ⟨.polynomial 73,[172, 9, 4, 10, 26],⟨areaIndex (1,5,7),true,(450921/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[173, 10, 5, 11, 37],⟨areaIndex (3,4,7),true,(43099/125000)⟩⟩, .regular ⟨.polynomial 74,[30, 28, 174, 155, 6],⟨areaIndex (3,7,8),false,(214083/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[7, 155, 2, 156, 28],⟨areaIndex (1,7,8),true,(192169/1000000)⟩⟩, .regular ⟨.polynomial 76,[187, 0, 4, 16, 1],⟨areaIndex (0,1,8),true,(142231/500000)⟩⟩,
   .regular ⟨.polynomial 77,[0, 157, 35, 1, 27],⟨areaIndex (0,7,8),true,(54437/500000)⟩⟩, .regular ⟨.polynomial 78,[189, 159, 0, 9, 3],⟨areaIndex (0,4,8),true,(4057/25000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 159, 37, 160, 25],⟨areaIndex (0,7,8),true,(58097/500000)⟩⟩, .regular ⟨.polynomial 80,[6, 196, 12, 10, 180, 189, 155],⟨areaIndex (0,5,7),true,(108919/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 1, 13, 192, 181, 2, 35],⟨areaIndex (0,1,8),true,(89427/250000)⟩⟩, .regular ⟨.polynomial 81,[48, 49, 27, 172, 24, 15, 182],⟨areaIndex (0,2,4),false,(549367/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(549367/1000000)⟩, ⟨areaIndex (0,1,8),true,(89427/250000)⟩, ⟨areaIndex (0,5,7),true,(108919/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(58097/500000)⟩, ⟨areaIndex (0,4,8),true,(4057/25000)⟩, ⟨areaIndex (0,7,8),true,(54437/500000)⟩,
   ⟨areaIndex (0,1,8),true,(142231/500000)⟩, ⟨areaIndex (1,7,8),true,(192169/1000000)⟩, ⟨areaIndex (3,7,8),false,(214083/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(43099/125000)⟩, ⟨areaIndex (1,5,7),true,(450921/1000000)⟩, ⟨areaIndex (0,7,8),true,(108303/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 81,[28, 173, 183, 26, 25, 16, 50],⟨areaIndex (0,1,7),true,(87571/200000)⟩⟩, .regular ⟨.polynomial 82,[48, 1, 200, 174, 3, 17, 0],⟨areaIndex (2,4,5),false,(124649/250000)⟩⟩,
   .regular ⟨.polynomial 83,[1, 174, 5, 18, 3, 175, 41],⟨areaIndex (0,2,4),true,(10903/20000)⟩⟩, .regular ⟨.polynomial 83,[42, 3, 2, 175, 4, 176, 19],⟨areaIndex (0,7,8),false,(29609/250000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 2, 167, 1, 45, 177, 176],⟨areaIndex (0,5,7),false,(0)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(0)⟩, ⟨areaIndex (0,7,8),false,(29609/250000)⟩, ⟨areaIndex (0,2,4),true,(10903/20000)⟩,
   ⟨areaIndex (2,4,5),false,(124649/250000)⟩, ⟨areaIndex (0,1,7),true,(87571/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (0,5,7)) (low := (108919/1000000))
    (high := (0)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmppmStage0
