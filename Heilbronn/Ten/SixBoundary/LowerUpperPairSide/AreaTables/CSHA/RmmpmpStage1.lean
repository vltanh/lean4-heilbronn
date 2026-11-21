module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((388227/1000000),(5867/10000)), ((15337/50000),(589857/1000000)), ((94073/200000),(87253/100000)), ((759689/1000000),(907/1000)), ((15337/50000),(688843/1000000)), ((801527/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16459/31250),(6147/8000)), ((63911/250000),(55741/100000)), ((111327/500000),(539941/1000000)), ((79001/200000),(335121/500000)), ((51293/62500),(1)), ((15039/50000),(710513/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(191251211/200000000)⟩, ⟨areaIndex (2,3,4),false,(5424343/8000000)⟩, ⟨areaIndex (1,4,5),false,(688843/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(3760568631/8000000000)⟩, ⟨areaIndex (0,3,5),false,(611773/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(866171359/1000000000)⟩, ⟨areaIndex (0,1,9),false,(659731964741/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(360858586461/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(7756311971/10000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(15337/50000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(388424281417/500000000000)⟩, ⟨areaIndex (1,3,4),true,(160181349/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(214827/1000000)⟩, ⟨areaIndex (0,3,4),true,(1926635871/10000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(7108259413/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191251211/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (5424343/8000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (688843/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (3760568631/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (611773/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (866171359/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (659731964741/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (360858586461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (7756311971/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (15337/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (388424281417/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (160181349/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (214827/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1926635871/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (7108259413/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 1 2 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 1 2 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 8 1 3 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 0 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 1 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 0 1 2 3

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 8 0 1 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 1 2 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 8 0 1 2 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 0 1 2 3

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,5,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,3,5,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 29],⟨areaIndex (1,7,8),false,(87891/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 33, 24],⟨areaIndex (0,1,7),false,(25227/62500)⟩⟩,
   .regular ⟨.polynomial 1,[11, 38, 25],⟨areaIndex (0,3,7),false,(5689/10000)⟩⟩, .regular ⟨.polynomial 2,[3, 19, 17],⟨areaIndex (3,5,7),false,(584257/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[43, 37, 41, 39, 13],⟨areaIndex (0,2,5),true,(10897/100000)⟩⟩, .regular ⟨.polynomial 4,[43, 34, 41, 36, 2],⟨areaIndex (0,1,8),true,(66021/500000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 27, 44, 32, 13],⟨areaIndex (1,2,3),true,(5547/50000)⟩⟩, .regular ⟨.polynomial 6,[46, 24, 44, 33, 14],⟨areaIndex (1,2,5),true,(5547/50000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 26, 35, 27, 7],⟨areaIndex (1,2,4),true,(19681/200000)⟩⟩, .regular ⟨.polynomial 8,[44, 23, 4, 25, 9],⟨areaIndex (0,2,7),true,(213081/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[44, 33, 42, 35, 19],⟨areaIndex (3,4,7),true,(138337/1000000)⟩⟩, .regular ⟨.polynomial 10,[44, 34, 43, 35, 20],⟨areaIndex (3,5,7),true,(76299/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(76299/250000)⟩, ⟨areaIndex (3,4,7),true,(138337/1000000)⟩, ⟨areaIndex (0,2,7),true,(213081/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(19681/200000)⟩, ⟨areaIndex (1,2,5),true,(5547/50000)⟩, ⟨areaIndex (1,2,3),true,(5547/50000)⟩,
   ⟨areaIndex (0,1,8),true,(66021/500000)⟩, ⟨areaIndex (0,2,5),true,(10897/100000)⟩, ⟨areaIndex (3,5,7),false,(584257/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(5689/10000)⟩, ⟨areaIndex (0,1,7),false,(25227/62500)⟩, ⟨areaIndex (1,7,8),false,(87891/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[45, 34, 43, 36, 21],⟨areaIndex (3,5,8),true,(8521/50000)⟩⟩, .regular ⟨.polynomial 12,[5, 0, 37, 26, 13],⟨areaIndex (1,5,8),true,(95323/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 24, 43, 28, 17],⟨areaIndex (2,7,8),true,(48677/500000)⟩⟩, .regular ⟨.polynomial 14,[47, 25, 44, 3, 18],⟨areaIndex (3,7,8),true,(57789/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 26, 45, 2, 15],⟨areaIndex (0,5,8),true,(12029/100000)⟩⟩, .regular ⟨.polynomial 16,[39, 27, 3, 1, 16],⟨areaIndex (3,5,8),true,(52571/250000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 50, 33, 56, 46, 52, 24],⟨areaIndex (1,4,7),true,(126897/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 51, 33, 57, 47, 52, 25],⟨areaIndex (1,5,7),true,(141171/500000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 49, 0, 51, 43, 3, 16],⟨areaIndex (0,1,8),true,(37549/200000)⟩⟩, .regular ⟨.polynomial 20,[31, 59, 50, 45, 4, 44, 24],⟨areaIndex (1,3,8),true,(157397/500000)⟩⟩,
   .regular ⟨.polynomial 21,[60, 36, 45, 17, 54, 14, 22],⟨areaIndex (0,1,7),true,(245449/1000000)⟩⟩, .regular ⟨.polynomial 22,[62, 5, 16, 6, 61, 36, 29],⟨areaIndex (1,5,8),true,(56249/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(56249/500000)⟩, ⟨areaIndex (0,1,7),true,(245449/1000000)⟩, ⟨areaIndex (1,3,8),true,(157397/500000)⟩,
   ⟨areaIndex (0,1,8),true,(37549/200000)⟩, ⟨areaIndex (1,5,7),true,(141171/500000)⟩, ⟨areaIndex (1,4,7),true,(126897/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(52571/250000)⟩, ⟨areaIndex (0,5,8),true,(12029/100000)⟩, ⟨areaIndex (3,7,8),true,(57789/500000)⟩,
   ⟨areaIndex (2,7,8),true,(48677/500000)⟩, ⟨areaIndex (1,5,8),true,(95323/1000000)⟩, ⟨areaIndex (3,5,8),true,(8521/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62, 34, 47, 7, 56, 0, 22],⟨areaIndex (3,5,8),true,(13269/50000)⟩⟩, .regular ⟨.polynomial 24,[64, 35, 17, 54, 62, 10, 24],⟨areaIndex (0,2,5),true,(159403/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 3, 49],⟨areaIndex (0,3,7),false,(437183/1000000)⟩⟩, .regular ⟨.polynomial 26,[58, 56, 11],⟨areaIndex (0,3,7),true,(150789/500000)⟩⟩,
   .regular ⟨.polynomial 27,[51, 9, 17],⟨areaIndex (1,3,4),true,(179117/500000)⟩⟩, .regular ⟨.polynomial 28,[42, 14, 39],⟨areaIndex (2,5,7),true,(141677/500000)⟩⟩,
   .regular ⟨.polynomial 29,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[40, 54, 3, 8, 40],⟨areaIndex (0,1,7),false,(190527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[41, 55, 4, 9, 71, 38],⟨areaIndex (0,2,7),false,(194687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[42, 56, 5, 10, 41, 37],⟨areaIndex (0,5,7),false,(440861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[43, 57, 6, 11, 69, 27],⟨areaIndex (2,3,7),true,(126347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[44, 58, 7, 12, 69, 6],⟨areaIndex (3,4,7),true,(40597/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(40597/250000)⟩, ⟨areaIndex (2,3,7),true,(126347/1000000)⟩, ⟨areaIndex (0,5,7),false,(440861/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(194687/500000)⟩, ⟨areaIndex (0,1,7),false,(190527/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,5,7),true,(141677/500000)⟩, ⟨areaIndex (1,3,4),true,(179117/500000)⟩, ⟨areaIndex (0,3,7),true,(150789/500000)⟩,
   ⟨areaIndex (0,3,7),false,(437183/1000000)⟩, ⟨areaIndex (0,2,5),true,(159403/1000000)⟩, ⟨areaIndex (3,5,8),true,(13269/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[45, 59, 8, 13, 69, 60],⟨areaIndex (3,5,7),true,(327809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[46, 15, 68, 16, 67, 57, 48],⟨areaIndex (4,5,8),true,(118627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[11, 22, 67, 69, 77, 31, 66],⟨areaIndex (1,2,8),true,(6051/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[5, 49, 68, 22, 47, 7],⟨areaIndex (0,1,8),false,(296411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[6, 50, 69, 23, 78, 64, 63],⟨areaIndex (1,3,8),true,(364039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,7, true⟩,[7, 51, 70, 24, 13, 4],⟨areaIndex (3,7,8),true,(132769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 4, 18, 60, 70, 57, 12],⟨areaIndex (2,7,8),true,(118699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[44, 7, 58, 8, 4, 2, 61],⟨areaIndex (1,7,8),true,(131089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 7, 14, 9, 83, 82, 81],⟨areaIndex (0,1,7),true,(280757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 8, 15, 10, 14],⟨areaIndex (3,5,7),false,(497299/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[75, 2],⟨areaIndex (0,1,3),true,(730939/1000000)⟩⟩, .regular ⟨.polynomial 30,[76, 4],⟨areaIndex (0,2,3),true,(718549/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(718549/1000000)⟩, ⟨areaIndex (0,1,3),true,(730939/1000000)⟩, ⟨areaIndex (3,5,7),false,(497299/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(280757/1000000)⟩, ⟨areaIndex (1,7,8),true,(131089/1000000)⟩, ⟨areaIndex (2,7,8),true,(118699/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(132769/1000000)⟩, ⟨areaIndex (1,3,8),true,(364039/1000000)⟩, ⟨areaIndex (0,1,8),false,(296411/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(6051/62500)⟩, ⟨areaIndex (4,5,8),true,(118627/1000000)⟩, ⟨areaIndex (3,5,7),true,(327809/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[57, 3, 71],⟨areaIndex (0,3,7),false,(643/1600)⟩⟩, .regular ⟨.polynomial 31,[80, 78, 7],⟨areaIndex (0,3,7),true,(318769/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 6, 60],⟨areaIndex (1,5,7),true,(336587/1000000)⟩⟩, .regular ⟨.polynomial 33,[64, 8, 61],⟨areaIndex (2,5,7),true,(304699/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 81, 7, 83, 3],⟨areaIndex (0,1,8),true,(234121/1000000)⟩⟩, .regular ⟨.polynomial 5,[92, 74, 6, 79, 60],⟨areaIndex (1,2,3),true,(116147/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[93, 66, 28, 80, 59],⟨areaIndex (1,2,5),true,(2859/25000)⟩⟩, .regular ⟨.polynomial 8,[7, 3, 29, 20, 24],⟨areaIndex (0,2,7),true,(52719/200000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 31, 80, 69, 25],⟨areaIndex (1,5,8),true,(22623/200000)⟩⟩, .regular ⟨.polynomial 35,[1, 80, 7, 85, 25],⟨areaIndex (2,3,7),true,(142131/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 68, 87, 7, 57],⟨areaIndex (0,5,7),true,(163307/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 7, 0, 1, 13],⟨areaIndex (0,2,7),true,(14433/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(14433/50000)⟩, ⟨areaIndex (0,5,7),true,(163307/500000)⟩, ⟨areaIndex (2,3,7),true,(142131/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(22623/200000)⟩, ⟨areaIndex (0,2,7),true,(52719/200000)⟩, ⟨areaIndex (1,2,5),true,(2859/25000)⟩,
   ⟨areaIndex (1,2,3),true,(116147/1000000)⟩, ⟨areaIndex (0,1,8),true,(234121/1000000)⟩, ⟨areaIndex (2,5,7),true,(304699/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(336587/1000000)⟩, ⟨areaIndex (0,3,7),true,(318769/1000000)⟩, ⟨areaIndex (0,3,7),false,(643/1600)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[10, 8, 1, 2, 27],⟨areaIndex (3,5,7),true,(36867/100000)⟩⟩, .regular ⟨.polynomial 13,[1, 71, 90, 9, 27],⟨areaIndex (2,7,8),true,(125169/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 72, 91, 1, 28],⟨areaIndex (3,7,8),true,(29003/200000)⟩⟩, .regular ⟨.polynomial 38,[91, 0, 86, 1, 62],⟨areaIndex (2,3,7),true,(4467/31250)⟩⟩,
   .regular ⟨.polynomial 39,[95, 20, 93, 23, 24],⟨areaIndex (3,7,8),true,(38837/250000)⟩⟩, .regular ⟨.polynomial 15,[12, 75, 94, 8, 64],⟨areaIndex (0,5,8),true,(18371/100000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 14, 89, 40, 16, 11, 35],⟨areaIndex (0,1,7),true,(302089/1000000)⟩⟩, .regular ⟨.polynomial 40,[106, 77, 95, 1, 0, 80, 34],⟨areaIndex (1,5,8),true,(138243/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[107, 3, 14, 97, 21, 6, 74],⟨areaIndex (1,7,8),true,(16847/125000)⟩⟩, .regular ⟨.polynomial 26,[100, 98, 4],⟨areaIndex (0,3,7),true,(85337/250000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 99, 80],⟨areaIndex (0,5,7),true,(36971/100000)⟩⟩, .regular ⟨.polynomial 43,[3, 2, 81],⟨areaIndex (1,5,7),true,(366019/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(366019/1000000)⟩, ⟨areaIndex (0,5,7),true,(36971/100000)⟩, ⟨areaIndex (0,3,7),true,(85337/250000)⟩,
   ⟨areaIndex (1,7,8),true,(16847/125000)⟩, ⟨areaIndex (1,5,8),true,(138243/1000000)⟩, ⟨areaIndex (0,1,7),true,(302089/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18371/100000)⟩, ⟨areaIndex (3,7,8),true,(38837/250000)⟩, ⟨areaIndex (2,3,7),true,(4467/31250)⟩,
   ⟨areaIndex (3,7,8),true,(29003/200000)⟩, ⟨areaIndex (2,7,8),true,(125169/1000000)⟩, ⟨areaIndex (3,5,7),true,(36867/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[41, 8, 20],⟨areaIndex (3,5,7),false,(459357/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(459357/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,1,3), 7,5,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,1,3),false,(7756311971/10000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(85337/250000)⟩,
   ⟨areaIndex (0,1,7),true,(302089/1000000)⟩, ⟨areaIndex (0,5,7),true,(36971/100000)⟩, ⟨areaIndex (1,5,7),true,(366019/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(459357/1000000)⟩]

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
  have hsub : zeroInputs.all (state6.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-25520580417353/7756311971000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpmpStage1
