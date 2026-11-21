module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73251/250000)), ((21139/200000),(35261/62500)), ((52887/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(5029/8000)), ((21469/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170127/500000),(907/1000)), ((78403/250000),(875357/1000000)), ((1443/10000),(645551/1000000)), ((441581/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(72619/125000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,5),false,(120081509/125000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,3),false,(9990715739/15625000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (120081509/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (9990715739/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15321410737/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 0 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 8 0 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 2 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,7,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,4,7) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 4 3 5 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 0 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,4,5,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 10],⟨areaIndex (3,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 31, 30],⟨areaIndex (3,4,7),false,(476841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 32, 18],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 28, 37, 30, 10],⟨areaIndex (1,2,5),true,(114467/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 26, 30, 28, 8],⟨areaIndex (2,5,9),true,(108339/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 21, 35, 29, 10],⟨areaIndex (2,3,7),true,(151041/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 20, 37, 28, 7],⟨areaIndex (0,3,9),true,(122141/500000)⟩⟩, .regular ⟨.polynomial 7,[39, 23, 37, 24, 12],⟨areaIndex (3,4,7),true,(114911/500000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 22, 1, 24, 13],⟨areaIndex (3,7,9),true,(9423/62500)⟩⟩, .regular ⟨.polynomial 9,[43, 33, 40, 5, 12],⟨areaIndex (0,2,5),true,(145411/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 24, 41, 5, 11],⟨areaIndex (0,5,9),true,(36663/200000)⟩⟩, .regular ⟨.polynomial 11,[7, 25, 36, 6, 12],⟨areaIndex (1,5,9),true,(503/3125)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(503/3125)⟩, ⟨areaIndex (0,5,9),true,(36663/200000)⟩, ⟨areaIndex (0,2,5),true,(145411/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(9423/62500)⟩, ⟨areaIndex (3,4,7),true,(114911/500000)⟩, ⟨areaIndex (0,3,9),true,(122141/500000)⟩,
   ⟨areaIndex (2,3,7),true,(151041/1000000)⟩, ⟨areaIndex (2,5,9),true,(108339/1000000)⟩, ⟨areaIndex (1,2,5),true,(114467/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (3,4,7),false,(476841/1000000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 20, 3, 21, 11],⟨areaIndex (5,7,9),true,(160521/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 22, 31, 28, 12],⟨areaIndex (2,5,8),true,(2171/15625)⟩⟩,
   .regular ⟨.polynomial 14,[40, 28, 2, 36, 16],⟨areaIndex (2,5,9),true,(112951/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 45, 27, 48, 35, 46, 21],⟨areaIndex (2,5,7),true,(187177/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 26, 32, 44, 46, 27, 13],⟨areaIndex (3,4,8),true,(1951/10000)⟩⟩, .regular ⟨.polynomial 17,[49, 26, 46, 32, 47, 28, 15],⟨areaIndex (0,5,8),true,(41581/200000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 26, 7, 31, 11, 27, 18],⟨areaIndex (0,7,8),true,(64063/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 27, 4, 32, 41, 28, 19],⟨areaIndex (2,7,8),true,(51403/500000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 1, 30],⟨areaIndex (0,4,7),true,(157063/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 41, 13],⟨areaIndex (2,3,4),true,(473863/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 8, 33],⟨areaIndex (2,4,5),true,(20309/62500)⟩⟩, .regular ⟨.polynomial 23,[36, 14, 31],⟨areaIndex (3,8,9),true,(5262/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(5262/15625)⟩, ⟨areaIndex (2,4,5),true,(20309/62500)⟩, ⟨areaIndex (2,3,4),true,(473863/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(157063/500000)⟩, ⟨areaIndex (2,7,8),true,(51403/500000)⟩, ⟨areaIndex (0,7,8),true,(64063/500000)⟩,
   ⟨areaIndex (0,5,8),true,(41581/200000)⟩, ⟨areaIndex (3,4,8),true,(1951/10000)⟩, ⟨areaIndex (2,5,7),true,(187177/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(112951/1000000)⟩, ⟨areaIndex (2,5,8),true,(2171/15625)⟩, ⟨areaIndex (5,7,9),true,(160521/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(526137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(42191/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[33, 19, 6, 57, 32, 44],⟨areaIndex (3,5,7),false,(111953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 20, 48, 22, 1],⟨areaIndex (3,4,7),false,(86203/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 21, 49, 23, 3, 4],⟨areaIndex (4,5,7),false,(378089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, true⟩,[2, 39, 43, 45, 60, 27],⟨areaIndex (0,7,8),false,(277767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 40, 44, 46, 55, 15],⟨areaIndex (2,5,8),true,(182999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[4, 41, 45, 47, 46, 19],⟨areaIndex (5,8,9),true,(177463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[33, 0, 9, 48, 33],⟨areaIndex (3,8,9),false,(135911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[0, 42, 25, 47, 65, 16, 23],⟨areaIndex (0,5,7),true,(34687/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 43, 26, 48, 59, 3, 20],⟨areaIndex (2,5,7),true,(7243/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(7243/31250)⟩, ⟨areaIndex (0,5,7),true,(34687/125000)⟩, ⟨areaIndex (3,8,9),false,(135911/250000)⟩,
   ⟨areaIndex (5,8,9),true,(177463/1000000)⟩, ⟨areaIndex (2,5,8),true,(182999/1000000)⟩, ⟨areaIndex (0,7,8),false,(277767/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(378089/1000000)⟩, ⟨areaIndex (3,4,7),false,(86203/200000)⟩, ⟨areaIndex (3,5,7),false,(111953/250000)⟩,
   ⟨areaIndex (2,3,4),false,(42191/62500)⟩, ⟨areaIndex (2,4,5),false,(526137/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,3, false⟩,[6, 45, 46, 47, 68, 67, 66],⟨areaIndex (0,3,8),true,(19433/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[7, 46, 47, 48, 16, 2],⟨areaIndex (0,7,8),true,(145523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 47, 48, 49, 13, 9],⟨areaIndex (3,4,8),false,(294247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[9, 48, 49, 50, 31, 55],⟨areaIndex (3,7,8),true,(31289/250000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 50],⟨areaIndex (0,3,4),true,(362503/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 50],⟨areaIndex (0,3,5),true,(745373/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 51],⟨areaIndex (2,3,5),true,(10979/15625)⟩⟩, .regular ⟨.polynomial 28,[48, 6, 58],⟨areaIndex (0,5,8),false,(398477/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[72, 6, 54],⟨areaIndex (0,4,7),true,(331523/1000000)⟩⟩, .regular ⟨.polynomial 30,[60, 5, 54],⟨areaIndex (3,5,7),true,(77789/250000)⟩⟩,
   .regular ⟨.polynomial 5,[79, 0, 76, 3, 51],⟨areaIndex (2,3,7),true,(160911/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 1, 77, 64, 52],⟨areaIndex (3,4,7),true,(266139/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(266139/1000000)⟩, ⟨areaIndex (2,3,7),true,(160911/1000000)⟩, ⟨areaIndex (3,5,7),true,(77789/250000)⟩,
   ⟨areaIndex (0,4,7),true,(331523/1000000)⟩, ⟨areaIndex (0,5,8),false,(398477/1000000)⟩, ⟨areaIndex (2,3,5),true,(10979/15625)⟩,
   ⟨areaIndex (0,3,5),true,(745373/1000000)⟩, ⟨areaIndex (0,3,4),true,(362503/500000)⟩, ⟨areaIndex (3,7,8),true,(31289/250000)⟩,
   ⟨areaIndex (3,4,8),false,(294247/1000000)⟩, ⟨areaIndex (0,7,8),true,(145523/1000000)⟩, ⟨areaIndex (0,3,8),true,(19433/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[5, 57, 12, 63, 20],⟨areaIndex (2,5,8),true,(194059/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 58, 3, 59, 19],⟨areaIndex (3,7,8),true,(141999/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 60, 78, 0, 11],⟨areaIndex (0,7,8),true,(4193/25000)⟩⟩, .regular ⟨.polynomial 34,[34, 60, 66, 61, 50],⟨areaIndex (4,5,8),true,(107607/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 71, 61, 30, 67, 72, 26],⟨areaIndex (3,7,8),true,(77599/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 63, 7, 81, 83, 1, 14],⟨areaIndex (0,5,7),true,(367937/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 63, 9, 69, 84, 2, 10],⟨areaIndex (3,4,7),true,(16981/62500)⟩⟩, .regular ⟨.polynomial 36,[14, 64, 13, 65, 30, 24, 54],⟨areaIndex (0,4,5),true,(25979/125000)⟩⟩,
   .regular ⟨.polynomial 37,[86, 2, 10],⟨areaIndex (0,3,5),true,(772093/1000000)⟩⟩, .regular ⟨.polynomial 37,[62, 87, 3],⟨areaIndex (3,5,7),false,(262/625)⟩⟩,
   .regular ⟨.polynomial 20,[86, 7, 68],⟨areaIndex (0,4,7),true,(8843/25000)⟩⟩, .regular ⟨.polynomial 21,[12, 79, 4],⟨areaIndex (2,3,4),true,(525607/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(525607/1000000)⟩, ⟨areaIndex (0,4,7),true,(8843/25000)⟩, ⟨areaIndex (3,5,7),false,(262/625)⟩,
   ⟨areaIndex (0,3,5),true,(772093/1000000)⟩, ⟨areaIndex (0,4,5),true,(25979/125000)⟩, ⟨areaIndex (3,4,7),true,(16981/62500)⟩,
   ⟨areaIndex (0,5,7),true,(367937/1000000)⟩, ⟨areaIndex (3,7,8),true,(77599/500000)⟩, ⟨areaIndex (4,5,8),true,(107607/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4193/25000)⟩, ⟨areaIndex (3,7,8),true,(141999/1000000)⟩, ⟨areaIndex (2,5,8),true,(194059/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[13, 24, 14],⟨areaIndex (2,3,5),true,(703843/1000000)⟩⟩, .regular ⟨.polynomial 22,[80, 12, 9],⟨areaIndex (2,4,5),true,(197333/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 4, 74],⟨areaIndex (3,4,5),true,(16437/125000)⟩⟩, .regular ⟨.polynomial 40,[78, 10, 72],⟨areaIndex (3,5,7),true,(170599/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 74, 73],⟨areaIndex (4,5,7),true,(293607/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (3,4,5),false,(296157/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,5),false,(474393/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(302667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[74, 13, 9, 98, 73, 5],⟨areaIndex (3,5,7),false,(20127/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[74, 5, 15, 99, 75, 13],⟨areaIndex (0,4,7),false,(204061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[75, 6, 16, 100, 75],⟨areaIndex (0,5,7),false,(445939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[76, 7, 17, 101, 104, 10],⟨areaIndex (2,3,7),true,(42351/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(42351/250000)⟩, ⟨areaIndex (0,5,7),false,(445939/1000000)⟩, ⟨areaIndex (0,4,7),false,(204061/500000)⟩,
   ⟨areaIndex (3,5,7),false,(20127/50000)⟩, ⟨areaIndex (2,3,4),false,(302667/500000)⟩, ⟨areaIndex (2,4,5),false,(474393/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(296157/1000000)⟩, ⟨areaIndex (4,5,7),true,(293607/1000000)⟩, ⟨areaIndex (3,5,7),true,(170599/500000)⟩,
   ⟨areaIndex (3,4,5),true,(16437/125000)⟩, ⟨areaIndex (2,4,5),true,(197333/500000)⟩, ⟨areaIndex (2,3,5),true,(703843/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[77, 8, 18, 102, 31, 9],⟨areaIndex (3,4,7),true,(294953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,5, false⟩,[3, 83, 22, 101, 17, 8],⟨areaIndex (4,5,8),true,(14283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 1, 94, 2, 7, 8],⟨areaIndex (4,5,7),false,(1257/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[6, 84, 22, 90, 18, 21],⟨areaIndex (0,5,8),true,(32923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, true⟩,[7, 85, 23, 91, 106, 5],⟨areaIndex (0,7,8),false,(273/1250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(273/1250)⟩, ⟨areaIndex (0,5,8),true,(32923/125000)⟩, ⟨areaIndex (4,5,7),false,(1257/4000)⟩,
   ⟨areaIndex (4,5,8),true,(14283/125000)⟩, ⟨areaIndex (3,4,7),true,(294953/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def zeroTest : BaryTest := ⟨(4,5,7), 8,0,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (4,5,7),false,(1257/4000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(14283/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(32923/125000)⟩,
   ⟨areaIndex (0,7,8),false,(273/1250)⟩]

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
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-213913/13093750) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmppStage0
