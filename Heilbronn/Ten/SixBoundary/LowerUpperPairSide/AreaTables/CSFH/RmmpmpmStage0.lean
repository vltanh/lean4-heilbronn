module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpmStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(759684537059/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(122359049/250000000)⟩, ⟨areaIndex (1,3,9),false,(660816020943/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(33648843227/40000000000)⟩, ⟨areaIndex (0,3,9),false,(779357/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(179856718043/200000000000)⟩, ⟨areaIndex (0,1,9),false,(402649659553/500000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20143281957/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (759684537059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (122359049/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (660816020943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (33648843227/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779357/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179856718043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (402649659553/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20143281957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,1,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,3) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,3,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 3 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 0 3 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 0 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 0 1 2 3

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 3 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 1 2 3

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 0 1 3 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (4,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,2,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 3 4 7 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 7 0 3 8 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 8 0 1 2 3

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 3 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 8 9 2 3 4 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,3,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((-1),[(3,7,9),(2,3,9)]), ((-1023/1000),[(3,7,9)]), ((1023/1000),[(2,3,7)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,1,3) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,5,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 4 3 5 7 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 8 0 1 3 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,3,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 8 1 3 5 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 8 1 3 7 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,2,3,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,2,7,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (2,8,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 3 1 5 7 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 4 7 0 3 8 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,3,7,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (3,5,7,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,3,5) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨2,0,1,4,7⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 3 7 0 1 2 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 4 7 0 3 5 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 4 7 1 2 3 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,1,3,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (0,4,7,9)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,3,5,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (2,3,5,7)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (0,3,7) 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 2 4 0 1 3 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 7 8 0 2 4 5

def clause105 : Clause := [(relation105.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 25],⟨areaIndex (0,7,8),false,(280629/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 10],⟨areaIndex (3,7,8),false,(179507/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 39, 28],⟨areaIndex (0,1,8),false,(508479/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 41, 25],⟨areaIndex (0,2,7),false,(131821/250000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 41, 34],⟨areaIndex (3,8,9),false,(407357/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 41, 50, 46, 11],⟨areaIndex (0,1,9),true,(7177/50000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 36, 0, 43, 10],⟨areaIndex (0,1,8),true,(265571/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 11, 1, 44, 52],⟨areaIndex (0,8,9),false,(68973/125000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 38, 49, 45, 12],⟨areaIndex (0,2,8),true,(12977/50000)⟩⟩, .regular ⟨.polynomial 8,[55, 29, 52, 38, 14],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 37, 48, 0, 18],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩, .regular ⟨.polynomial 10,[56, 31, 47, 1, 17],⟨areaIndex (1,3,9),true,(76579/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(76579/500000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (0,2,8),true,(12977/50000)⟩, ⟨areaIndex (0,8,9),false,(68973/125000)⟩, ⟨areaIndex (0,1,8),true,(265571/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(7177/50000)⟩, ⟨areaIndex (3,8,9),false,(407357/1000000)⟩, ⟨areaIndex (0,2,7),false,(131821/250000)⟩,
   ⟨areaIndex (0,1,8),false,(508479/1000000)⟩, ⟨areaIndex (3,7,8),false,(179507/1000000)⟩, ⟨areaIndex (0,7,8),false,(280629/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[51, 38, 49, 40, 20],⟨areaIndex (3,5,8),true,(25693/250000)⟩⟩, .regular ⟨.polynomial 12,[50, 1, 49, 39, 21],⟨areaIndex (3,8,9),true,(236087/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 33, 48, 3, 10],⟨areaIndex (3,4,7),true,(105677/1000000)⟩⟩, .regular ⟨.polynomial 14,[53, 24, 46, 27, 14],⟨areaIndex (3,7,9),true,(1541/12500)⟩⟩,
   .regular ⟨.polynomial 15,[43, 25, 41, 0, 14],⟨areaIndex (1,7,9),true,(112051/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 26, 33, 1, 15],⟨areaIndex (2,7,9),true,(2979/25000)⟩⟩,
   .regular ⟨.polynomial 17,[39, 28, 34, 5, 16],⟨areaIndex (2,5,8),true,(19779/100000)⟩⟩, .regular ⟨.polynomial 18,[33, 29, 6, 30, 17],⟨areaIndex (4,5,8),true,(50713/500000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 29, 6, 31, 18],⟨areaIndex (4,8,9),true,(34099/200000)⟩⟩, .regular ⟨.polynomial 20,[57, 30, 52, 7, 13],⟨areaIndex (3,7,9),true,(3919/25000)⟩⟩,
   .regular ⟨.polynomial 21,[59, 5, 52, 49, 58, 47, 17],⟨areaIndex (0,1,7),true,(123859/500000)⟩⟩, .regular ⟨.polynomial 22,[60, 40, 53, 47, 59, 41, 18],⟨areaIndex (0,2,4),true,(51653/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(51653/125000)⟩, ⟨areaIndex (0,1,7),true,(123859/500000)⟩, ⟨areaIndex (3,7,9),true,(3919/25000)⟩,
   ⟨areaIndex (4,8,9),true,(34099/200000)⟩, ⟨areaIndex (4,5,8),true,(50713/500000)⟩, ⟨areaIndex (2,5,8),true,(19779/100000)⟩,
   ⟨areaIndex (2,7,9),true,(2979/25000)⟩, ⟨areaIndex (1,7,9),true,(112051/1000000)⟩, ⟨areaIndex (3,7,9),true,(1541/12500)⟩,
   ⟨areaIndex (3,4,7),true,(105677/1000000)⟩, ⟨areaIndex (3,8,9),true,(236087/1000000)⟩, ⟨areaIndex (3,5,8),true,(25693/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[33, 0, 54, 43, 55, 42, 24],⟨areaIndex (0,7,8),true,(48063/500000)⟩⟩, .regular ⟨.polynomial 24,[71, 10, 15, 59, 70, 44, 31],⟨areaIndex (1,4,7),true,(57709/500000)⟩⟩,
   .regular ⟨.polynomial 25,[66, 35, 39, 1, 62, 37, 29],⟨areaIndex (3,7,8),true,(19697/200000)⟩⟩, .regular ⟨.polynomial 26,[73, 5, 17, 58, 72, 9, 33],⟨areaIndex (1,7,9),true,(29769/250000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 37, 54, 59, 65, 0, 25],⟨areaIndex (3,7,9),true,(99869/500000)⟩⟩, .regular ⟨.polynomial 28,[66, 4, 2],⟨areaIndex (0,3,7),true,(287611/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 61, 1],⟨areaIndex (0,3,7),false,(486619/1000000)⟩⟩, .regular ⟨.polynomial 30,[68, 35, 17],⟨areaIndex (0,8,9),false,(45027/100000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 63, 41],⟨areaIndex (0,8,9),true,(141063/500000)⟩⟩, .regular ⟨.polynomial 32,[60, 7, 18],⟨areaIndex (1,3,4),true,(62819/200000)⟩⟩,
   .regular ⟨.polynomial 33,[61, 59, 7],⟨areaIndex (1,3,8),true,(56897/200000)⟩⟩, .regular ⟨.polynomial 34,[24, 54, 20],⟨areaIndex (2,3,4),true,(152699/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(152699/500000)⟩, ⟨areaIndex (1,3,8),true,(56897/200000)⟩, ⟨areaIndex (1,3,4),true,(62819/200000)⟩,
   ⟨areaIndex (0,8,9),true,(141063/500000)⟩, ⟨areaIndex (0,8,9),false,(45027/100000)⟩, ⟨areaIndex (0,3,7),false,(486619/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(287611/1000000)⟩, ⟨areaIndex (3,7,9),true,(99869/500000)⟩, ⟨areaIndex (1,7,9),true,(29769/250000)⟩,
   ⟨areaIndex (3,7,8),true,(19697/200000)⟩, ⟨areaIndex (1,4,7),true,(57709/500000)⟩, ⟨areaIndex (0,7,8),true,(48063/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[25, 52, 9],⟨areaIndex (2,3,8),true,(149103/500000)⟩⟩, .regular ⟨.polynomial 36,[55, 18, 17],⟨areaIndex (2,4,5),true,(49027/125000)⟩⟩,
   .regular ⟨.polynomial 37,[54, 20, 47],⟨areaIndex (2,8,9),true,(7629/25000)⟩⟩, .regular ⟨.polynomial 38,[19, 50, 49],⟨areaIndex (4,5,7),true,(143713/500000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 8] ⟨areaIndex (0,2,9),true,(42711/250000)⟩, .regular ⟨.polynomial 40,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 40,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (2,4,5),false,(347301/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (2,3,4),false,(75973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[53, 72, 15, 22, 88, 35],⟨areaIndex (2,3,7),true,(13469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[54, 11, 83, 39, 92, 52],⟨areaIndex (0,2,8),false,(251957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[55, 12, 84, 40, 86, 75],⟨areaIndex (3,5,8),true,(103351/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(103351/1000000)⟩, ⟨areaIndex (0,2,8),false,(251957/500000)⟩, ⟨areaIndex (2,3,7),true,(13469/125000)⟩,
   ⟨areaIndex (2,3,4),false,(75973/125000)⟩, ⟨areaIndex (2,4,5),false,(347301/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,9),true,(42711/250000)⟩, ⟨areaIndex (4,5,7),true,(143713/500000)⟩,
   ⟨areaIndex (2,8,9),true,(7629/25000)⟩, ⟨areaIndex (2,4,5),true,(49027/125000)⟩, ⟨areaIndex (2,3,8),true,(149103/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[56, 13, 85, 41, 84, 36],⟨areaIndex (3,8,9),true,(24041/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[55, 12, 86, 40, 8, 53],⟨areaIndex (0,8,9),false,(211327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[19, 23, 25, 87, 85, 65, 10],⟨areaIndex (4,5,8),true,(130157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[55, 2, 18, 88, 94, 10],⟨areaIndex (0,2,8),true,(271613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[56, 3, 19, 89, 92, 85],⟨areaIndex (0,4,8),true,(119273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[57, 4, 20, 90, 61, 41],⟨areaIndex (1,3,8),false,(109601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[58, 5, 21, 91, 61, 56],⟨areaIndex (1,8,9),false,(656901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[59, 6, 22, 92, 61, 75],⟨areaIndex (2,3,8),false,(455337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[60, 7, 23, 93, 61, 57],⟨areaIndex (2,8,9),false,(268567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[61, 8, 24, 94, 61],⟨areaIndex (3,8,9),false,(404231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[61, 37, 25, 5, 61],⟨areaIndex (0,4,8),false,(388601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, false⟩,[9, 68, 90, 34, 0, 62],⟨areaIndex (0,4,7),false,(556527/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(556527/1000000)⟩, ⟨areaIndex (0,4,8),false,(388601/1000000)⟩, ⟨areaIndex (3,8,9),false,(404231/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(268567/500000)⟩, ⟨areaIndex (2,3,8),false,(455337/1000000)⟩, ⟨areaIndex (1,8,9),false,(656901/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(109601/250000)⟩, ⟨areaIndex (0,4,8),true,(119273/1000000)⟩, ⟨areaIndex (0,2,8),true,(271613/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(130157/1000000)⟩, ⟨areaIndex (0,8,9),false,(211327/500000)⟩, ⟨areaIndex (3,8,9),true,(24041/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[10, 69, 91, 35, 96, 11],⟨areaIndex (3,7,9),true,(41121/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[11, 70, 92, 36, 94, 40],⟨areaIndex (4,7,9),true,(190221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 35, 87, 89, 91, 82, 23],⟨areaIndex (2,7,9),true,(69003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[8, 72, 35, 88, 29, 77, 76],⟨areaIndex (3,4,7),true,(124301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 0, 83, 18, 20, 21],⟨areaIndex (4,5,7),false,(511997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[9, 38, 81, 19, 66, 7],⟨areaIndex (3,7,9),false,(369309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[9, 75, 3, 82, 109, 103, 102],⟨areaIndex (0,3,7),true,(60223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 76, 4, 83, 31, 81, 80],⟨areaIndex (3,4,7),true,(64887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 78, 79, 17, 103, 8],⟨areaIndex (0,4,8),false,(168729/500000)⟩⟩, .regular ⟨.polynomial 0,[44, 94],⟨areaIndex (0,1,3),true,(86997/125000)⟩⟩,
   .regular ⟨.polynomial 42,[45, 86],⟨areaIndex (0,2,3),true,(86997/125000)⟩⟩, .regular ⟨.polynomial 1,[44, 80],⟨areaIndex (0,3,9),true,(139667/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(139667/200000)⟩, ⟨areaIndex (0,2,3),true,(86997/125000)⟩, ⟨areaIndex (0,1,3),true,(86997/125000)⟩,
   ⟨areaIndex (0,4,8),false,(168729/500000)⟩, ⟨areaIndex (3,4,7),true,(64887/500000)⟩, ⟨areaIndex (0,3,7),true,(60223/200000)⟩,
   ⟨areaIndex (3,7,9),false,(369309/1000000)⟩, ⟨areaIndex (4,5,7),false,(511997/1000000)⟩, ⟨areaIndex (3,4,7),true,(124301/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(69003/500000)⟩, ⟨areaIndex (4,7,9),true,(190221/1000000)⟩, ⟨areaIndex (3,7,9),true,(41121/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[20, 19, 90],⟨areaIndex (0,2,4),true,(241943/500000)⟩⟩, .regular ⟨.polynomial 44,[77, 104, 12],⟨areaIndex (0,3,7),false,(30047/62500)⟩⟩,
   .regular ⟨.polynomial 45,[28, 93, 6],⟨areaIndex (2,3,4),true,(165263/500000)⟩⟩, .regular ⟨.polynomial 46,[29, 91, 48],⟨areaIndex (2,3,8),true,(299237/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[95, 13, 14],⟨areaIndex (2,4,9),true,(421227/1000000)⟩⟩, .regular ⟨.polynomial 48,[26, 88, 87],⟨areaIndex (4,5,7),true,(316157/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[124, 98, 7, 107, 83],⟨areaIndex (1,2,3),true,(105727/1000000)⟩⟩, .regular ⟨.polynomial 49,[125, 2, 6, 108, 84],⟨areaIndex (1,2,4),true,(12129/100000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 107, 13, 1, 88],⟨areaIndex (2,3,7),true,(109669/1000000)⟩⟩, .regular ⟨.polynomial 50,[118, 101, 9, 5, 87],⟨areaIndex (3,8,9),true,(60497/250000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 97, 117, 7, 38],⟨areaIndex (0,3,4),true,(109041/1000000)⟩⟩, .regular ⟨.polynomial 52,[125, 98, 118, 106, 39],⟨areaIndex (0,3,5),true,(105371/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(105371/1000000)⟩, ⟨areaIndex (0,3,4),true,(109041/1000000)⟩, ⟨areaIndex (3,8,9),true,(60497/250000)⟩,
   ⟨areaIndex (2,3,7),true,(109669/1000000)⟩, ⟨areaIndex (1,2,4),true,(12129/100000)⟩, ⟨areaIndex (1,2,3),true,(105727/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(316157/1000000)⟩, ⟨areaIndex (2,4,9),true,(421227/1000000)⟩, ⟨areaIndex (2,3,8),true,(299237/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(165263/500000)⟩, ⟨areaIndex (0,3,7),false,(30047/62500)⟩, ⟨areaIndex (0,2,4),true,(241943/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[3, 93, 100, 23, 82],⟨areaIndex (2,7,9),true,(81669/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 95, 101, 37, 83],⟨areaIndex (2,5,8),true,(8343/40000)⟩⟩,
   .regular ⟨.polynomial 19,[100, 95, 4, 97, 84],⟨areaIndex (4,8,9),true,(10847/62500)⟩⟩, .regular ⟨.polynomial 20,[15, 96, 118, 5, 37],⟨areaIndex (3,7,9),true,(103453/500000)⟩⟩,
   .regular ⟨.polynomial 53,[121, 97, 119, 1, 38],⟨areaIndex (4,7,9),true,(95447/500000)⟩⟩, .regular ⟨.polynomial 54,[100, 17, 98, 6, 0, 126, 15],⟨areaIndex (4,8,9),true,(24139/125000)⟩⟩,
   .regular ⟨.polynomial 22,[127, 13, 57, 15, 18, 108, 32],⟨areaIndex (0,2,4),true,(244129/500000)⟩⟩, .regular ⟨.polynomial 23,[100, 0, 58, 110, 122, 109, 91],⟨areaIndex (0,7,8),true,(52847/500000)⟩⟩,
   .regular ⟨.polynomial 55,[129, 7, 59, 11, 20, 108, 34],⟨areaIndex (0,2,7),true,(274783/1000000)⟩⟩, .regular ⟨.polynomial 56,[139, 66, 14, 1, 23, 109, 99],⟨areaIndex (1,7,8),true,(18917/200000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 103, 107, 2, 22, 105, 97],⟨areaIndex (3,7,8),true,(100943/1000000)⟩⟩, .regular ⟨.polynomial 26,[141, 7, 16, 126, 25, 10, 101],⟨areaIndex (1,7,9),true,(79371/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(79371/500000)⟩, ⟨areaIndex (3,7,8),true,(100943/1000000)⟩, ⟨areaIndex (1,7,8),true,(18917/200000)⟩,
   ⟨areaIndex (0,2,7),true,(274783/1000000)⟩, ⟨areaIndex (0,7,8),true,(52847/500000)⟩, ⟨areaIndex (0,2,4),true,(244129/500000)⟩,
   ⟨areaIndex (4,8,9),true,(24139/125000)⟩, ⟨areaIndex (4,7,9),true,(95447/500000)⟩, ⟨areaIndex (3,7,9),true,(103453/500000)⟩,
   ⟨areaIndex (4,8,9),true,(10847/62500)⟩, ⟨areaIndex (2,5,8),true,(8343/40000)⟩, ⟨areaIndex (2,7,9),true,(81669/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[26, 105, 61, 127, 133, 0, 30],⟨areaIndex (0,1,8),true,(459/1600)⟩⟩, .regular ⟨.polynomial 57,[26, 106, 21, 128, 134, 12, 31],⟨areaIndex (0,2,8),true,(72937/250000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 107, 22, 129, 135, 13, 51],⟨areaIndex (3,7,9),true,(26727/125000)⟩⟩, .regular ⟨.polynomial 58,[24, 108, 118, 17, 18, 9, 42],⟨areaIndex (3,4,7),true,(69277/500000)⟩⟩,
   .regular ⟨.polynomial 59,[106, 28, 101],⟨areaIndex (0,2,9),false,(138077/200000)⟩⟩, .regular ⟨.polynomial 29,[105, 132, 2],⟨areaIndex (0,3,7),false,(472541/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[49, 10, 113],⟨areaIndex (0,4,7),true,(317967/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 134, 112],⟨areaIndex (0,8,9),true,(145847/500000)⟩⟩,
   .regular ⟨.polynomial 33,[131, 10, 9],⟨areaIndex (1,3,8),true,(18033/62500)⟩⟩, .regular ⟨.polynomial 34,[24, 124, 5],⟨areaIndex (2,3,4),true,(341223/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[50, 122, 11],⟨areaIndex (2,3,7),false,(130697/500000)⟩⟩, .regular ⟨.polynomial 35,[26, 123, 12],⟨areaIndex (2,3,8),true,(75903/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(75903/250000)⟩, ⟨areaIndex (2,3,7),false,(130697/500000)⟩, ⟨areaIndex (2,3,4),true,(341223/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(18033/62500)⟩, ⟨areaIndex (0,8,9),true,(145847/500000)⟩, ⟨areaIndex (0,4,7),true,(317967/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(472541/1000000)⟩, ⟨areaIndex (0,2,9),false,(138077/200000)⟩, ⟨areaIndex (3,4,7),true,(69277/500000)⟩,
   ⟨areaIndex (3,7,9),true,(26727/125000)⟩, ⟨areaIndex (0,2,8),true,(72937/250000)⟩, ⟨areaIndex (0,1,8),true,(459/1600)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 61,[1, 23, 9],⟨areaIndex (2,3,9),true,(1447/12500)⟩⟩, .regular ⟨.polynomial 36,[127, 23, 58],⟨areaIndex (2,4,5),true,(107933/250000)⟩⟩,
   .regular ⟨.polynomial 37,[126, 25, 119],⟨areaIndex (2,8,9),true,(174669/500000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 61] ⟨areaIndex (0,2,9),true,(12813/62500)⟩,
   .support 62 ⟨areaIndex (3,7,9), areaIndex (2,3,9), areaIndex (2,3,7), (1023/1000)⟩ [13, 113] ⟨areaIndex (2,3,7),true,(111519/1000000)⟩, .regular ⟨.polynomial 63,[34],⟨areaIndex (1,2,5),true,(105727/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8],⟨areaIndex (2,4,5),false,(658777/1000000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (2,3,4),false,(142067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[124, 11, 153, 19, 162, 122],⟨areaIndex (0,2,8),false,(62473/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[125, 12, 154, 20, 33, 145],⟨areaIndex (3,5,8),true,(13479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[124, 10, 155, 20, 6, 122],⟨areaIndex (0,8,9),false,(103609/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[125, 11, 156, 21, 47, 10],⟨areaIndex (3,8,9),true,(12387/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12387/50000)⟩, ⟨areaIndex (0,8,9),false,(103609/250000)⟩, ⟨areaIndex (3,5,8),true,(13479/125000)⟩,
   ⟨areaIndex (0,2,8),false,(62473/125000)⟩, ⟨areaIndex (2,3,4),false,(142067/250000)⟩, ⟨areaIndex (2,4,5),false,(658777/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(105727/1000000)⟩, ⟨areaIndex (2,3,7),true,(111519/1000000)⟩, ⟨areaIndex (0,2,9),true,(12813/62500)⟩,
   ⟨areaIndex (2,8,9),true,(174669/500000)⟩, ⟨areaIndex (2,4,5),true,(107933/250000)⟩, ⟨areaIndex (2,3,9),true,(1447/12500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[18, 25, 28, 157, 155, 135, 42],⟨areaIndex (4,5,8),true,(136919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[125, 1, 17, 158, 38, 154],⟨areaIndex (0,4,8),true,(989/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[126, 2, 18, 159, 128, 13],⟨areaIndex (2,3,8),false,(22079/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[127, 3, 19, 160, 22, 124],⟨areaIndex (2,8,9),false,(66599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[128, 4, 20, 161, 128],⟨areaIndex (3,8,9),false,(394663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[128, 36, 156, 22, 171, 45, 154],⟨areaIndex (1,2,7),true,(96127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, false⟩,[7, 135, 157, 34, 57, 129],⟨areaIndex (0,4,7),false,(107881/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[8, 136, 158, 35, 160, 37],⟨areaIndex (4,7,9),true,(199069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 28, 147, 15, 13, 85],⟨areaIndex (4,5,7),false,(471763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 34, 145, 16, 130, 4],⟨areaIndex (3,7,9),false,(362423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 139, 45, 146, 59, 167, 58],⟨areaIndex (0,3,7),true,(303913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 141, 142, 10, 166, 4],⟨areaIndex (0,4,8),false,(308403/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(308403/1000000)⟩, ⟨areaIndex (0,3,7),true,(303913/1000000)⟩, ⟨areaIndex (3,7,9),false,(362423/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(471763/1000000)⟩, ⟨areaIndex (4,7,9),true,(199069/1000000)⟩, ⟨areaIndex (0,4,7),false,(107881/200000)⟩,
   ⟨areaIndex (1,2,7),true,(96127/1000000)⟩, ⟨areaIndex (3,8,9),false,(394663/1000000)⟩, ⟨areaIndex (2,8,9),false,(66599/125000)⟩,
   ⟨areaIndex (2,3,8),false,(22079/50000)⟩, ⟨areaIndex (0,4,8),true,(989/8000)⟩, ⟨areaIndex (4,5,8),true,(136919/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 142, 143, 11, 52, 18, 6],⟨areaIndex (1,2,8),true,(102979/1000000)⟩⟩, .regular ⟨.polynomial 0,[41, 39],⟨areaIndex (0,1,3),true,(707129/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[42, 150],⟨areaIndex (0,2,3),true,(88193/125000)⟩⟩, .regular ⟨.polynomial 1,[40, 144],⟨areaIndex (0,3,9),true,(700793/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[42, 146],⟨areaIndex (1,3,5),true,(138887/200000)⟩⟩, .regular ⟨.polynomial 65,[145, 6, 164],⟨areaIndex (0,1,7),false,(241783/500000)⟩⟩,
   .regular ⟨.polynomial 43,[40, 16, 156],⟨areaIndex (0,2,4),true,(508373/1000000)⟩⟩, .regular ⟨.polynomial 45,[26, 158, 39],⟨areaIndex (2,3,4),true,(343073/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 156, 45],⟨areaIndex (2,3,8),true,(152731/500000)⟩⟩, .regular ⟨.polynomial 47,[160, 56, 13],⟨areaIndex (2,4,9),true,(455407/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 47, 152],⟨areaIndex (3,5,7),true,(12071/40000)⟩⟩, .regular ⟨.polynomial 48,[22, 154, 153],⟨areaIndex (4,5,7),true,(322919/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(322919/1000000)⟩, ⟨areaIndex (3,5,7),true,(12071/40000)⟩, ⟨areaIndex (2,4,9),true,(455407/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(152731/500000)⟩, ⟨areaIndex (2,3,4),true,(343073/1000000)⟩, ⟨areaIndex (0,2,4),true,(508373/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(241783/500000)⟩, ⟨areaIndex (1,3,5),true,(138887/200000)⟩, ⟨areaIndex (0,3,9),true,(700793/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(88193/125000)⟩, ⟨areaIndex (0,1,3),true,(707129/1000000)⟩, ⟨areaIndex (1,2,8),true,(102979/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[190, 35, 9, 173, 43],⟨areaIndex (1,2,3),true,(22127/200000)⟩⟩, .regular ⟨.polynomial 49,[191, 3, 6, 174, 44],⟨areaIndex (1,2,4),true,(32457/250000)⟩⟩,
   .regular ⟨.polynomial 11,[62, 41, 183, 9, 154],⟨areaIndex (3,5,8),true,(53939/500000)⟩⟩, .regular ⟨.polynomial 50,[184, 38, 11, 6, 153],⟨areaIndex (3,8,9),true,(250011/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 163, 183, 8, 33],⟨areaIndex (0,3,4),true,(120199/1000000)⟩⟩, .regular ⟨.polynomial 52,[191, 164, 184, 172, 34],⟨areaIndex (0,3,5),true,(111101/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[57, 177, 19, 24, 12],⟨areaIndex (2,3,7),true,(5663/50000)⟩⟩, .regular ⟨.polynomial 16,[0, 160, 167, 52, 149],⟨areaIndex (2,7,9),true,(169453/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[189, 41, 48, 11, 27],⟨areaIndex (0,2,8),true,(61617/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 163, 169, 6, 151],⟨areaIndex (2,5,8),true,(42829/200000)⟩⟩,
   .regular ⟨.polynomial 54,[165, 18, 163, 5, 26, 191, 52],⟨areaIndex (4,8,9),true,(50189/250000)⟩⟩, .regular ⟨.polynomial 22,[192, 13, 51, 15, 19, 173, 30],⟨areaIndex (0,2,4),true,(105203/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(105203/200000)⟩, ⟨areaIndex (4,8,9),true,(50189/250000)⟩, ⟨areaIndex (2,5,8),true,(42829/200000)⟩,
   ⟨areaIndex (0,2,8),true,(61617/200000)⟩, ⟨areaIndex (2,7,9),true,(169453/1000000)⟩, ⟨areaIndex (2,3,7),true,(5663/50000)⟩,
   ⟨areaIndex (0,3,5),true,(111101/1000000)⟩, ⟨areaIndex (0,3,4),true,(120199/1000000)⟩, ⟨areaIndex (3,8,9),true,(250011/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(53939/500000)⟩, ⟨areaIndex (1,2,4),true,(32457/250000)⟩, ⟨areaIndex (1,2,3),true,(22127/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[165, 0, 52, 175, 187, 174, 156],⟨areaIndex (0,7,8),true,(1742/15625)⟩⟩, .regular ⟨.polynomial 69,[14, 175, 167, 17, 10, 176, 42],⟨areaIndex (3,7,8),true,(53131/500000)⟩⟩,
   .regular ⟨.polynomial 55,[195, 6, 54, 7, 22, 174, 33],⟨areaIndex (0,2,7),true,(144389/500000)⟩⟩, .regular ⟨.polynomial 70,[25, 175, 186, 6, 28, 26, 36],⟨areaIndex (0,1,7),true,(56937/200000)⟩⟩,
   .regular ⟨.polynomial 56,[206, 2, 15, 3, 26, 176, 166],⟨areaIndex (1,7,8),true,(97833/1000000)⟩⟩, .regular ⟨.polynomial 26,[207, 62, 16, 192, 27, 9, 167],⟨areaIndex (1,7,9),true,(83399/500000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 171, 57, 193, 199, 0, 32],⟨areaIndex (0,1,8),true,(298293/1000000)⟩⟩, .regular ⟨.polynomial 57,[28, 172, 22, 194, 200, 11, 46],⟨areaIndex (3,7,9),true,(10983/50000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 173, 183, 16, 13, 9, 40],⟨areaIndex (3,4,7),true,(731/5000)⟩⟩, .regular ⟨.polynomial 59,[171, 29, 166],⟨areaIndex (0,2,9),false,(687927/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 47, 55],⟨areaIndex (0,2,9),true,(242987/1000000)⟩⟩, .regular ⟨.polynomial 28,[204, 10, 9],⟨areaIndex (0,3,7),true,(1243/4000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(1243/4000)⟩, ⟨areaIndex (0,2,9),true,(242987/1000000)⟩, ⟨areaIndex (0,2,9),false,(687927/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(731/5000)⟩, ⟨areaIndex (3,7,9),true,(10983/50000)⟩, ⟨areaIndex (0,1,8),true,(298293/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(83399/500000)⟩, ⟨areaIndex (1,7,8),true,(97833/1000000)⟩, ⟨areaIndex (0,1,7),true,(56937/200000)⟩,
   ⟨areaIndex (0,2,7),true,(144389/500000)⟩, ⟨areaIndex (3,7,8),true,(53131/500000)⟩, ⟨areaIndex (0,7,8),true,(1742/15625)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[172, 199, 4],⟨areaIndex (0,3,7),false,(466697/1000000)⟩⟩, .regular ⟨.polynomial 60,[47, 12, 180],⟨areaIndex (0,4,7),true,(328113/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 201, 179],⟨areaIndex (0,8,9),true,(18593/62500)⟩⟩, .regular ⟨.polynomial 33,[198, 10, 13],⟨areaIndex (1,3,8),true,(59419/200000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 10, 181],⟨areaIndex (1,8,9),true,(357631/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 192, 8],⟨areaIndex (2,3,4),true,(17623/50000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 190, 16],⟨areaIndex (2,3,8),true,(156261/500000)⟩⟩, .regular ⟨.polynomial 73,[52, 64, 27],⟨areaIndex (2,3,9),true,(157769/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[194, 22, 55],⟨areaIndex (2,4,5),true,(13877/31250)⟩⟩, .regular ⟨.polynomial 37,[193, 25, 186],⟨areaIndex (2,8,9),true,(355453/1000000)⟩⟩,
   .support 62 ⟨areaIndex (3,7,9), areaIndex (2,3,9), areaIndex (2,3,7), (1023/1000)⟩ [14, 179] ⟨areaIndex (2,3,7),true,(114567/1000000)⟩, .regular ⟨.polynomial 63,[34],⟨areaIndex (1,2,5),true,(22127/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(22127/200000)⟩, ⟨areaIndex (2,3,7),true,(114567/1000000)⟩, ⟨areaIndex (2,8,9),true,(355453/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(13877/31250)⟩, ⟨areaIndex (2,3,9),true,(157769/1000000)⟩, ⟨areaIndex (2,3,8),true,(156261/500000)⟩,
   ⟨areaIndex (2,3,4),true,(17623/50000)⟩, ⟨areaIndex (1,8,9),true,(357631/1000000)⟩, ⟨areaIndex (1,3,8),true,(59419/200000)⟩,
   ⟨areaIndex (0,8,9),true,(18593/62500)⟩, ⟨areaIndex (0,4,7),true,(328113/1000000)⟩, ⟨areaIndex (0,3,7),false,(466697/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[6],⟨areaIndex (2,4,5),false,(32377/50000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(17373/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[190, 209, 14, 22, 190],⟨areaIndex (0,1,7),false,(476729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[191, 11, 220, 20, 229, 189],⟨areaIndex (0,2,8),false,(245517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[192, 12, 221, 21, 34, 47],⟨areaIndex (3,5,8),true,(110837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[191, 10, 222, 32, 18, 189],⟨areaIndex (0,8,9),false,(201393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[192, 11, 223, 33, 50, 10],⟨areaIndex (3,8,9),true,(259857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[18, 29, 30, 224, 222, 202, 43],⟨areaIndex (4,5,8),true,(2169/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[192, 1, 17, 225, 39, 221],⟨areaIndex (0,4,8),true,(25739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[193, 2, 18, 226, 195, 13],⟨areaIndex (2,3,8),false,(214941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[194, 3, 19, 227, 24, 191],⟨areaIndex (2,8,9),false,(66259/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[195, 4, 20, 228, 195],⟨areaIndex (3,8,9),false,(388869/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(388869/1000000)⟩, ⟨areaIndex (2,8,9),false,(66259/125000)⟩, ⟨areaIndex (2,3,8),false,(214941/500000)⟩,
   ⟨areaIndex (0,4,8),true,(25739/200000)⟩, ⟨areaIndex (4,5,8),true,(2169/15625)⟩, ⟨areaIndex (3,8,9),true,(259857/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(201393/500000)⟩, ⟨areaIndex (3,5,8),true,(110837/1000000)⟩, ⟨areaIndex (0,2,8),false,(245517/500000)⟩,
   ⟨areaIndex (0,1,7),false,(476729/1000000)⟩, ⟨areaIndex (2,3,4),false,(17373/31250)⟩, ⟨areaIndex (2,4,5),false,(32377/50000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[195, 64, 223, 22, 238, 46, 221],⟨areaIndex (1,2,7),true,(97071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, false⟩,[7, 202, 224, 36, 61, 196],⟨areaIndex (0,4,7),false,(523967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[8, 203, 225, 37, 8],⟨areaIndex (0,7,9),false,(99149/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[9, 204, 226, 38, 59, 8],⟨areaIndex (3,7,9),true,(110903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[10, 205, 227, 39, 229, 41],⟨areaIndex (4,7,9),true,(206591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 32, 216, 18, 16, 154],⟨areaIndex (4,5,7),false,(456961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 208, 209, 10, 233, 4],⟨areaIndex (0,4,8),false,(145883/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 209, 210, 11, 53, 19, 6],⟨areaIndex (1,2,8),true,(53249/500000)⟩⟩,
   .regular ⟨.polynomial 0,[43, 39],⟨areaIndex (0,1,3),true,(716171/1000000)⟩⟩, .regular ⟨.polynomial 1,[43, 210],⟨areaIndex (0,3,9),true,(11033/15625)⟩⟩,
   .regular ⟨.polynomial 64,[41, 212],⟨areaIndex (1,3,5),true,(697683/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 35, 24],⟨areaIndex (0,2,3),true,(142819/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(142819/200000)⟩, ⟨areaIndex (1,3,5),true,(697683/1000000)⟩, ⟨areaIndex (0,3,9),true,(11033/15625)⟩,
   ⟨areaIndex (0,1,3),true,(716171/1000000)⟩, ⟨areaIndex (1,2,8),true,(53249/500000)⟩, ⟨areaIndex (0,4,8),false,(145883/500000)⟩,
   ⟨areaIndex (4,5,7),false,(456961/1000000)⟩, ⟨areaIndex (4,7,9),true,(206591/1000000)⟩, ⟨areaIndex (3,7,9),true,(110903/500000)⟩,
   ⟨areaIndex (0,7,9),false,(99149/500000)⟩, ⟨areaIndex (0,4,7),false,(523967/1000000)⟩, ⟨areaIndex (1,2,7),true,(97071/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[51, 15, 222],⟨areaIndex (0,2,4),true,(26489/50000)⟩⟩, .regular ⟨.polynomial 44,[209, 236, 9],⟨areaIndex (0,3,7),false,(464551/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 225, 41],⟨areaIndex (2,3,4),true,(353767/1000000)⟩⟩, .regular ⟨.polynomial 46,[28, 223, 49],⟨areaIndex (2,3,8),true,(313829/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[227, 56, 11],⟨areaIndex (2,4,9),true,(117261/250000)⟩⟩, .regular ⟨.polynomial 66,[24, 51, 219],⟨areaIndex (3,5,7),true,(310099/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 221, 220],⟨areaIndex (4,5,7),true,(20301/62500)⟩⟩, .regular ⟨.polynomial 8,[257, 35, 7, 240, 45],⟨areaIndex (1,2,3),true,(58933/500000)⟩⟩,
   .regular ⟨.polynomial 49,[258, 3, 7, 241, 46],⟨areaIndex (1,2,4),true,(135029/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 37, 11, 1, 219],⟨areaIndex (1,3,9),true,(218191/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[64, 42, 251, 11, 222],⟨areaIndex (3,5,8),true,(5559/50000)⟩⟩, .regular ⟨.polynomial 50,[252, 39, 13, 7, 221],⟨areaIndex (3,8,9),true,(65683/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(65683/250000)⟩, ⟨areaIndex (3,5,8),true,(5559/50000)⟩, ⟨areaIndex (1,3,9),true,(218191/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(135029/1000000)⟩, ⟨areaIndex (1,2,3),true,(58933/500000)⟩, ⟨areaIndex (4,5,7),true,(20301/62500)⟩,
   ⟨areaIndex (3,5,7),true,(310099/1000000)⟩, ⟨areaIndex (2,4,9),true,(117261/250000)⟩, ⟨areaIndex (2,3,8),true,(313829/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(353767/1000000)⟩, ⟨areaIndex (0,3,7),false,(464551/1000000)⟩, ⟨areaIndex (0,2,4),true,(26489/50000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 51,[11, 231, 251, 9, 35],⟨areaIndex (0,3,4),true,(25379/200000)⟩⟩, .regular ⟨.polynomial 52,[259, 232, 252, 240, 36],⟨areaIndex (0,3,5),true,(113029/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[59, 245, 50, 25, 35],⟨areaIndex (2,3,7),true,(119609/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 228, 235, 23, 217],⟨areaIndex (2,7,9),true,(88441/500000)⟩⟩,
   .regular ⟨.polynomial 74,[257, 47, 49, 48, 28],⟨areaIndex (0,1,8),true,(312809/1000000)⟩⟩, .regular ⟨.polynomial 68,[258, 43, 50, 13, 29],⟨areaIndex (0,2,8),true,(32509/100000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 232, 238, 7, 220],⟨areaIndex (2,5,8),true,(220191/1000000)⟩⟩, .regular ⟨.polynomial 20,[21, 232, 254, 7, 37],⟨areaIndex (3,7,9),true,(111849/500000)⟩⟩,
   .regular ⟨.polynomial 54,[235, 22, 233, 7, 27, 261, 18],⟨areaIndex (4,8,9),true,(5203/25000)⟩⟩, .regular ⟨.polynomial 22,[262, 16, 54, 18, 23, 243, 33],⟨areaIndex (0,2,4),true,(551679/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[235, 0, 55, 245, 257, 244, 226],⟨areaIndex (0,7,8),true,(115339/1000000)⟩⟩, .regular ⟨.polynomial 69,[17, 245, 237, 20, 12, 246, 46],⟨areaIndex (3,7,8),true,(6957/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(6957/62500)⟩, ⟨areaIndex (0,7,8),true,(115339/1000000)⟩, ⟨areaIndex (0,2,4),true,(551679/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(5203/25000)⟩, ⟨areaIndex (3,7,9),true,(111849/500000)⟩, ⟨areaIndex (2,5,8),true,(220191/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(32509/100000)⟩, ⟨areaIndex (0,1,8),true,(312809/1000000)⟩, ⟨areaIndex (2,7,9),true,(88441/500000)⟩,
   ⟨areaIndex (2,3,7),true,(119609/1000000)⟩, ⟨areaIndex (0,3,5),true,(113029/1000000)⟩, ⟨areaIndex (0,3,4),true,(25379/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[265, 8, 57, 9, 26, 244, 36],⟨areaIndex (0,2,7),true,(151337/500000)⟩⟩, .regular ⟨.polynomial 70,[28, 245, 256, 7, 61, 29, 39],⟨areaIndex (0,1,7),true,(302249/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[27, 246, 20, 30, 257, 7, 40],⟨areaIndex (1,5,7),true,(137697/500000)⟩⟩, .regular ⟨.polynomial 76,[258, 53, 7, 31, 17, 247, 41],⟨areaIndex (1,7,9),true,(179519/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[278, 4, 20, 5, 31, 248, 238],⟨areaIndex (1,7,8),true,(100691/1000000)⟩⟩, .regular ⟨.polynomial 57,[29, 242, 25, 264, 270, 13, 49],⟨areaIndex (3,7,9),true,(45637/200000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 243, 253, 18, 15, 9, 43],⟨areaIndex (3,4,7),true,(1241/8000)⟩⟩, .regular ⟨.polynomial 77,[6, 67, 16],⟨areaIndex (0,2,3),true,(733033/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[242, 34, 237],⟨areaIndex (0,2,9),false,(42663/62500)⟩⟩, .regular ⟨.polynomial 78,[8, 42, 17],⟨areaIndex (0,2,9),true,(140629/500000)⟩⟩,
   .regular ⟨.polynomial 28,[275, 11, 10],⟨areaIndex (0,3,7),true,(319651/1000000)⟩⟩, .regular ⟨.polynomial 29,[243, 270, 5],⟨areaIndex (0,3,7),false,(114543/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(114543/250000)⟩, ⟨areaIndex (0,3,7),true,(319651/1000000)⟩, ⟨areaIndex (0,2,9),true,(140629/500000)⟩,
   ⟨areaIndex (0,2,9),false,(42663/62500)⟩, ⟨areaIndex (0,2,3),true,(733033/1000000)⟩, ⟨areaIndex (3,4,7),true,(1241/8000)⟩,
   ⟨areaIndex (3,7,9),true,(45637/200000)⟩, ⟨areaIndex (1,7,8),true,(100691/1000000)⟩, ⟨areaIndex (1,7,9),true,(179519/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(137697/500000)⟩, ⟨areaIndex (0,1,7),true,(302249/1000000)⟩, ⟨areaIndex (0,2,7),true,(151337/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 60,[51, 13, 251],⟨areaIndex (0,4,7),true,(168517/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 272, 250],⟨areaIndex (0,8,9),true,(301339/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[269, 9, 14],⟨areaIndex (1,3,8),true,(305003/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 11, 252],⟨areaIndex (1,8,9),true,(37321/100000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 263, 9],⟨areaIndex (2,3,4),true,(183867/500000)⟩⟩, .regular ⟨.polynomial 35,[26, 261, 17],⟨areaIndex (2,3,8),true,(323921/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[56, 68, 30],⟨areaIndex (2,3,9),true,(188303/1000000)⟩⟩, .regular ⟨.polynomial 36,[265, 24, 59],⟨areaIndex (2,4,5),true,(452007/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[264, 28, 257],⟨areaIndex (2,8,9),true,(181441/500000)⟩⟩, .regular ⟨.polynomial 63,[37],⟨areaIndex (1,2,5),true,(58933/500000)⟩⟩,
   .regular ⟨.polynomial 41,[5],⟨areaIndex (2,4,5),false,(316133/500000)⟩⟩, .regular ⟨.polynomial 41,[3],⟨areaIndex (2,3,4),false,(547993/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(547993/1000000)⟩, ⟨areaIndex (2,4,5),false,(316133/500000)⟩, ⟨areaIndex (1,2,5),true,(58933/500000)⟩,
   ⟨areaIndex (2,8,9),true,(181441/500000)⟩, ⟨areaIndex (2,4,5),true,(452007/1000000)⟩, ⟨areaIndex (2,3,9),true,(188303/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(323921/1000000)⟩, ⟨areaIndex (2,3,4),true,(183867/500000)⟩, ⟨areaIndex (1,8,9),true,(37321/100000)⟩,
   ⟨areaIndex (1,3,8),true,(305003/1000000)⟩, ⟨areaIndex (0,8,9),true,(301339/1000000)⟩, ⟨areaIndex (0,4,7),true,(168517/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[260, 279, 13, 22, 260],⟨areaIndex (0,1,7),false,(116957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[261, 280, 14, 23, 17, 41],⟨areaIndex (2,3,7),true,(15027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[262, 281, 15, 24, 296, 4, 212],⟨areaIndex (2,5,7),false,(214653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[263, 12, 292, 34, 37, 52],⟨areaIndex (3,5,8),true,(56423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[262, 10, 293, 34, 262],⟨areaIndex (0,2,8),false,(482363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[263, 11, 294, 35, 19, 261],⟨areaIndex (0,8,9),false,(7779/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[264, 12, 295, 36, 56, 11],⟨areaIndex (3,8,9),true,(136907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[19, 31, 32, 296, 294, 274, 48],⟨areaIndex (4,5,8),true,(70027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[264, 1, 18, 297, 268, 46],⟨areaIndex (1,3,8),false,(204469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[265, 2, 19, 298, 267, 14],⟨areaIndex (2,3,8),false,(84359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[266, 3, 20, 299, 25, 263],⟨areaIndex (2,8,9),false,(526463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[267, 4, 21, 300, 267],⟨areaIndex (3,8,9),false,(192509/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(192509/500000)⟩, ⟨areaIndex (2,8,9),false,(526463/1000000)⟩, ⟨areaIndex (2,3,8),false,(84359/200000)⟩,
   ⟨areaIndex (1,3,8),false,(204469/500000)⟩, ⟨areaIndex (4,5,8),true,(70027/500000)⟩, ⟨areaIndex (3,8,9),true,(136907/500000)⟩,
   ⟨areaIndex (0,8,9),false,(7779/20000)⟩, ⟨areaIndex (0,2,8),false,(482363/1000000)⟩, ⟨areaIndex (3,5,8),true,(56423/500000)⟩,
   ⟨areaIndex (2,5,7),false,(214653/500000)⟩, ⟨areaIndex (2,3,7),true,(15027/125000)⟩, ⟨areaIndex (0,1,7),false,(116957/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[267, 67, 295, 23, 310, 51, 293],⟨areaIndex (1,2,7),true,(48823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, false⟩,[7, 274, 296, 38, 66, 268],⟨areaIndex (0,4,7),false,(15897/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[8, 275, 297, 39, 8],⟨areaIndex (0,7,9),false,(180611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[9, 276, 298, 40, 304, 3],⟨areaIndex (3,7,8),false,(89331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[10, 277, 299, 41, 66, 9],⟨areaIndex (3,7,9),true,(46861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[11, 278, 300, 42, 302, 44],⟨areaIndex (4,7,9),true,(215701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 42, 37, 297, 299, 23, 21],⟨areaIndex (2,7,9),true,(88921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 36, 290, 17, 20, 228],⟨areaIndex (4,5,7),false,(27387/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[10, 44, 288, 18, 60, 11],⟨areaIndex (1,3,7),false,(179749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[1, 283, 284, 13, 308, 7],⟨areaIndex (0,4,8),false,(68259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 284, 285, 14, 61, 24, 9],⟨areaIndex (1,2,8),true,(109871/1000000)⟩⟩, .regular ⟨.polynomial 0,[48, 42],⟨areaIndex (0,1,3),true,(2259/3125)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(2259/3125)⟩, ⟨areaIndex (1,2,8),true,(109871/1000000)⟩, ⟨areaIndex (0,4,8),false,(68259/250000)⟩,
   ⟨areaIndex (1,3,7),false,(179749/1000000)⟩, ⟨areaIndex (4,5,7),false,(27387/62500)⟩, ⟨areaIndex (2,7,9),true,(88921/500000)⟩,
   ⟨areaIndex (4,7,9),true,(215701/1000000)⟩, ⟨areaIndex (3,7,9),true,(46861/200000)⟩, ⟨areaIndex (3,7,8),false,(89331/500000)⟩,
   ⟨areaIndex (0,7,9),false,(180611/1000000)⟩, ⟨areaIndex (0,4,7),false,(15897/31250)⟩, ⟨areaIndex (1,2,7),true,(48823/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 1,[48, 285],⟨areaIndex (0,3,9),true,(355581/500000)⟩⟩, .regular ⟨.polynomial 64,[44, 287],⟨areaIndex (1,3,5),true,(700541/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 39, 24],⟨areaIndex (0,2,3),true,(742541/1000000)⟩⟩, .regular ⟨.polynomial 44,[283, 310, 10],⟨areaIndex (0,3,7),false,(113013/250000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 299, 45],⟨areaIndex (2,3,4),true,(368341/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 297, 53],⟨areaIndex (2,3,8),true,(20283/62500)⟩⟩,
   .regular ⟨.polynomial 47,[301, 11, 12],⟨areaIndex (2,4,9),true,(486543/1000000)⟩⟩, .regular ⟨.polynomial 79,[299, 12, 292],⟨areaIndex (2,8,9),true,(181921/500000)⟩⟩,
   .regular ⟨.polynomial 66,[28, 56, 294],⟨areaIndex (3,5,7),true,(158579/500000)⟩⟩, .regular ⟨.polynomial 48,[25, 296, 295],⟨areaIndex (4,5,7),true,(163027/500000)⟩⟩,
   .regular ⟨.polynomial 8,[332, 39, 7, 315, 49],⟨areaIndex (1,2,3),true,(6341/50000)⟩⟩, .regular ⟨.polynomial 49,[333, 4, 61, 316, 50],⟨areaIndex (1,2,4),true,(141449/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(141449/1000000)⟩, ⟨areaIndex (1,2,3),true,(6341/50000)⟩, ⟨areaIndex (4,5,7),true,(163027/500000)⟩,
   ⟨areaIndex (3,5,7),true,(158579/500000)⟩, ⟨areaIndex (2,8,9),true,(181921/500000)⟩, ⟨areaIndex (2,4,9),true,(486543/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(20283/62500)⟩, ⟨areaIndex (2,3,4),true,(368341/1000000)⟩, ⟨areaIndex (0,3,7),false,(113013/250000)⟩,
   ⟨areaIndex (0,2,3),true,(742541/1000000)⟩, ⟨areaIndex (1,3,5),true,(700541/1000000)⟩, ⟨areaIndex (0,3,9),true,(355581/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[12, 41, 11, 1, 294],⟨areaIndex (1,3,9),true,(50331/200000)⟩⟩, .regular ⟨.polynomial 11,[71, 46, 326, 11, 297],⟨areaIndex (3,5,8),true,(28287/250000)⟩⟩,
   .regular ⟨.polynomial 50,[327, 43, 13, 8, 296],⟨areaIndex (3,8,9),true,(276113/1000000)⟩⟩, .regular ⟨.polynomial 51,[65, 306, 326, 10, 40],⟨areaIndex (0,3,4),true,(5413/40000)⟩⟩,
   .regular ⟨.polynomial 52,[334, 307, 327, 315, 41],⟨areaIndex (0,3,5),true,(115759/1000000)⟩⟩, .regular ⟨.polynomial 67,[64, 320, 54, 28, 40],⟨areaIndex (2,3,7),true,(126887/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 8, 313, 9, 39],⟨areaIndex (3,4,7),true,(6603/40000)⟩⟩, .regular ⟨.polynomial 16,[1, 304, 311, 26, 27],⟨areaIndex (2,7,9),true,(188013/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[333, 52, 54, 53, 32],⟨areaIndex (0,1,8),true,(164431/500000)⟩⟩, .regular ⟨.polynomial 68,[334, 13, 55, 15, 33],⟨areaIndex (0,2,8),true,(8547/25000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 308, 314, 8, 30],⟨areaIndex (2,5,8),true,(113913/500000)⟩⟩, .regular ⟨.polynomial 20,[22, 308, 330, 8, 41],⟨areaIndex (3,7,9),true,(118031/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(118031/500000)⟩, ⟨areaIndex (2,5,8),true,(113913/500000)⟩, ⟨areaIndex (0,2,8),true,(8547/25000)⟩,
   ⟨areaIndex (0,1,8),true,(164431/500000)⟩, ⟨areaIndex (2,7,9),true,(188013/1000000)⟩, ⟨areaIndex (3,4,7),true,(6603/40000)⟩,
   ⟨areaIndex (2,3,7),true,(126887/1000000)⟩, ⟨areaIndex (0,3,5),true,(115759/1000000)⟩, ⟨areaIndex (0,3,4),true,(5413/40000)⟩,
   ⟨areaIndex (3,8,9),true,(276113/1000000)⟩, ⟨areaIndex (3,5,8),true,(28287/250000)⟩, ⟨areaIndex (1,3,9),true,(50331/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 81,[69, 337, 310, 24, 67, 7, 20],⟨areaIndex (1,5,8),true,(231157/1000000)⟩⟩, .regular ⟨.polynomial 54,[312, 24, 310, 9, 31, 338, 21],⟨areaIndex (4,8,9),true,(109261/500000)⟩⟩,
   .regular ⟨.polynomial 22,[339, 19, 60, 21, 25, 320, 38],⟨areaIndex (0,2,4),true,(144397/250000)⟩⟩, .regular ⟨.polynomial 23,[312, 0, 61, 322, 334, 321, 303],⟨areaIndex (0,7,8),true,(59491/500000)⟩⟩,
   .regular ⟨.polynomial 69,[19, 322, 314, 23, 14, 323, 53],⟨areaIndex (3,7,8),true,(3671/31250)⟩⟩, .regular ⟨.polynomial 55,[342, 9, 63, 11, 28, 321, 41],⟨areaIndex (0,2,7),true,(158251/500000)⟩⟩,
   .regular ⟨.polynomial 70,[30, 322, 333, 8, 67, 31, 44],⟨areaIndex (0,1,7),true,(318029/1000000)⟩⟩, .regular ⟨.polynomial 76,[334, 23, 7, 32, 18, 323, 45],⟨areaIndex (1,7,9),true,(197199/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[345, 38, 66, 13, 31, 319, 44],⟨areaIndex (0,4,7),true,(353079/1000000)⟩⟩, .regular ⟨.polynomial 56,[355, 4, 22, 5, 33, 325, 315],⟨areaIndex (1,7,8),true,(25921/250000)⟩⟩,
   .regular ⟨.polynomial 57,[31, 319, 28, 341, 347, 14, 53],⟨areaIndex (3,7,9),true,(12099/50000)⟩⟩, .regular ⟨.polynomial 58,[30, 320, 330, 20, 17, 9, 48],⟨areaIndex (3,4,7),true,(16651/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16651/100000)⟩, ⟨areaIndex (3,7,9),true,(12099/50000)⟩, ⟨areaIndex (1,7,8),true,(25921/250000)⟩,
   ⟨areaIndex (0,4,7),true,(353079/1000000)⟩, ⟨areaIndex (1,7,9),true,(197199/1000000)⟩, ⟨areaIndex (0,1,7),true,(318029/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(158251/500000)⟩, ⟨areaIndex (3,7,8),true,(3671/31250)⟩, ⟨areaIndex (0,7,8),true,(59491/500000)⟩,
   ⟨areaIndex (0,2,4),true,(144397/250000)⟩, ⟨areaIndex (4,8,9),true,(109261/500000)⟩, ⟨areaIndex (1,5,8),true,(231157/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 77,[6, 73, 18],⟨areaIndex (0,2,3),true,(4769/6250)⟩⟩, .regular ⟨.polynomial 59,[319, 36, 314],⟨areaIndex (0,2,9),false,(338779/500000)⟩⟩,
   .regular ⟨.polynomial 78,[8, 47, 18],⟨areaIndex (0,2,9),true,(5061/15625)⟩⟩, .regular ⟨.polynomial 28,[352, 11, 10],⟨areaIndex (0,3,7),true,(164727/500000)⟩⟩,
   .regular ⟨.polynomial 29,[320, 347, 5],⟨areaIndex (0,3,7),false,(444377/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 348, 326],⟨areaIndex (0,8,9),true,(152491/500000)⟩⟩,
   .regular ⟨.polynomial 33,[345, 8, 13],⟨areaIndex (1,3,8),true,(78539/250000)⟩⟩, .regular ⟨.polynomial 83,[46, 11, 8],⟨areaIndex (1,3,9),true,(25943/100000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 339, 8],⟨areaIndex (2,3,4),true,(386397/1000000)⟩⟩, .regular ⟨.polynomial 35,[59, 337, 16],⟨areaIndex (2,3,7),false,(211323/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[28, 338, 17],⟨areaIndex (2,3,8),true,(337359/1000000)⟩⟩, .regular ⟨.polynomial 61,[1, 27, 12],⟨areaIndex (2,3,9),true,(21867/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(21867/100000)⟩, ⟨areaIndex (2,3,8),true,(337359/1000000)⟩, ⟨areaIndex (2,3,7),false,(211323/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(386397/1000000)⟩, ⟨areaIndex (1,3,9),true,(25943/100000)⟩, ⟨areaIndex (1,3,8),true,(78539/250000)⟩,
   ⟨areaIndex (0,8,9),true,(152491/500000)⟩, ⟨areaIndex (0,3,7),false,(444377/1000000)⟩, ⟨areaIndex (0,3,7),true,(164727/500000)⟩,
   ⟨areaIndex (0,2,9),true,(5061/15625)⟩, ⟨areaIndex (0,2,9),false,(338779/500000)⟩, ⟨areaIndex (0,2,3),true,(4769/6250)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[342, 25, 64],⟨areaIndex (2,4,5),true,(5761/12500)⟩⟩, .regular ⟨.polynomial 37,[341, 29, 334],⟨areaIndex (2,8,9),true,(374013/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[36, 21, 336],⟨areaIndex (3,5,7),true,(16181/50000)⟩⟩, .regular ⟨.polynomial 63,[40],⟨areaIndex (1,2,5),true,(6341/50000)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (2,4,5),false,(613603/1000000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(6739/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[338, 357, 14, 23, 338],⟨areaIndex (0,1,7),false,(18321/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[339, 358, 15, 24, 377, 337],⟨areaIndex (0,2,7),false,(433009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[340, 359, 16, 25, 19, 45],⟨areaIndex (2,3,7),true,(8003/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[341, 14, 370, 36, 40, 55],⟨areaIndex (3,5,8),true,(115297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[340, 11, 371, 36, 340],⟨areaIndex (0,2,8),false,(18757/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[341, 12, 372, 37, 20, 339],⟨areaIndex (0,8,9),false,(186447/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(186447/500000)⟩, ⟨areaIndex (0,2,8),false,(18757/40000)⟩, ⟨areaIndex (3,5,8),true,(115297/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(8003/62500)⟩, ⟨areaIndex (0,2,7),false,(433009/1000000)⟩, ⟨areaIndex (0,1,7),false,(18321/40000)⟩,
   ⟨areaIndex (2,3,4),false,(6739/12500)⟩, ⟨areaIndex (2,4,5),false,(613603/1000000)⟩, ⟨areaIndex (1,2,5),true,(6341/50000)⟩,
   ⟨areaIndex (3,5,7),true,(16181/50000)⟩, ⟨areaIndex (2,8,9),true,(374013/1000000)⟩, ⟨areaIndex (2,4,5),true,(5761/12500)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[342, 13, 373, 38, 59, 12],⟨areaIndex (3,8,9),true,(1447/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[20, 32, 33, 374, 372, 352, 51],⟨areaIndex (4,5,8),true,(141773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[342, 1, 20, 375, 342],⟨areaIndex (0,3,8),false,(7399/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[343, 2, 21, 376, 347, 19],⟨areaIndex (1,3,8),false,(399901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[344, 3, 22, 377, 346, 16],⟨areaIndex (2,3,8),false,(413967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[345, 4, 23, 378, 27, 342],⟨areaIndex (2,8,9),false,(523089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[346, 5, 24, 379, 346],⟨areaIndex (3,8,9),false,(3051/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[346, 73, 374, 34, 389, 55, 372],⟨areaIndex (1,2,7),true,(24589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, false⟩,[8, 353, 375, 40, 5, 348],⟨areaIndex (0,3,7),false,(218373/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, false⟩,[9, 354, 376, 41, 71, 348],⟨areaIndex (0,4,7),false,(97943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[10, 355, 377, 42, 10],⟨areaIndex (0,7,9),false,(10057/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[11, 356, 378, 43, 384, 4],⟨areaIndex (3,7,8),false,(167951/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(167951/1000000)⟩, ⟨areaIndex (0,7,9),false,(10057/62500)⟩, ⟨areaIndex (0,4,7),false,(97943/200000)⟩,
   ⟨areaIndex (0,3,7),false,(218373/500000)⟩, ⟨areaIndex (1,2,7),true,(24589/250000)⟩, ⟨areaIndex (3,8,9),false,(3051/8000)⟩,
   ⟨areaIndex (2,8,9),false,(523089/1000000)⟩, ⟨areaIndex (2,3,8),false,(413967/1000000)⟩, ⟨areaIndex (1,3,8),false,(399901/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(7399/40000)⟩, ⟨areaIndex (4,5,8),true,(141773/1000000)⟩, ⟨areaIndex (3,8,9),true,(1447/5000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[12, 357, 379, 44, 71, 11],⟨areaIndex (3,7,9),true,(12477/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[13, 358, 380, 45, 382, 47],⟨areaIndex (4,7,9),true,(227583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 45, 40, 377, 379, 26, 24],⟨areaIndex (2,7,9),true,(95467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[21, 39, 370, 18, 22, 308],⟨areaIndex (4,5,7),false,(207401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[11, 47, 368, 19, 65, 12],⟨areaIndex (1,3,7),false,(160593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 48, 369, 20, 25, 75, 52],⟨areaIndex (1,5,7),true,(287983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[13, 49, 370, 21, 13],⟨areaIndex (2,3,7),false,(40699/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 365, 366, 17, 67, 27, 11],⟨areaIndex (1,2,8),true,(114399/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[51, 365],⟨areaIndex (0,3,9),true,(358661/500000)⟩⟩, .regular ⟨.polynomial 65,[50, 41, 384],⟨areaIndex (0,1,3),true,(740483/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[52, 42, 25],⟨areaIndex (0,2,3),true,(193501/250000)⟩⟩, .regular ⟨.polynomial 85,[386, 5, 32],⟨areaIndex (1,3,5),true,(704603/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(704603/1000000)⟩, ⟨areaIndex (0,2,3),true,(193501/250000)⟩, ⟨areaIndex (0,1,3),true,(740483/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(358661/500000)⟩, ⟨areaIndex (1,2,8),true,(114399/1000000)⟩, ⟨areaIndex (2,3,7),false,(40699/200000)⟩,
   ⟨areaIndex (1,5,7),true,(287983/1000000)⟩, ⟨areaIndex (1,3,7),false,(160593/1000000)⟩, ⟨areaIndex (4,5,7),false,(207401/500000)⟩,
   ⟨areaIndex (2,7,9),true,(95467/500000)⟩, ⟨areaIndex (4,7,9),true,(227583/1000000)⟩, ⟨areaIndex (3,7,9),true,(12477/50000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[27, 379, 48],⟨areaIndex (2,3,4),true,(193779/500000)⟩⟩, .regular ⟨.polynomial 46,[28, 377, 56],⟨areaIndex (2,3,8),true,(8463/25000)⟩⟩,
   .regular ⟨.polynomial 47,[381, 11, 12],⟨areaIndex (2,4,9),true,(511517/1000000)⟩⟩, .regular ⟨.polynomial 79,[379, 12, 372],⟨areaIndex (2,8,9),true,(188467/500000)⟩⟩,
   .regular ⟨.polynomial 66,[30, 59, 374],⟨areaIndex (3,5,7),true,(325769/1000000)⟩⟩, .regular ⟨.polynomial 48,[27, 376, 375],⟨areaIndex (4,5,7),true,(327773/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[412, 73, 410, 7, 374],⟨areaIndex (0,2,5),true,(4699/50000)⟩⟩, .regular ⟨.polynomial 8,[413, 43, 8, 396, 53],⟨areaIndex (1,2,3),true,(34063/250000)⟩⟩,
   .regular ⟨.polynomial 87,[414, 387, 65, 24, 36],⟨areaIndex (1,2,4),true,(15117/100000)⟩⟩, .regular ⟨.polynomial 10,[11, 45, 12, 1, 375],⟨areaIndex (1,3,9),true,(144369/500000)⟩⟩,
   .regular ⟨.polynomial 11,[77, 51, 407, 10, 378],⟨areaIndex (3,5,8),true,(57863/500000)⟩⟩, .regular ⟨.polynomial 51,[68, 386, 406, 10, 42],⟨areaIndex (0,3,4),true,(146281/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(146281/1000000)⟩, ⟨areaIndex (3,5,8),true,(57863/500000)⟩, ⟨areaIndex (1,3,9),true,(144369/500000)⟩,
   ⟨areaIndex (1,2,4),true,(15117/100000)⟩, ⟨areaIndex (1,2,3),true,(34063/250000)⟩, ⟨areaIndex (0,2,5),true,(4699/50000)⟩,
   ⟨areaIndex (4,5,7),true,(327773/1000000)⟩, ⟨areaIndex (3,5,7),true,(325769/1000000)⟩, ⟨areaIndex (2,8,9),true,(188467/500000)⟩,
   ⟨areaIndex (2,4,9),true,(511517/1000000)⟩, ⟨areaIndex (2,3,8),true,(8463/25000)⟩, ⟨areaIndex (2,3,4),true,(193779/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 52,[5, 387, 407, 395, 43],⟨areaIndex (0,3,5),true,(119429/1000000)⟩⟩, .regular ⟨.polynomial 67,[67, 400, 57, 29, 42],⟨areaIndex (2,3,7),true,(135011/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[58, 393, 65, 0, 42],⟨areaIndex (3,4,7),true,(180847/1000000)⟩⟩, .regular ⟨.polynomial 88,[1, 385, 391, 10, 27],⟨areaIndex (2,5,7),true,(255149/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 385, 392, 27, 28],⟨areaIndex (2,7,9),true,(106469/500000)⟩⟩, .regular ⟨.polynomial 89,[2, 386, 28, 388, 29],⟨areaIndex (4,7,9),true,(238319/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[415, 14, 60, 16, 35],⟨areaIndex (0,2,8),true,(90657/250000)⟩⟩, .regular ⟨.polynomial 68,[416, 15, 61, 17, 44],⟨areaIndex (3,8,9),true,(73731/250000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 390, 396, 9, 32],⟨areaIndex (2,5,8),true,(25153/100000)⟩⟩, .regular ⟨.polynomial 20,[24, 390, 412, 1, 45],⟨areaIndex (3,7,9),true,(126227/500000)⟩⟩,
   .regular ⟨.polynomial 54,[393, 25, 391, 10, 4, 419, 37],⟨areaIndex (4,8,9),true,(234641/1000000)⟩⟩, .regular ⟨.polynomial 22,[420, 20, 65, 22, 26, 401, 40],⟨areaIndex (0,2,4),true,(38099/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(38099/62500)⟩, ⟨areaIndex (4,8,9),true,(234641/1000000)⟩, ⟨areaIndex (3,7,9),true,(126227/500000)⟩,
   ⟨areaIndex (2,5,8),true,(25153/100000)⟩, ⟨areaIndex (3,8,9),true,(73731/250000)⟩, ⟨areaIndex (0,2,8),true,(90657/250000)⟩,
   ⟨areaIndex (4,7,9),true,(238319/1000000)⟩, ⟨areaIndex (2,7,9),true,(106469/500000)⟩, ⟨areaIndex (2,5,7),true,(255149/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(180847/1000000)⟩, ⟨areaIndex (2,3,7),true,(135011/1000000)⟩, ⟨areaIndex (0,3,5),true,(119429/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 23,[393, 0, 66, 403, 415, 402, 384],⟨areaIndex (0,7,8),true,(24669/200000)⟩⟩, .regular ⟨.polynomial 69,[20, 403, 395, 24, 14, 404, 56],⟨areaIndex (3,7,8),true,(62827/500000)⟩⟩,
   .regular ⟨.polynomial 55,[423, 9, 68, 12, 29, 402, 43],⟨areaIndex (0,2,7),true,(66963/200000)⟩⟩, .regular ⟨.polynomial 70,[29, 403, 414, 8, 71, 31, 46],⟨areaIndex (0,1,7),true,(21179/62500)⟩⟩,
   .regular ⟨.polynomial 75,[28, 404, 23, 32, 415, 7, 47],⟨areaIndex (1,5,7),true,(152413/500000)⟩⟩, .regular ⟨.polynomial 76,[416, 25, 7, 33, 19, 405, 48],⟨areaIndex (1,7,9),true,(13707/62500)⟩⟩,
   .regular ⟨.polynomial 90,[436, 8, 419, 74, 75, 417, 35],⟨areaIndex (0,1,9),true,(25873/62500)⟩⟩, .regular ⟨.polynomial 91,[18, 402, 423, 16, 428, 25, 45],⟨areaIndex (3,5,8),true,(11927/100000)⟩⟩,
   .regular ⟨.polynomial 82,[429, 14, 74, 17, 35, 403, 49],⟨areaIndex (0,4,7),true,(188829/500000)⟩⟩, .regular ⟨.polynomial 92,[25, 404, 74, 412, 37, 18, 52],⟨areaIndex (1,4,7),true,(151163/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[440, 8, 26, 9, 36, 410, 400],⟨areaIndex (1,7,8),true,(5413/50000)⟩⟩, .regular ⟨.polynomial 57,[36, 404, 33, 426, 432, 18, 60],⟨areaIndex (3,7,9),true,(262873/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(262873/1000000)⟩, ⟨areaIndex (1,7,8),true,(5413/50000)⟩, ⟨areaIndex (1,4,7),true,(151163/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(188829/500000)⟩, ⟨areaIndex (3,5,8),true,(11927/100000)⟩, ⟨areaIndex (0,1,9),true,(25873/62500)⟩,
   ⟨areaIndex (1,7,9),true,(13707/62500)⟩, ⟨areaIndex (1,5,7),true,(152413/500000)⟩, ⟨areaIndex (0,1,7),true,(21179/62500)⟩,
   ⟨areaIndex (0,2,7),true,(66963/200000)⟩, ⟨areaIndex (3,7,8),true,(62827/500000)⟩, ⟨areaIndex (0,7,8),true,(24669/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 58,[35, 405, 415, 16, 22, 13, 54],⟨areaIndex (3,4,7),true,(1819/10000)⟩⟩, .regular ⟨.polynomial 93,[9, 81, 424],⟨areaIndex (0,1,3),true,(380659/500000)⟩⟩,
   .regular ⟨.polynomial 77,[11, 82, 24],⟨areaIndex (0,2,3),true,(9991/12500)⟩⟩, .regular ⟨.polynomial 78,[12, 52, 22],⟨areaIndex (0,2,9),true,(386841/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[437, 15, 14],⟨areaIndex (0,3,7),true,(341999/1000000)⟩⟩, .regular ⟨.polynomial 29,[405, 432, 5],⟨areaIndex (0,3,7),false,(105871/250000)⟩⟩,
   .regular ⟨.polynomial 94,[9, 433, 24],⟨areaIndex (0,4,9),true,(708977/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 434, 412],⟨areaIndex (0,8,9),true,(61869/200000)⟩⟩,
   .regular ⟨.polynomial 32,[431, 10, 7],⟨areaIndex (1,3,4),true,(426063/1000000)⟩⟩, .regular ⟨.polynomial 95,[432, 16, 40],⟨areaIndex (1,3,5),true,(144719/200000)⟩⟩,
   .regular ⟨.polynomial 83,[53, 16, 10],⟨areaIndex (1,3,9),true,(40199/125000)⟩⟩, .regular ⟨.polynomial 34,[33, 426, 10],⟨areaIndex (2,3,4),true,(409911/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(409911/1000000)⟩, ⟨areaIndex (1,3,9),true,(40199/125000)⟩, ⟨areaIndex (1,3,5),true,(144719/200000)⟩,
   ⟨areaIndex (1,3,4),true,(426063/1000000)⟩, ⟨areaIndex (0,8,9),true,(61869/200000)⟩, ⟨areaIndex (0,4,9),true,(708977/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(105871/250000)⟩, ⟨areaIndex (0,3,7),true,(341999/1000000)⟩, ⟨areaIndex (0,2,9),true,(386841/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(9991/12500)⟩, ⟨areaIndex (0,1,3),true,(380659/500000)⟩, ⟨areaIndex (3,4,7),true,(1819/10000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 96,[34, 32, 43],⟨areaIndex (2,3,5),true,(715929/1000000)⟩⟩, .regular ⟨.polynomial 35,[68, 425, 23],⟨areaIndex (2,3,7),false,(195313/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 426, 24],⟨areaIndex (2,3,8),true,(70733/200000)⟩⟩, .regular ⟨.polynomial 61,[1, 34, 15],⟨areaIndex (2,3,9),true,(140249/500000)⟩⟩,
   .regular ⟨.polynomial 36,[430, 31, 74],⟨areaIndex (2,4,5),true,(486303/1000000)⟩⟩, .regular ⟨.polynomial 37,[429, 36, 422],⟨areaIndex (2,8,9),true,(199469/500000)⟩⟩,
   .regular ⟨.polynomial 84,[22, 28, 424],⟨areaIndex (3,5,7),true,(84481/250000)⟩⟩, .regular ⟨.polynomial 63,[47],⟨areaIndex (1,2,5),true,(34063/250000)⟩⟩,
   .regular ⟨.polynomial 40,[7],⟨areaIndex (3,4,5),false,(284071/1000000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (2,4,5),false,(590089/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5],⟨areaIndex (2,3,4),false,(513697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[427, 446, 18, 31, 427],⟨areaIndex (0,1,7),false,(11137/25000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(11137/25000)⟩, ⟨areaIndex (2,3,4),false,(513697/1000000)⟩, ⟨areaIndex (2,4,5),false,(590089/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(284071/1000000)⟩, ⟨areaIndex (1,2,5),true,(34063/250000)⟩, ⟨areaIndex (3,5,7),true,(84481/250000)⟩,
   ⟨areaIndex (2,8,9),true,(199469/500000)⟩, ⟨areaIndex (2,4,5),true,(486303/1000000)⟩, ⟨areaIndex (2,3,9),true,(140249/500000)⟩,
   ⟨areaIndex (2,3,8),true,(70733/200000)⟩, ⟨areaIndex (2,3,7),false,(195313/1000000)⟩, ⟨areaIndex (2,3,5),true,(715929/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[428, 447, 19, 32, 466, 426],⟨areaIndex (0,2,7),false,(418871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[429, 448, 20, 33, 22, 53],⟨areaIndex (2,3,7),true,(137347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[428, 11, 459, 43, 22, 426],⟨areaIndex (0,8,9),false,(352253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[429, 12, 460, 44, 50, 14],⟨areaIndex (3,5,8),true,(60503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[430, 13, 461, 45, 67, 12],⟨areaIndex (3,8,9),true,(38889/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[23, 39, 40, 462, 460, 440, 59],⟨areaIndex (4,5,8),true,(144557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,1, false⟩,[430, 1, 22, 463, 28, 35],⟨areaIndex (0,1,8),true,(351583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[431, 2, 23, 464, 435, 20],⟨areaIndex (1,3,8),false,(193777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[432, 3, 24, 465, 434, 16],⟨areaIndex (2,3,8),false,(80311/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,7, true⟩,[433, 4, 25, 466, 8, 7, 52],⟨areaIndex (2,7,8),false,(61351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[434, 5, 26, 467, 434],⟨areaIndex (3,8,9),false,(94253/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[434, 53, 462, 38, 477, 62, 460],⟨areaIndex (1,2,7),true,(9943/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9943/100000)⟩, ⟨areaIndex (3,8,9),false,(94253/250000)⟩, ⟨areaIndex (2,7,8),false,(61351/500000)⟩,
   ⟨areaIndex (2,3,8),false,(80311/200000)⟩, ⟨areaIndex (1,3,8),false,(193777/500000)⟩, ⟨areaIndex (0,1,8),true,(351583/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(144557/1000000)⟩, ⟨areaIndex (3,8,9),true,(38889/125000)⟩, ⟨areaIndex (3,5,8),true,(60503/500000)⟩,
   ⟨areaIndex (0,8,9),false,(352253/1000000)⟩, ⟨areaIndex (2,3,7),true,(137347/1000000)⟩, ⟨areaIndex (0,2,7),false,(418871/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,8, false⟩,[9, 441, 463, 47, 9],⟨areaIndex (0,7,8),false,(166253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[10, 442, 464, 48, 470, 2],⟨areaIndex (3,7,8),false,(76693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[11, 443, 465, 49, 31, 51],⟨areaIndex (4,7,9),true,(249129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 49, 40, 462, 464, 23, 21],⟨areaIndex (2,7,9),true,(21879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 39, 455, 14, 18, 19],⟨areaIndex (4,5,7),false,(94229/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 447, 448, 11, 68, 21, 5],⟨areaIndex (1,2,8),true,(121281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 448, 449, 12, 33, 32, 465],⟨areaIndex (1,3,8),true,(82693/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[2, 449, 450, 13, 42, 24],⟨areaIndex (3,7,8),true,(128261/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 449],⟨areaIndex (0,3,9),true,(728111/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 478, 2],⟨areaIndex (0,1,3),true,(155071/200000)⟩⟩,
   .regular ⟨.polynomial 3,[55, 41, 20],⟨areaIndex (0,2,3),true,(814161/1000000)⟩⟩, .regular ⟨.polynomial 97,[480, 58, 3],⟨areaIndex (0,3,7),true,(172303/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(172303/500000)⟩, ⟨areaIndex (0,2,3),true,(814161/1000000)⟩, ⟨areaIndex (0,1,3),true,(155071/200000)⟩,
   ⟨areaIndex (0,3,9),true,(728111/1000000)⟩, ⟨areaIndex (3,7,8),true,(128261/1000000)⟩, ⟨areaIndex (1,3,8),true,(82693/250000)⟩,
   ⟨areaIndex (1,2,8),true,(121281/1000000)⟩, ⟨areaIndex (4,5,7),false,(94229/250000)⟩, ⟨areaIndex (2,7,9),true,(21879/100000)⟩,
   ⟨areaIndex (4,7,9),true,(249129/1000000)⟩, ⟨areaIndex (3,7,8),false,(76693/500000)⟩, ⟨areaIndex (0,7,8),false,(166253/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[22, 460, 4],⟨areaIndex (2,3,8),true,(22413/62500)⟩⟩, .regular ⟨.polynomial 46,[16, 461, 5],⟨areaIndex (2,3,7),false,(90147/500000)⟩⟩,
   .regular ⟨.polynomial 47,[465, 10, 11],⟨areaIndex (2,4,9),true,(560919/1000000)⟩⟩, .regular ⟨.polynomial 79,[463, 11, 456],⟨areaIndex (2,8,9),true,(40479/100000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 8, 458],⟨areaIndex (3,5,7),true,(342267/1000000)⟩⟩, .regular ⟨.polynomial 86,[495, 76, 493, 6, 457],⟨areaIndex (0,2,5),true,(98609/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[18, 468, 12, 469, 20],⟨areaIndex (1,2,4),true,(41821/250000)⟩⟩, .regular ⟨.polynomial 67,[64, 478, 7, 19, 5],⟨areaIndex (0,1,7),true,(362751/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[65, 479, 8, 20, 32],⟨areaIndex (2,3,7),true,(36703/250000)⟩⟩, .regular ⟨.polynomial 99,[1, 472, 60, 21, 32],⟨areaIndex (1,4,7),true,(85093/500000)⟩⟩,
   .regular ⟨.polynomial 100,[10, 0, 61, 481, 34],⟨areaIndex (3,4,7),true,(21049/100000)⟩⟩, .regular ⟨.polynomial 88,[2, 465, 471, 6, 21],⟨areaIndex (2,5,7),true,(59307/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(59307/200000)⟩, ⟨areaIndex (3,4,7),true,(21049/100000)⟩, ⟨areaIndex (1,4,7),true,(85093/500000)⟩,
   ⟨areaIndex (2,3,7),true,(36703/250000)⟩, ⟨areaIndex (0,1,7),true,(362751/1000000)⟩, ⟨areaIndex (1,2,4),true,(41821/250000)⟩,
   ⟨areaIndex (0,2,5),true,(98609/1000000)⟩, ⟨areaIndex (3,5,7),true,(342267/1000000)⟩, ⟨areaIndex (2,8,9),true,(40479/100000)⟩,
   ⟨areaIndex (2,4,9),true,(560919/1000000)⟩, ⟨areaIndex (2,3,7),false,(90147/500000)⟩, ⟨areaIndex (2,3,8),true,(22413/62500)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 101,[475, 466, 0, 467, 19],⟨areaIndex (2,7,8),true,(96113/1000000)⟩⟩, .regular ⟨.polynomial 102,[2, 467, 8, 468, 20],⟨areaIndex (3,7,8),true,(68193/500000)⟩⟩,
   .regular ⟨.polynomial 68,[495, 10, 54, 13, 27],⟨areaIndex (0,2,8),true,(24631/62500)⟩⟩, .regular ⟨.polynomial 103,[496, 469, 491, 1, 26],⟨areaIndex (3,5,8),true,(25663/200000)⟩⟩,
   .regular ⟨.polynomial 104,[18, 479, 487, 76, 16, 9, 40],⟨areaIndex (2,3,4),true,(418529/1000000)⟩⟩, .regular ⟨.polynomial 22,[498, 14, 57, 0, 20, 479, 30],⟨areaIndex (0,2,4),true,(661383/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 480, 472, 1, 2, 481, 44],⟨areaIndex (3,7,8),true,(70063/500000)⟩⟩, .regular ⟨.polynomial 69,[14, 481, 473, 2, 3, 482, 29],⟨areaIndex (2,4,5),true,(539079/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[22, 7, 491, 5, 20, 26, 35],⟨areaIndex (0,1,7),true,(47617/125000)⟩⟩, .regular ⟨.polynomial 105,[3, 475, 500, 8, 15, 476, 47],⟨areaIndex (0,7,8),true,(5397/40000)⟩⟩,
   .regular ⟨.polynomial 28,[503, 0, 3],⟨areaIndex (0,3,7),true,(368051/1000000)⟩⟩, .regular ⟨.polynomial 41,[3],⟨areaIndex (2,3,4),false,(460921/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(460921/1000000)⟩, ⟨areaIndex (0,3,7),true,(368051/1000000)⟩, ⟨areaIndex (0,7,8),true,(5397/40000)⟩,
   ⟨areaIndex (0,1,7),true,(47617/125000)⟩, ⟨areaIndex (2,4,5),true,(539079/1000000)⟩, ⟨areaIndex (3,7,8),true,(70063/500000)⟩,
   ⟨areaIndex (0,2,4),true,(661383/1000000)⟩, ⟨areaIndex (2,3,4),true,(418529/1000000)⟩, ⟨areaIndex (3,5,8),true,(25663/200000)⟩,
   ⟨areaIndex (0,2,8),true,(24631/62500)⟩, ⟨areaIndex (3,7,8),true,(68193/500000)⟩, ⟨areaIndex (2,7,8),true,(96113/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[476, 495, 1, 3, 6, 17, 0],⟨areaIndex (2,4,7),false,(79781/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(79781/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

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
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  exact false_of_endpoints (l := 488) (u := 0)
    (index := areaIndex (2,4,7)) (low := (93/1000))
    (high := (79781/1000000)) hb40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpmStage0
