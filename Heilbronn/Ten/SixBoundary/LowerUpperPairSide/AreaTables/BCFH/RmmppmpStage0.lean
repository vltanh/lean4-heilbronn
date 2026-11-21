module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((232309/500000),(410321/500000)), ((173707/1000000),(518159/1000000)), ((591137/1000000),(880057/1000000)), ((611707/1000000),(907/1000)), ((591137/1000000),(880057/1000000)), ((80497/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19491/62500),(71077/100000)), ((141489/1000000),(65941/125000)), ((288697/1000000),(720949/1000000)), ((202407/500000),(394951/500000)), ((752901/1000000),(1)), ((65831/500000),(581357/1000000))]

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
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(880057/1000000)⟩, ⟨areaIndex (2,3,5),false,(945024259/1000000000)⟩, ⟨areaIndex (1,4,8),false,(128831488499/250000000000)⟩,
   ⟨areaIndex (1,4,5),false,(880057/1000000)⟩, ⟨areaIndex (1,3,8),false,(294364601791/500000000000)⟩, ⟨areaIndex (1,2,3),false,(12813189/20000000)⟩,
   ⟨areaIndex (0,2,4),false,(880057/1000000)⟩, ⟨areaIndex (0,2,3),false,(448320981203/500000000000)⟩, ⟨areaIndex (0,1,9),false,(155815304101/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(203786924629/250000000000)⟩, ⟨areaIndex (0,1,3),false,(432694587461/500000000000)⟩, ⟨areaIndex (0,1,2),false,(5796604767/10000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119943/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(76799757/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(51679018797/500000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945024259/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (128831488499/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (294364601791/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (12813189/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (448320981203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (155815304101/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (203786924629/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (432694587461/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (5796604767/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (76799757/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (51679018797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 1 2 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 1 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 0 1 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 7 0 1 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (1,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 4 0 3 5 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 7 2 3 4 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 7 2 4 5 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 7 1 4 5 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,1,2,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,2,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,3) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,4,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,5,8) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 4 0 2 3 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 7 0 1 5 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 7 1 3 5 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,1,2,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,3,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,4,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,0,1,2,5⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 8 0 1 4 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,2,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 20],⟨areaIndex (0,7,8),false,(107649/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 31, 22],⟨areaIndex (0,1,8),false,(110787/250000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 38, 32],⟨areaIndex (2,4,8),false,(508057/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 33, 45, 39, 9],⟨areaIndex (0,1,8),true,(229843/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 10, 48, 34, 46],⟨areaIndex (0,2,8),false,(549491/1000000)⟩⟩, .regular ⟨.polynomial 4,[44, 38, 41, 40, 12],⟨areaIndex (0,4,8),true,(52071/500000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 30, 49, 32, 14],⟨areaIndex (1,2,3),true,(18789/200000)⟩⟩, .regular ⟨.polynomial 6,[49, 27, 3, 29, 9],⟨areaIndex (0,1,7),true,(41681/250000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 29, 35, 33, 12],⟨areaIndex (1,2,4),true,(117311/1000000)⟩⟩, .regular ⟨.polynomial 8,[53, 25, 47, 36, 4],⟨areaIndex (1,2,5),true,(2361/25000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 25, 47, 30, 9],⟨areaIndex (1,2,7),true,(11219/100000)⟩⟩, .regular ⟨.polynomial 10,[48, 23, 42, 26, 10],⟨areaIndex (2,4,7),true,(10043/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(10043/62500)⟩, ⟨areaIndex (1,2,7),true,(11219/100000)⟩, ⟨areaIndex (1,2,5),true,(2361/25000)⟩,
   ⟨areaIndex (1,2,4),true,(117311/1000000)⟩, ⟨areaIndex (0,1,7),true,(41681/250000)⟩, ⟨areaIndex (1,2,3),true,(18789/200000)⟩,
   ⟨areaIndex (0,4,8),true,(52071/500000)⟩, ⟨areaIndex (0,2,8),false,(549491/1000000)⟩, ⟨areaIndex (0,1,8),true,(229843/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(508057/1000000)⟩, ⟨areaIndex (0,1,8),false,(110787/250000)⟩, ⟨areaIndex (0,7,8),false,(107649/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[3, 45, 33, 52, 39, 47, 22],⟨areaIndex (2,4,8),true,(269673/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 7, 29, 55, 40, 45, 19],⟨areaIndex (1,5,8),true,(130337/500000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 43, 28, 50, 32, 47, 15],⟨areaIndex (0,4,8),true,(26889/250000)⟩⟩, .regular ⟨.polynomial 14,[55, 37, 34, 7, 50, 4, 21],⟨areaIndex (1,3,7),true,(109237/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[55, 36, 1, 5, 52, 38, 13],⟨areaIndex (0,1,7),true,(100929/500000)⟩⟩, .regular ⟨.polynomial 16,[59, 33, 38, 55, 2, 7, 17],⟨areaIndex (0,1,8),true,(3263/12500)⟩⟩,
   .regular ⟨.polynomial 17,[53, 34, 31, 56, 51, 36, 19],⟨areaIndex (0,4,8),true,(107963/1000000)⟩⟩, .regular ⟨.polynomial 18,[61, 36, 51, 8, 60, 7, 22],⟨areaIndex (0,2,7),true,(51087/500000)⟩⟩,
   .regular ⟨.polynomial 19,[62, 35, 41, 0, 1, 9, 18],⟨areaIndex (2,4,7),true,(29663/125000)⟩⟩, .regular ⟨.polynomial 20,[61, 33, 40, 49, 56, 36, 27],⟨areaIndex (3,7,8),true,(19387/200000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 4, 55],⟨areaIndex (1,3,8),false,(10227/20000)⟩⟩, .regular ⟨.polynomial 22,[32, 5, 4],⟨areaIndex (1,4,8),false,(89229/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(89229/200000)⟩, ⟨areaIndex (1,3,8),false,(10227/20000)⟩, ⟨areaIndex (3,7,8),true,(19387/200000)⟩,
   ⟨areaIndex (2,4,7),true,(29663/125000)⟩, ⟨areaIndex (0,2,7),true,(51087/500000)⟩, ⟨areaIndex (0,4,8),true,(107963/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(3263/12500)⟩, ⟨areaIndex (0,1,7),true,(100929/500000)⟩, ⟨areaIndex (1,3,7),true,(109237/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(26889/250000)⟩, ⟨areaIndex (1,5,8),true,(130337/500000)⟩, ⟨areaIndex (2,4,8),true,(269673/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4, 52, 39],⟨areaIndex (0,2,8),true,(144087/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 53, 37],⟨areaIndex (0,4,7),true,(293963/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 46, 41],⟨areaIndex (1,2,8),true,(29819/100000)⟩⟩, .regular ⟨.polynomial 26,[11, 47, 5],⟨areaIndex (1,3,8),true,(74793/250000)⟩⟩,
   .support 27 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 4] ⟨areaIndex (1,2,4),true,(33629/200000)⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 6] ⟨areaIndex (1,2,3),true,(74569/500000)⟩,
   .regular ⟨.polynomial 29,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[41, 3, 64, 13, 42, 36],⟨areaIndex (1,2,8),false,(550723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[42, 4, 65, 14, 64, 55, 46],⟨areaIndex (4,5,8),true,(157587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, false⟩,[42, 55, 7, 16, 76, 58],⟨areaIndex (1,3,7),true,(58607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[43, 55, 15, 16, 78, 40],⟨areaIndex (0,2,8),false,(112491/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[44, 56, 16, 17, 76, 38],⟨areaIndex (1,5,8),false,(8609/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(8609/20000)⟩, ⟨areaIndex (0,2,8),false,(112491/250000)⟩, ⟨areaIndex (1,3,7),true,(58607/500000)⟩,
   ⟨areaIndex (4,5,8),true,(157587/1000000)⟩, ⟨areaIndex (1,2,8),false,(550723/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),true,(74569/500000)⟩, ⟨areaIndex (1,2,4),true,(33629/200000)⟩, ⟨areaIndex (1,3,8),true,(74793/250000)⟩,
   ⟨areaIndex (1,2,8),true,(29819/100000)⟩, ⟨areaIndex (0,4,7),true,(293963/1000000)⟩, ⟨areaIndex (0,2,8),true,(144087/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[45, 57, 17, 18, 76, 6, 55],⟨areaIndex (2,3,8),true,(320291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[44, 0, 70, 12, 47, 7],⟨areaIndex (1,3,8),false,(482033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,4, true⟩,[45, 1, 71, 13, 47, 9, 63],⟨areaIndex (1,4,8),false,(401813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[7, 54, 59, 28, 11, 2],⟨areaIndex (3,7,8),true,(3269/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[2, 0, 60, 6, 65, 1],⟨areaIndex (1,4,7),false,(207457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,5,8, false⟩,[2, 53, 61, 63, 5, 8],⟨areaIndex (5,7,8),false,(194721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[42, 9, 58, 29, 86, 84, 83],⟨areaIndex (0,1,8),true,(283531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[43, 10, 59, 30, 43],⟨areaIndex (2,4,8),false,(44347/100000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 4],⟨areaIndex (0,2,3),true,(352229/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 65, 5],⟨areaIndex (1,3,8),true,(157411/500000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 32, 13],⟨areaIndex (1,4,5),true,(697261/1000000)⟩⟩, .regular ⟨.polynomial 33,[34, 63, 14],⟨areaIndex (2,4,5),true,(35313/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(35313/50000)⟩, ⟨areaIndex (1,4,5),true,(697261/1000000)⟩, ⟨areaIndex (1,3,8),true,(157411/500000)⟩,
   ⟨areaIndex (0,2,3),true,(352229/500000)⟩, ⟨areaIndex (2,4,8),false,(44347/100000)⟩, ⟨areaIndex (0,1,8),true,(283531/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(194721/1000000)⟩, ⟨areaIndex (1,4,7),false,(207457/1000000)⟩, ⟨areaIndex (3,7,8),true,(3269/31250)⟩,
   ⟨areaIndex (1,4,8),false,(401813/1000000)⟩, ⟨areaIndex (1,3,8),false,(482033/1000000)⟩, ⟨areaIndex (2,3,8),true,(320291/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[1, 68, 70, 34, 9],⟨areaIndex (1,5,7),true,(110857/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 64, 69, 66, 7],⟨areaIndex (1,2,7),true,(150309/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 65, 25, 70, 18],⟨areaIndex (0,7,8),true,(96543/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 66, 71, 14, 19],⟨areaIndex (3,7,8),true,(429/4000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 19, 73, 68, 8],⟨areaIndex (1,5,8),true,(17593/62500)⟩⟩, .regular ⟨.polynomial 38,[26, 20, 74, 69, 17],⟨areaIndex (2,4,8),true,(290003/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[75, 69, 74, 0, 22],⟨areaIndex (4,7,8),true,(48043/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 70, 75, 71, 23],⟨areaIndex (5,7,8),true,(94649/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[75, 85, 70, 31, 8, 89, 25],⟨areaIndex (0,4,8),true,(114263/1000000)⟩⟩, .regular ⟨.polynomial 41,[91, 78, 86, 82, 90, 10, 66],⟨areaIndex (3,5,8),true,(25781/200000)⟩⟩,
   .regular ⟨.polynomial 15,[97, 78, 1, 8, 33, 80, 14],⟨areaIndex (0,1,7),true,(244699/1000000)⟩⟩, .regular ⟨.polynomial 42,[78, 79, 72, 9, 22, 81, 15],⟨areaIndex (1,3,7),true,(61921/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(61921/500000)⟩, ⟨areaIndex (0,1,7),true,(244699/1000000)⟩, ⟨areaIndex (3,5,8),true,(25781/200000)⟩,
   ⟨areaIndex (0,4,8),true,(114263/1000000)⟩, ⟨areaIndex (5,7,8),true,(94649/1000000)⟩, ⟨areaIndex (4,7,8),true,(48043/500000)⟩,
   ⟨areaIndex (2,4,8),true,(290003/1000000)⟩, ⟨areaIndex (1,5,8),true,(17593/62500)⟩, ⟨areaIndex (3,7,8),true,(429/4000)⟩,
   ⟨areaIndex (0,7,8),true,(96543/1000000)⟩, ⟨areaIndex (1,2,7),true,(150309/1000000)⟩, ⟨areaIndex (1,5,7),true,(110857/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[12, 80, 27, 10, 76, 82, 16],⟨areaIndex (1,5,7),true,(26003/100000)⟩⟩, .regular ⟨.polynomial 18,[103, 78, 93, 11, 102, 40, 64],⟨areaIndex (0,2,7),true,(114299/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 77, 29, 12, 83, 79, 26],⟨areaIndex (2,4,7),true,(265951/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 28, 36],⟨areaIndex (0,1,2),true,(131757/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 13, 79],⟨areaIndex (0,2,8),true,(151921/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 14, 10],⟨areaIndex (0,4,7),true,(76723/250000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 25, 3],⟨areaIndex (1,2,4),true,(208803/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 87, 82],⟨areaIndex (1,2,8),true,(336309/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 88, 16],⟨areaIndex (1,3,8),true,(81023/250000)⟩⟩, .regular ⟨.polynomial 47,[90, 16, 36],⟨areaIndex (1,4,5),true,(28723/40000)⟩⟩,
   .regular ⟨.polynomial 48,[92, 90, 15],⟨areaIndex (1,4,8),true,(141043/500000)⟩⟩, .regular ⟨.polynomial 49,[88, 86, 15],⟨areaIndex (2,5,8),true,(280649/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(280649/1000000)⟩, ⟨areaIndex (1,4,8),true,(141043/500000)⟩, ⟨areaIndex (1,4,5),true,(28723/40000)⟩,
   ⟨areaIndex (1,3,8),true,(81023/250000)⟩, ⟨areaIndex (1,2,8),true,(336309/1000000)⟩, ⟨areaIndex (1,2,4),true,(208803/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(76723/250000)⟩, ⟨areaIndex (0,2,8),true,(151921/500000)⟩, ⟨areaIndex (0,1,2),true,(131757/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(265951/1000000)⟩, ⟨areaIndex (0,2,7),true,(114299/1000000)⟩, ⟨areaIndex (1,5,7),true,(26003/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 34] ⟨areaIndex (1,2,3),true,(177841/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[83, 4, 106, 30, 84, 78],⟨areaIndex (1,2,8),false,(274483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[84, 5, 107, 31, 106, 4, 88],⟨areaIndex (4,5,8),true,(80087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,3, false⟩,[84, 97, 9, 16, 118, 100],⟨areaIndex (1,3,7),true,(125287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[85, 5, 19, 33, 85],⟨areaIndex (0,1,8),false,(418799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[86, 6, 20, 34, 13, 83],⟨areaIndex (0,2,8),false,(433679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[87, 7, 21, 35, 119, 81],⟨areaIndex (1,5,8),false,(83993/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[88, 8, 22, 36, 34, 6, 98],⟨areaIndex (2,3,8),true,(330333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[87, 0, 113, 15, 90, 7],⟨areaIndex (1,3,8),false,(231967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,4, true⟩,[88, 1, 114, 16, 90, 14, 106],⟨areaIndex (1,4,8),false,(95167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[8, 97, 102, 32, 39, 17],⟨areaIndex (0,7,8),true,(49753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[9, 98, 103, 33, 14, 3],⟨areaIndex (3,7,8),true,(22173/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(22173/200000)⟩, ⟨areaIndex (0,7,8),true,(49753/500000)⟩, ⟨areaIndex (1,4,8),false,(95167/250000)⟩,
   ⟨areaIndex (1,3,8),false,(231967/500000)⟩, ⟨areaIndex (2,3,8),true,(330333/1000000)⟩, ⟨areaIndex (1,5,8),false,(83993/200000)⟩,
   ⟨areaIndex (0,2,8),false,(433679/1000000)⟩, ⟨areaIndex (0,1,8),false,(418799/1000000)⟩, ⟨areaIndex (1,3,7),true,(125287/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(80087/500000)⟩, ⟨areaIndex (1,2,8),false,(274483/500000)⟩, ⟨areaIndex (1,2,3),true,(177841/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,8, false⟩,[10, 99, 104, 34, 13, 30],⟨areaIndex (4,7,8),true,(96917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[11, 100, 105, 35, 32, 13],⟨areaIndex (5,7,8),true,(95231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,3, true⟩,[5, 2, 106, 10, 5],⟨areaIndex (1,3,7),false,(260069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[6, 3, 107, 11, 112, 5],⟨areaIndex (1,4,7),false,(91301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,5,8, false⟩,[6, 3, 108, 110, 9, 13],⟨areaIndex (5,7,8),false,(175633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[89, 14, 17, 35, 25, 131, 130],⟨areaIndex (0,1,8),true,(4558/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[90, 15, 18, 36, 90],⟨areaIndex (2,4,8),false,(219617/500000)⟩⟩, .regular ⟨.polynomial 0,[8, 111],⟨areaIndex (0,1,4),true,(174839/250000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 125, 12],⟨areaIndex (0,2,3),true,(29087/40000)⟩⟩, .regular ⟨.polynomial 2,[28, 36, 39],⟨areaIndex (0,2,4),true,(177027/250000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 11, 109],⟨areaIndex (0,2,8),true,(61361/200000)⟩⟩, .regular ⟨.polynomial 51,[17, 12, 110],⟨areaIndex (0,2,7),false,(241173/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(241173/1000000)⟩, ⟨areaIndex (0,2,8),true,(61361/200000)⟩, ⟨areaIndex (0,2,4),true,(177027/250000)⟩,
   ⟨areaIndex (0,2,3),true,(29087/40000)⟩, ⟨areaIndex (0,1,4),true,(174839/250000)⟩, ⟨areaIndex (2,4,8),false,(219617/500000)⟩,
   ⟨areaIndex (0,1,8),true,(4558/15625)⟩, ⟨areaIndex (5,7,8),false,(175633/1000000)⟩, ⟨areaIndex (1,4,7),false,(91301/500000)⟩,
   ⟨areaIndex (1,3,7),false,(260069/1000000)⟩, ⟨areaIndex (5,7,8),true,(95231/1000000)⟩, ⟨areaIndex (4,7,8),true,(96917/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 52,[27, 43, 38],⟨areaIndex (1,3,5),true,(146897/200000)⟩⟩, .regular ⟨.polynomial 31,[21, 117, 13],⟨areaIndex (1,3,8),true,(5143/15625)⟩⟩,
   .regular ⟨.polynomial 32,[27, 45, 23],⟨areaIndex (1,4,5),true,(180937/250000)⟩⟩, .regular ⟨.polynomial 53,[121, 119, 14],⟨areaIndex (1,4,8),true,(282917/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 28, 25],⟨areaIndex (2,4,5),true,(365413/500000)⟩⟩, .regular ⟨.polynomial 54,[118, 116, 15],⟨areaIndex (2,5,8),true,(281231/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 2, 34, 127, 21],⟨areaIndex (1,2,4),true,(54949/250000)⟩⟩, .regular ⟨.polynomial 35,[42, 118, 123, 120, 14],⟨areaIndex (1,2,7),true,(93467/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 119, 9, 124, 30],⟨areaIndex (0,7,8),true,(50697/500000)⟩⟩, .regular ⟨.polynomial 55,[138, 52, 134, 7, 28],⟨areaIndex (3,5,8),true,(339/2500)⟩⟩,
   .regular ⟨.polynomial 37,[8, 121, 126, 26, 32],⟨areaIndex (3,7,8),true,(55861/500000)⟩⟩, .regular ⟨.polynomial 38,[39, 32, 7, 5, 16],⟨areaIndex (1,5,8),true,(60757/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(60757/200000)⟩, ⟨areaIndex (3,7,8),true,(55861/500000)⟩, ⟨areaIndex (3,5,8),true,(339/2500)⟩,
   ⟨areaIndex (0,7,8),true,(50697/500000)⟩, ⟨areaIndex (1,2,7),true,(93467/500000)⟩, ⟨areaIndex (1,2,4),true,(54949/250000)⟩,
   ⟨areaIndex (2,5,8),true,(281231/1000000)⟩, ⟨areaIndex (2,4,5),true,(365413/500000)⟩, ⟨areaIndex (1,4,8),true,(282917/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(180937/250000)⟩, ⟨areaIndex (1,3,8),true,(5143/15625)⟩, ⟨areaIndex (1,3,5),true,(146897/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[40, 33, 8, 6, 29],⟨areaIndex (2,4,8),true,(79431/250000)⟩⟩, .regular ⟨.polynomial 40,[1, 124, 129, 7, 35],⟨areaIndex (5,7,8),true,(99107/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 0, 130, 35, 31],⟨areaIndex (4,7,8),true,(20447/200000)⟩⟩, .regular ⟨.polynomial 57,[9, 0, 126, 36, 20],⟨areaIndex (5,7,8),true,(24843/250000)⟩⟩,
   .regular ⟨.polynomial 13,[131, 141, 126, 17, 11, 145, 81],⟨areaIndex (0,4,8),true,(29673/250000)⟩⟩, .regular ⟨.polynomial 58,[20, 13, 146, 10, 18, 138, 122],⟨areaIndex (2,3,8),true,(41909/125000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 134, 1, 10, 19, 136, 23],⟨areaIndex (0,1,7),true,(66351/250000)⟩⟩, .regular ⟨.polynomial 42,[134, 135, 128, 11, 1, 137, 24],⟨areaIndex (1,3,7),true,(135963/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 136, 41, 12, 14, 138, 25],⟨areaIndex (1,5,7),true,(282453/1000000)⟩⟩, .regular ⟨.polynomial 59,[158, 132, 146, 13, 27, 134, 38],⟨areaIndex (0,2,7),true,(126589/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 133, 12, 14, 20, 135, 39],⟨areaIndex (2,3,7),true,(295897/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 134, 44, 15, 19, 136, 40],⟨areaIndex (2,4,7),true,(294219/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(294219/1000000)⟩, ⟨areaIndex (2,3,7),true,(295897/1000000)⟩, ⟨areaIndex (0,2,7),true,(126589/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(282453/1000000)⟩, ⟨areaIndex (1,3,7),true,(135963/1000000)⟩, ⟨areaIndex (0,1,7),true,(66351/250000)⟩,
   ⟨areaIndex (2,3,8),true,(41909/125000)⟩, ⟨areaIndex (0,4,8),true,(29673/250000)⟩, ⟨areaIndex (5,7,8),true,(24843/250000)⟩,
   ⟨areaIndex (4,7,8),true,(20447/200000)⟩, ⟨areaIndex (5,7,8),true,(99107/1000000)⟩, ⟨areaIndex (2,4,8),true,(79431/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 61,[5, 24, 16],⟨areaIndex (0,1,2),true,(42233/200000)⟩⟩, .regular ⟨.polynomial 62,[26, 154, 7],⟨areaIndex (0,2,3),true,(735077/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 17, 137],⟨areaIndex (0,2,8),true,(320983/1000000)⟩⟩, .regular ⟨.polynomial 63,[19, 36, 4],⟨areaIndex (1,2,3),true,(111381/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 36, 4],⟨areaIndex (1,2,4),true,(298551/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 145, 140],⟨areaIndex (1,2,8),true,(186467/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 146, 19],⟨areaIndex (1,3,8),true,(68137/200000)⟩⟩, .regular ⟨.polynomial 47,[27, 19, 52],⟨areaIndex (1,4,5),true,(186719/250000)⟩⟩,
   .regular ⟨.polynomial 48,[150, 148, 17],⟨areaIndex (1,4,8),true,(57647/200000)⟩⟩, .regular ⟨.polynomial 49,[146, 144, 17],⟨areaIndex (2,5,8),true,(71343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[140, 3, 163, 40, 141, 135],⟨areaIndex (1,2,8),false,(547797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[141, 4, 164, 41, 163, 3, 145],⟨areaIndex (4,5,8),true,(163269/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(163269/1000000)⟩, ⟨areaIndex (1,2,8),false,(547797/1000000)⟩, ⟨areaIndex (2,5,8),true,(71343/250000)⟩,
   ⟨areaIndex (1,4,8),true,(57647/200000)⟩, ⟨areaIndex (1,4,5),true,(186719/250000)⟩, ⟨areaIndex (1,3,8),true,(68137/200000)⟩,
   ⟨areaIndex (1,2,8),true,(186467/500000)⟩, ⟨areaIndex (1,2,4),true,(298551/1000000)⟩, ⟨areaIndex (1,2,3),true,(111381/500000)⟩,
   ⟨areaIndex (0,2,8),true,(320983/1000000)⟩, ⟨areaIndex (0,2,3),true,(735077/1000000)⟩, ⟨areaIndex (0,1,2),true,(42233/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[141, 3, 19, 42, 141],⟨areaIndex (0,1,8),false,(408221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[142, 4, 20, 43, 12, 139],⟨areaIndex (0,2,8),false,(20499/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[143, 5, 21, 44, 175, 137],⟨areaIndex (1,5,8),false,(407843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[144, 6, 22, 45, 13, 11, 154],⟨areaIndex (2,3,8),true,(44053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[143, 0, 169, 13, 146, 12],⟨areaIndex (1,3,8),false,(442731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,4, true⟩,[144, 1, 170, 14, 146, 12, 162],⟨areaIndex (1,4,8),false,(8821/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[145, 2, 171, 15, 144, 157],⟨areaIndex (2,4,8),false,(215397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[8, 154, 159, 35, 49, 16],⟨areaIndex (0,7,8),true,(104017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[9, 155, 160, 36, 13, 4],⟨areaIndex (3,7,8),true,(117669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, false⟩,[10, 156, 161, 37, 12, 32],⟨areaIndex (4,7,8),true,(51437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[11, 157, 162, 38, 34, 12],⟨areaIndex (5,7,8),true,(100021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[6, 2, 163, 27, 168, 5],⟨areaIndex (1,4,7),false,(3817/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(3817/25000)⟩, ⟨areaIndex (5,7,8),true,(100021/1000000)⟩, ⟨areaIndex (4,7,8),true,(51437/500000)⟩,
   ⟨areaIndex (3,7,8),true,(117669/1000000)⟩, ⟨areaIndex (0,7,8),true,(104017/1000000)⟩, ⟨areaIndex (2,4,8),false,(215397/500000)⟩,
   ⟨areaIndex (1,4,8),false,(8821/25000)⟩, ⟨areaIndex (1,3,8),false,(442731/1000000)⟩, ⟨areaIndex (2,3,8),true,(44053/125000)⟩,
   ⟨areaIndex (1,5,8),false,(407843/1000000)⟩, ⟨areaIndex (0,2,8),false,(20499/50000)⟩, ⟨areaIndex (0,1,8),false,(408221/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,5,8, false⟩,[6, 2, 164, 166, 9, 12],⟨areaIndex (5,7,8),false,(29963/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[145, 13, 15, 36, 24, 53, 186],⟨areaIndex (0,1,8),true,(155771/500000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 33, 17],⟨areaIndex (0,1,4),true,(718469/1000000)⟩⟩, .regular ⟨.polynomial 51,[29, 7, 162],⟨areaIndex (0,2,8),true,(161803/500000)⟩⟩,
   .regular ⟨.polynomial 64,[35, 8, 6],⟨areaIndex (0,4,7),true,(325583/1000000)⟩⟩, .regular ⟨.polynomial 31,[33, 169, 8],⟨areaIndex (1,3,8),true,(43329/125000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 42, 18],⟨areaIndex (1,4,5),true,(755289/1000000)⟩⟩, .regular ⟨.polynomial 53,[173, 171, 9],⟨areaIndex (1,4,8),true,(144437/500000)⟩⟩,
   .regular ⟨.polynomial 54,[169, 167, 9],⟨areaIndex (2,5,8),true,(286021/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 168, 173, 170, 8],⟨areaIndex (1,2,7),true,(58267/250000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 2, 41, 28, 15],⟨areaIndex (0,1,8),true,(79937/250000)⟩⟩, .regular ⟨.polynomial 65,[7, 3, 42, 29, 22],⟨areaIndex (2,4,8),true,(337429/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(337429/1000000)⟩, ⟨areaIndex (0,1,8),true,(79937/250000)⟩, ⟨areaIndex (1,2,7),true,(58267/250000)⟩,
   ⟨areaIndex (2,5,8),true,(286021/1000000)⟩, ⟨areaIndex (1,4,8),true,(144437/500000)⟩, ⟨areaIndex (1,4,5),true,(755289/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(43329/125000)⟩, ⟨areaIndex (0,4,7),true,(325583/1000000)⟩, ⟨areaIndex (0,2,8),true,(161803/500000)⟩,
   ⟨areaIndex (0,1,4),true,(718469/1000000)⟩, ⟨areaIndex (0,1,8),true,(155771/500000)⟩, ⟨areaIndex (5,7,8),false,(29963/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 66,[1, 3, 185, 30, 22],⟨areaIndex (1,5,8),true,(307667/1000000)⟩⟩, .regular ⟨.polynomial 67,[2, 170, 190, 5, 20],⟨areaIndex (0,4,8),true,(127847/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[191, 1, 187, 8, 25],⟨areaIndex (3,5,8),true,(7453/50000)⟩⟩, .regular ⟨.polynomial 68,[1, 6, 188, 3, 25],⟨areaIndex (4,5,8),true,(82867/500000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 0, 8, 7, 21],⟨areaIndex (1,5,8),true,(335269/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 176, 181, 8, 30],⟨areaIndex (5,7,8),true,(26369/250000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 3, 1, 175, 25],⟨areaIndex (4,5,8),true,(33537/200000)⟩⟩, .regular ⟨.polynomial 56,[11, 1, 183, 0, 28],⟨areaIndex (4,7,8),true,(22589/200000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 0, 179, 1, 25],⟨areaIndex (5,7,8),true,(27797/250000)⟩⟩, .regular ⟨.polynomial 59,[206, 180, 194, 11, 10, 182, 30],⟨areaIndex (0,2,7),true,(2301/15625)⟩⟩,
   .regular ⟨.polynomial 44,[15, 181, 3, 12, 14, 183, 31],⟨areaIndex (2,4,7),true,(13357/40000)⟩⟩, .regular ⟨.polynomial 70,[20, 2, 199, 187, 208, 3, 170],⟨areaIndex (0,7,8),true,(22507/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(22507/200000)⟩, ⟨areaIndex (2,4,7),true,(13357/40000)⟩, ⟨areaIndex (0,2,7),true,(2301/15625)⟩,
   ⟨areaIndex (5,7,8),true,(27797/250000)⟩, ⟨areaIndex (4,7,8),true,(22589/200000)⟩, ⟨areaIndex (4,5,8),true,(33537/200000)⟩,
   ⟨areaIndex (5,7,8),true,(26369/250000)⟩, ⟨areaIndex (1,5,8),true,(335269/1000000)⟩, ⟨areaIndex (4,5,8),true,(82867/500000)⟩,
   ⟨areaIndex (3,5,8),true,(7453/50000)⟩, ⟨areaIndex (0,4,8),true,(127847/1000000)⟩, ⟨areaIndex (1,5,8),true,(307667/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 71,[2, 19, 1],⟨areaIndex (0,2,4),true,(201693/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 1, 184],⟨areaIndex (0,2,8),true,(352799/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 26, 3],⟨areaIndex (1,2,4),true,(414313/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 191, 186],⟨areaIndex (1,2,8),true,(104767/250000)⟩⟩,
   .regular ⟨.polynomial 48,[194, 192, 8],⟨areaIndex (1,4,8),true,(59789/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[182, 0, 15, 18, 182],⟨areaIndex (0,1,8),false,(97089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[183, 1, 16, 19, 5, 3],⟨areaIndex (2,4,8),true,(360853/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(360853/1000000)⟩, ⟨areaIndex (0,1,8),false,(97089/250000)⟩, ⟨areaIndex (1,4,8),true,(59789/200000)⟩,
   ⟨areaIndex (1,2,8),true,(104767/250000)⟩, ⟨areaIndex (1,2,4),true,(414313/1000000)⟩, ⟨areaIndex (0,2,8),true,(352799/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(201693/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,2,4), 8,1,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,2,4),false,(880057/1000000)⟩, ⟨areaIndex (2,4,8),true,(360853/1000000)⟩, ⟨areaIndex (0,4,8),true,(127847/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(352799/1000000)⟩, ⟨areaIndex (0,1,8),false,(97089/250000)⟩, ⟨areaIndex (1,2,8),true,(104767/250000)⟩,
   ⟨areaIndex (1,4,8),true,(59789/200000)⟩]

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
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hsub : zeroInputs.all (state14.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-786085067/176011400000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmpStage0
