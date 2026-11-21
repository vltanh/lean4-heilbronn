module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153821/250000)), ((21139/200000),(290083/1000000)), ((462399/1000000),(881577/1000000)), ((436761/1000000),(907/1000)), ((21139/200000),(290083/1000000)), ((646773/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((335177/1000000),(1209/1600)), ((212863/1000000),(617281/1000000)), ((457513/1000000),(810211/1000000)), ((483703/1000000),(53563/62500)), ((71/100),(1)), ((119863/1000000),(14673/25000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(20224805527/25000000000)⟩, ⟨areaIndex (2,4,9),false,(2334242849/3125000000)⟩,
   ⟨areaIndex (2,3,8),false,(30382219149/62500000000)⟩, ⟨areaIndex (2,3,4),false,(107641441/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(20779283783/31250000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(147429/200000)⟩, ⟨areaIndex (0,1,4),false,(290083/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(419917/1000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(709917/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(43079/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(3795699001/15625000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (20224805527/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (2334242849/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (30382219149/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (107641441/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (20779283783/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (147429/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (290083/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (419917/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (709917/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (43079/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3795699001/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 7 2 3 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,8) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (3,4,9) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 3 4 5 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 5 1 2 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 7 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,4,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 33],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 37, 22],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 48, 53, 52, 13],⟨areaIndex (0,2,5),true,(6731/62500)⟩⟩, .regular ⟨.polynomial 3,[46, 32, 43, 34, 5],⟨areaIndex (1,2,3),true,(5393/50000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 24, 43, 33, 8],⟨areaIndex (1,3,9),true,(22323/200000)⟩⟩, .regular ⟨.polynomial 5,[48, 26, 44, 31, 9],⟨areaIndex (1,4,8),true,(248617/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 23, 30, 28, 5],⟨areaIndex (2,3,7),true,(117491/1000000)⟩⟩, .regular ⟨.polynomial 7,[43, 22, 39, 28, 5],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 41, 29, 50, 34, 45, 11],⟨areaIndex (1,4,7),true,(203939/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 35, 27, 59, 56, 37, 13],⟨areaIndex (0,5,8),true,(128043/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 52, 45, 3, 48, 37, 16],⟨areaIndex (2,5,7),true,(95727/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 35, 32, 53, 47, 38, 9],⟨areaIndex (2,3,7),true,(96321/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(96321/500000)⟩, ⟨areaIndex (2,5,7),true,(95727/1000000)⟩, ⟨areaIndex (0,5,8),true,(128043/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(203939/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (2,3,7),true,(117491/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(248617/1000000)⟩, ⟨areaIndex (1,3,9),true,(22323/200000)⟩, ⟨areaIndex (1,2,3),true,(5393/50000)⟩,
   ⟨areaIndex (0,2,5),true,(6731/62500)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 2, 30],⟨areaIndex (0,3,5),true,(314043/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 7, 34],⟨areaIndex (1,3,8),false,(34543/62500)⟩⟩,
   .regular ⟨.polynomial 14,[3, 38, 28],⟨areaIndex (2,5,8),true,(281727/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 7, 30],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [57, 2] ⟨areaIndex (1,2,3),true,(64133/500000)⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(64133/500000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 31, 63, 64, 71, 60, 59],⟨areaIndex (1,2,7),true,(58233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 44, 53, 0, 55, 48, 36],⟨areaIndex (4,5,7),true,(96551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[27, 43, 12, 58, 61, 50, 46],⟨areaIndex (2,7,9),true,(56171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[28, 43, 16, 58, 5, 53],⟨areaIndex (2,3,8),true,(28731/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[29, 44, 17, 59, 18, 7],⟨areaIndex (3,8,9),true,(10063/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(10063/100000)⟩, ⟨areaIndex (2,3,8),true,(28731/125000)⟩, ⟨areaIndex (2,7,9),true,(56171/500000)⟩,
   ⟨areaIndex (4,5,7),true,(96551/1000000)⟩, ⟨areaIndex (1,2,7),true,(58233/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(64133/500000)⟩, ⟨areaIndex (1,2,3),true,(64133/500000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩,
   ⟨areaIndex (2,5,8),true,(281727/1000000)⟩, ⟨areaIndex (1,3,8),false,(34543/62500)⟩, ⟨areaIndex (0,3,5),true,(314043/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[28, 46, 51, 12, 54, 52],⟨areaIndex (2,5,7),true,(19719/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[29, 46, 51, 2, 22, 12, 71],⟨areaIndex (0,5,8),true,(166203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[30, 47, 52, 3, 9, 32],⟨areaIndex (1,3,8),false,(494123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[8, 45, 12, 4, 58, 50],⟨areaIndex (3,4,8),true,(94727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[29, 41, 6, 3, 54, 44, 43],⟨areaIndex (4,7,8),true,(57191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[29, 44, 5, 1, 48, 8, 42],⟨areaIndex (5,7,8),true,(118439/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[63, 1],⟨areaIndex (1,3,4),true,(89279/125000)⟩⟩, .regular ⟨.polynomial 19,[64, 1],⟨areaIndex (1,3,5),true,(718289/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 6, 50],⟨areaIndex (0,3,5),true,(352203/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 66, 57],⟨areaIndex (1,2,8),true,(151233/500000)⟩⟩,
   .regular ⟨.polynomial 1,[40, 70, 6],⟨areaIndex (1,4,8),false,(260289/500000)⟩⟩, .regular ⟨.polynomial 22,[62, 59, 6],⟨areaIndex (2,4,8),true,(150191/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150191/500000)⟩, ⟨areaIndex (1,4,8),false,(260289/500000)⟩, ⟨areaIndex (1,2,8),true,(151233/500000)⟩,
   ⟨areaIndex (0,3,5),true,(352203/1000000)⟩, ⟨areaIndex (1,3,5),true,(718289/1000000)⟩, ⟨areaIndex (1,3,4),true,(89279/125000)⟩,
   ⟨areaIndex (5,7,8),true,(118439/1000000)⟩, ⟨areaIndex (4,7,8),true,(57191/500000)⟩, ⟨areaIndex (3,4,8),true,(94727/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(494123/1000000)⟩, ⟨areaIndex (0,5,8),true,(166203/1000000)⟩, ⟨areaIndex (2,5,7),true,(19719/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[8, 12, 51],⟨areaIndex (3,4,9),true,(288357/1000000)⟩⟩, .regular ⟨.polynomial 24,[55, 54, 7],⟨areaIndex (3,5,7),true,(304439/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 10, 74, 69, 44],⟨areaIndex (2,3,8),true,(14381/62500)⟩⟩, .regular ⟨.polynomial 4,[22, 2, 8, 68, 43],⟨areaIndex (1,3,9),true,(60043/500000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 3, 0, 12, 46],⟨areaIndex (3,8,9),true,(102679/1000000)⟩⟩, .regular ⟨.polynomial 27,[72, 59, 2, 64, 22],⟨areaIndex (3,4,8),true,(2961/31250)⟩⟩,
   .regular ⟨.polynomial 28,[77, 57, 76, 58, 7],⟨areaIndex (4,5,9),true,(93899/1000000)⟩⟩, .regular ⟨.polynomial 29,[94, 73, 10, 25, 48],⟨areaIndex (0,2,5),true,(55403/500000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 77, 2, 24, 8, 81, 47],⟨areaIndex (1,4,7),true,(106469/500000)⟩⟩, .regular ⟨.polynomial 30,[24, 74, 58, 76, 2, 33, 26],⟨areaIndex (4,7,9),true,(101003/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 26, 81, 34, 14, 73, 52],⟨areaIndex (2,5,7),true,(4383/40000)⟩⟩, .regular ⟨.polynomial 11,[16, 71, 5, 27, 83, 74, 12],⟨areaIndex (2,3,7),true,(49659/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(49659/250000)⟩, ⟨areaIndex (2,5,7),true,(4383/40000)⟩, ⟨areaIndex (4,7,9),true,(101003/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(106469/500000)⟩, ⟨areaIndex (0,2,5),true,(55403/500000)⟩, ⟨areaIndex (4,5,9),true,(93899/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(2961/31250)⟩, ⟨areaIndex (3,8,9),true,(102679/1000000)⟩, ⟨areaIndex (1,3,9),true,(60043/500000)⟩,
   ⟨areaIndex (2,3,8),true,(14381/62500)⟩, ⟨areaIndex (3,5,7),true,(304439/1000000)⟩, ⟨areaIndex (3,4,9),true,(288357/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[91, 66, 12, 16, 14, 71, 29],⟨areaIndex (1,4,8),true,(143283/500000)⟩⟩, .regular ⟨.polynomial 32,[76, 27, 3],⟨areaIndex (2,4,9),true,(61269/200000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 74, 20],⟨areaIndex (2,5,8),true,(160507/500000)⟩⟩, .regular ⟨.polynomial 33,[9, 68, 22],⟨areaIndex (3,4,7),true,(151067/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 11, 67],⟨areaIndex (3,4,9),true,(290431/1000000)⟩⟩, .support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 26] ⟨areaIndex (1,2,3),true,(15637/100000)⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(15637/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 67, 99, 100, 107, 21, 95],⟨areaIndex (1,2,7),true,(59713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[62, 4, 11, 93, 96, 85, 6],⟨areaIndex (2,7,9),true,(57593/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[63, 15, 8, 93, 3, 88],⟨areaIndex (2,3,8),true,(233077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[64, 16, 9, 94, 18, 5],⟨areaIndex (3,8,9),true,(10333/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[63, 17, 23, 1, 15, 26, 105],⟨areaIndex (0,5,8),true,(1483/8000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1483/8000)⟩, ⟨areaIndex (3,8,9),true,(10333/100000)⟩, ⟨areaIndex (2,3,8),true,(233077/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(57593/500000)⟩, ⟨areaIndex (1,2,7),true,(59713/500000)⟩, ⟨areaIndex (1,2,5),true,(15637/100000)⟩,
   ⟨areaIndex (1,2,3),true,(15637/100000)⟩, ⟨areaIndex (3,4,9),true,(290431/1000000)⟩, ⟨areaIndex (3,4,7),true,(151067/500000)⟩,
   ⟨areaIndex (2,5,8),true,(160507/500000)⟩, ⟨areaIndex (2,4,9),true,(61269/200000)⟩, ⟨areaIndex (1,4,8),true,(143283/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[64, 18, 24, 2, 69, 68],⟨areaIndex (1,2,8),false,(165487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[65, 19, 25, 3, 7, 67],⟨areaIndex (1,3,8),false,(58343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[43, 80, 11, 4, 93, 85],⟨areaIndex (3,4,8),true,(47529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[64, 76, 6, 16, 27, 79, 78],⟨areaIndex (4,7,8),true,(2921/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[64, 79, 5, 1, 26, 43, 77],⟨areaIndex (5,7,8),true,(60931/500000)⟩⟩, .regular ⟨.polynomial 0,[98, 1],⟨areaIndex (1,3,4),true,(71669/100000)⟩⟩,
   .regular ⟨.polynomial 19,[99, 1],⟨areaIndex (1,3,5),true,(45107/62500)⟩⟩, .regular ⟨.polynomial 20,[114, 7, 85],⟨areaIndex (0,3,5),true,(2971/8000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 101, 92],⟨areaIndex (1,2,8),true,(152713/500000)⟩⟩, .regular ⟨.polynomial 1,[75, 105, 6],⟨areaIndex (1,4,8),false,(520247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[74, 34, 7],⟨areaIndex (2,3,8),false,(116423/250000)⟩⟩, .regular ⟨.polynomial 22,[98, 95, 7],⟨areaIndex (2,4,8),true,(7571/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(7571/25000)⟩, ⟨areaIndex (2,3,8),false,(116423/250000)⟩, ⟨areaIndex (1,4,8),false,(520247/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(152713/500000)⟩, ⟨areaIndex (0,3,5),true,(2971/8000)⟩, ⟨areaIndex (1,3,5),true,(45107/62500)⟩,
   ⟨areaIndex (1,3,4),true,(71669/100000)⟩, ⟨areaIndex (5,7,8),true,(60931/500000)⟩, ⟨areaIndex (4,7,8),true,(2921/25000)⟩,
   ⟨areaIndex (3,4,8),true,(47529/500000)⟩, ⟨areaIndex (1,3,8),false,(58343/125000)⟩, ⟨areaIndex (1,2,8),false,(165487/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 35,[99, 15, 26],⟨areaIndex (2,4,9),true,(309189/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 14, 88],⟨areaIndex (3,4,9),true,(72847/250000)⟩⟩,
   .regular ⟨.polynomial 24,[92, 91, 9],⟨areaIndex (3,5,7),true,(153931/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 12, 111, 106, 81],⟨areaIndex (2,3,8),true,(233131/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[22, 2, 10, 105, 80],⟨areaIndex (1,3,9),true,(16289/125000)⟩⟩, .regular ⟨.polynomial 26,[113, 3, 0, 14, 83],⟨areaIndex (3,8,9),true,(26189/250000)⟩⟩,
   .regular ⟨.polynomial 27,[109, 96, 2, 101, 59],⟨areaIndex (3,4,8),true,(11883/125000)⟩⟩, .regular ⟨.polynomial 28,[114, 94, 113, 95, 9],⟨areaIndex (4,5,9),true,(93959/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[131, 110, 12, 25, 85],⟨areaIndex (0,2,5),true,(123831/1000000)⟩⟩, .regular ⟨.polynomial 8,[112, 114, 2, 25, 9, 118, 10],⟨areaIndex (1,4,7),true,(4469/20000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 26, 9, 119, 111, 0, 86],⟨areaIndex (1,7,9),true,(48967/500000)⟩⟩, .regular ⟨.polynomial 30,[62, 112, 96, 114, 3, 35, 64],⟨areaIndex (4,7,9),true,(101637/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(101637/1000000)⟩, ⟨areaIndex (1,7,9),true,(48967/500000)⟩, ⟨areaIndex (1,4,7),true,(4469/20000)⟩,
   ⟨areaIndex (0,2,5),true,(123831/1000000)⟩, ⟨areaIndex (4,5,9),true,(93959/1000000)⟩, ⟨areaIndex (3,4,8),true,(11883/125000)⟩,
   ⟨areaIndex (3,8,9),true,(26189/250000)⟩, ⟨areaIndex (1,3,9),true,(16289/125000)⟩, ⟨areaIndex (2,3,8),true,(233131/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(153931/500000)⟩, ⟨areaIndex (3,4,9),true,(72847/250000)⟩, ⟨areaIndex (2,4,9),true,(309189/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[107, 28, 119, 36, 17, 111, 90],⟨areaIndex (2,5,7),true,(110947/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 109, 6, 29, 121, 112, 15],⟨areaIndex (2,3,7),true,(199813/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[129, 104, 14, 19, 17, 109, 67],⟨areaIndex (1,4,8),true,(289959/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 4, 3],⟨areaIndex (1,4,9),true,(423021/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[115, 31, 4],⟨areaIndex (2,4,9),true,(309823/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 113, 24],⟨areaIndex (2,5,8),true,(325809/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 107, 26],⟨areaIndex (3,4,7),true,(38113/125000)⟩⟩, .regular ⟨.polynomial 15,[12, 13, 106],⟨areaIndex (3,4,9),true,(14641/50000)⟩⟩,
   .support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 30] ⟨areaIndex (1,2,3),true,(6643/40000)⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(6643/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[104, 106, 138, 139, 146, 25, 134],⟨areaIndex (1,2,7),true,(599/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[34, 119, 128, 0, 130, 123, 111],⟨areaIndex (4,5,7),true,(96567/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(96567/1000000)⟩, ⟨areaIndex (1,2,7),true,(599/5000)⟩, ⟨areaIndex (1,2,5),true,(6643/40000)⟩,
   ⟨areaIndex (1,2,3),true,(6643/40000)⟩, ⟨areaIndex (3,4,9),true,(14641/50000)⟩, ⟨areaIndex (3,4,7),true,(38113/125000)⟩,
   ⟨areaIndex (2,5,8),true,(325809/1000000)⟩, ⟨areaIndex (2,4,9),true,(309823/1000000)⟩, ⟨areaIndex (1,4,9),true,(423021/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(289959/1000000)⟩, ⟨areaIndex (2,3,7),true,(199813/1000000)⟩, ⟨areaIndex (2,5,7),true,(110947/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[102, 5, 14, 133, 136, 125, 7],⟨areaIndex (2,7,9),true,(115547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[103, 18, 10, 133, 4, 128],⟨areaIndex (2,3,8),true,(234163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[104, 19, 11, 134, 21, 6],⟨areaIndex (3,8,9),true,(26301/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[103, 20, 27, 1, 18, 31, 145],⟨areaIndex (0,5,8),true,(194301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[104, 21, 28, 2, 109, 108],⟨areaIndex (1,2,8),false,(330717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[105, 22, 29, 3, 8, 107],⟨areaIndex (1,3,8),false,(462739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[83, 120, 12, 4, 133, 125],⟨areaIndex (3,4,8),true,(95169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[104, 116, 6, 18, 31, 119, 118],⟨areaIndex (4,7,8),true,(58561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[104, 119, 5, 1, 29, 8, 117],⟨areaIndex (5,7,8),true,(122333/1000000)⟩⟩, .regular ⟨.polynomial 0,[138, 1],⟨areaIndex (1,3,4),true,(179243/250000)⟩⟩,
   .regular ⟨.polynomial 19,[139, 1],⟨areaIndex (1,3,5),true,(722183/1000000)⟩⟩, .regular ⟨.polynomial 20,[154, 7, 125],⟨areaIndex (0,3,5),true,(380301/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(380301/1000000)⟩, ⟨areaIndex (1,3,5),true,(722183/1000000)⟩, ⟨areaIndex (1,3,4),true,(179243/250000)⟩,
   ⟨areaIndex (5,7,8),true,(122333/1000000)⟩, ⟨areaIndex (4,7,8),true,(58561/500000)⟩, ⟨areaIndex (3,4,8),true,(95169/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(462739/1000000)⟩, ⟨areaIndex (1,2,8),false,(330717/500000)⟩, ⟨areaIndex (0,5,8),true,(194301/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(26301/250000)⟩, ⟨areaIndex (2,3,8),true,(234163/1000000)⟩, ⟨areaIndex (2,7,9),true,(115547/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[13, 141, 132],⟨areaIndex (1,2,8),true,(1529/5000)⟩⟩, .regular ⟨.polynomial 1,[115, 145, 6],⟨areaIndex (1,4,8),false,(65017/125000)⟩⟩,
   .regular ⟨.polynomial 34,[114, 38, 7],⟨areaIndex (2,3,8),false,(463123/1000000)⟩⟩, .regular ⟨.polynomial 22,[138, 135, 7],⟨areaIndex (2,4,8),true,(151561/500000)⟩⟩,
   .regular ⟨.polynomial 35,[139, 15, 28],⟨areaIndex (2,4,9),true,(38773/125000)⟩⟩, .regular ⟨.polynomial 23,[10, 14, 128],⟨areaIndex (3,4,9),true,(293373/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 131, 9],⟨areaIndex (3,5,7),true,(308333/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 12, 151, 146, 121],⟨areaIndex (2,3,8),true,(234183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[23, 2, 10, 145, 120],⟨areaIndex (1,3,9),true,(13401/100000)⟩⟩, .regular ⟨.polynomial 26,[153, 3, 0, 14, 123],⟨areaIndex (3,8,9),true,(21157/200000)⟩⟩,
   .regular ⟨.polynomial 27,[149, 136, 2, 141, 99],⟨areaIndex (3,4,8),true,(23793/250000)⟩⟩, .regular ⟨.polynomial 28,[154, 134, 31, 135, 9],⟨areaIndex (4,5,9),true,(47267/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(47267/500000)⟩, ⟨areaIndex (3,4,8),true,(23793/250000)⟩, ⟨areaIndex (3,8,9),true,(21157/200000)⟩,
   ⟨areaIndex (1,3,9),true,(13401/100000)⟩, ⟨areaIndex (2,3,8),true,(234183/1000000)⟩, ⟨areaIndex (3,5,7),true,(308333/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(293373/1000000)⟩, ⟨areaIndex (2,4,9),true,(38773/125000)⟩, ⟨areaIndex (2,4,8),true,(151561/500000)⟩,
   ⟨areaIndex (2,3,8),false,(463123/1000000)⟩, ⟨areaIndex (1,4,8),false,(65017/125000)⟩, ⟨areaIndex (1,2,8),true,(1529/5000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[171, 150, 12, 26, 125],⟨areaIndex (0,2,5),true,(16121/125000)⟩⟩, .regular ⟨.polynomial 8,[152, 154, 2, 26, 9, 158, 10],⟨areaIndex (1,4,7),true,(224851/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 27, 9, 159, 151, 0, 126],⟨areaIndex (1,7,9),true,(24649/250000)⟩⟩, .regular ⟨.polynomial 30,[27, 152, 136, 154, 3, 37, 104],⟨areaIndex (4,7,9),true,(101887/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[147, 29, 159, 38, 17, 151, 130],⟨areaIndex (2,5,7),true,(55587/500000)⟩⟩, .regular ⟨.polynomial 11,[19, 149, 6, 30, 161, 152, 15],⟨areaIndex (2,3,7),true,(199999/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[169, 144, 14, 19, 17, 149, 107],⟨areaIndex (1,4,8),true,(290379/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 4, 3],⟨areaIndex (1,4,9),true,(212667/500000)⟩⟩,
   .regular ⟨.polynomial 32,[155, 31, 4],⟨areaIndex (2,4,9),true,(155217/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 153, 24],⟨areaIndex (2,5,8),true,(326507/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 147, 26],⟨areaIndex (3,4,7),true,(152647/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 13, 146],⟨areaIndex (3,4,9),true,(293957/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(293957/1000000)⟩, ⟨areaIndex (3,4,7),true,(152647/500000)⟩, ⟨areaIndex (2,5,8),true,(326507/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(155217/500000)⟩, ⟨areaIndex (1,4,9),true,(212667/500000)⟩, ⟨areaIndex (1,4,8),true,(290379/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(199999/1000000)⟩, ⟨areaIndex (2,5,7),true,(55587/500000)⟩, ⟨areaIndex (4,7,9),true,(101887/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(24649/250000)⟩, ⟨areaIndex (1,4,7),true,(224851/1000000)⟩, ⟨areaIndex (0,2,5),true,(16121/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 30] ⟨areaIndex (1,2,3),true,(6699/40000)⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(6699/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[144, 146, 178, 179, 186, 25, 174],⟨areaIndex (1,2,7),true,(119847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[34, 159, 168, 0, 170, 163, 151],⟨areaIndex (4,5,7),true,(96569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[142, 5, 14, 173, 176, 165, 7],⟨areaIndex (2,7,9),true,(115611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[143, 18, 10, 173, 4, 168],⟨areaIndex (2,3,8),true,(58583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[144, 19, 11, 174, 21, 6],⟨areaIndex (3,8,9),true,(6623/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[143, 20, 27, 1, 18, 31, 185],⟨areaIndex (0,5,8),true,(99053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[144, 21, 28, 2, 149, 148],⟨areaIndex (1,2,8),false,(661309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[145, 22, 29, 3, 8, 147],⟨areaIndex (1,3,8),false,(462159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[123, 160, 12, 4, 173, 165],⟨areaIndex (3,4,8),true,(95187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[144, 156, 6, 18, 31, 159, 158],⟨areaIndex (4,7,8),true,(23431/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23431/200000)⟩, ⟨areaIndex (3,4,8),true,(95187/1000000)⟩, ⟨areaIndex (1,3,8),false,(462159/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(661309/1000000)⟩, ⟨areaIndex (0,5,8),true,(99053/500000)⟩, ⟨areaIndex (3,8,9),true,(6623/62500)⟩,
   ⟨areaIndex (2,3,8),true,(58583/250000)⟩, ⟨areaIndex (2,7,9),true,(115611/1000000)⟩, ⟨areaIndex (4,5,7),true,(96569/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119847/1000000)⟩, ⟨areaIndex (1,2,5),true,(6699/40000)⟩, ⟨areaIndex (1,2,3),true,(6699/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[144, 159, 5, 1, 29, 8, 157],⟨areaIndex (5,7,8),true,(153/1250)⟩⟩, .regular ⟨.polynomial 0,[178, 1],⟨areaIndex (1,3,4),true,(143401/200000)⟩⟩,
   .regular ⟨.polynomial 19,[179, 1],⟨areaIndex (1,3,5),true,(2889/4000)⟩⟩, .regular ⟨.polynomial 20,[194, 7, 165],⟨areaIndex (0,3,5),true,(192053/500000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 181, 172],⟨areaIndex (1,2,8),true,(305847/1000000)⟩⟩, .regular ⟨.polynomial 1,[155, 185, 6],⟨areaIndex (1,4,8),false,(260059/500000)⟩⟩,
   .regular ⟨.polynomial 34,[154, 38, 7],⟨areaIndex (2,3,8),false,(462823/1000000)⟩⟩, .regular ⟨.polynomial 22,[178, 175, 7],⟨areaIndex (2,4,8),true,(60631/200000)⟩⟩,
   .regular ⟨.polynomial 35,[179, 15, 28],⟨areaIndex (2,4,9),true,(155249/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 170, 9],⟨areaIndex (3,4,7),true,(152671/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 15, 169],⟨areaIndex (3,4,9),true,(58831/200000)⟩⟩, .regular ⟨.polynomial 24,[173, 172, 10],⟨areaIndex (3,5,7),true,(771/2500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(771/2500)⟩, ⟨areaIndex (3,4,9),true,(58831/200000)⟩, ⟨areaIndex (3,4,7),true,(152671/500000)⟩,
   ⟨areaIndex (2,4,9),true,(155249/500000)⟩, ⟨areaIndex (2,4,8),true,(60631/200000)⟩, ⟨areaIndex (2,3,8),false,(462823/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(260059/500000)⟩, ⟨areaIndex (1,2,8),true,(305847/1000000)⟩, ⟨areaIndex (0,3,5),true,(192053/500000)⟩,
   ⟨areaIndex (1,3,5),true,(2889/4000)⟩, ⟨areaIndex (1,3,4),true,(143401/200000)⟩, ⟨areaIndex (5,7,8),true,(153/1250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[23, 1, 10, 185, 160],⟨areaIndex (1,3,9),true,(67321/500000)⟩⟩, .regular ⟨.polynomial 26,[193, 2, 0, 14, 163],⟨areaIndex (3,8,9),true,(106099/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[193, 173, 30, 174, 8],⟨areaIndex (4,5,9),true,(1899/20000)⟩⟩, .regular ⟨.polynomial 29,[210, 189, 11, 25, 164],⟨areaIndex (0,2,5),true,(130149/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[191, 193, 17, 25, 8, 197, 9],⟨areaIndex (1,4,7),true,(225017/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 26, 8, 198, 190, 0, 165],⟨areaIndex (1,7,9),true,(24693/250000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 191, 175, 193, 3, 36, 143],⟨areaIndex (4,7,9),true,(50999/500000)⟩⟩, .regular ⟨.polynomial 10,[186, 28, 198, 37, 16, 190, 169],⟨areaIndex (2,5,7),true,(13901/125000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 188, 21, 29, 200, 191, 14],⟨areaIndex (2,3,7),true,(25003/125000)⟩⟩, .regular ⟨.polynomial 31,[208, 183, 13, 18, 16, 188, 146],⟨areaIndex (1,4,8),true,(290433/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 4, 3],⟨areaIndex (1,4,9),true,(425787/1000000)⟩⟩, .regular ⟨.polynomial 32,[194, 30, 4],⟨areaIndex (2,4,9),true,(310609/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(310609/1000000)⟩, ⟨areaIndex (1,4,9),true,(425787/1000000)⟩, ⟨areaIndex (1,4,8),true,(290433/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(25003/125000)⟩, ⟨areaIndex (2,5,7),true,(13901/125000)⟩, ⟨areaIndex (4,7,9),true,(50999/500000)⟩,
   ⟨areaIndex (1,7,9),true,(24693/250000)⟩, ⟨areaIndex (1,4,7),true,(225017/1000000)⟩, ⟨areaIndex (0,2,5),true,(130149/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(1899/20000)⟩, ⟨areaIndex (3,8,9),true,(106099/1000000)⟩, ⟨areaIndex (1,3,9),true,(67321/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[4, 192, 23],⟨areaIndex (2,5,8),true,(20413/62500)⟩⟩, .regular ⟨.polynomial 15,[26, 11, 184],⟨areaIndex (3,4,9),true,(147143/500000)⟩⟩,
   .support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [21, 28] ⟨areaIndex (1,2,3),true,(6707/40000)⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(6707/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[182, 184, 216, 217, 224, 23, 212],⟨areaIndex (1,2,7),true,(119853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[32, 197, 206, 0, 208, 201, 189],⟨areaIndex (4,5,7),true,(9657/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[180, 20, 13, 211, 214, 203, 6],⟨areaIndex (2,7,9),true,(115629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[181, 32, 9, 211, 4, 206],⟨areaIndex (2,3,8),true,(58589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[182, 33, 10, 212, 19, 6],⟨areaIndex (3,8,9),true,(5307/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[181, 34, 25, 1, 17, 29, 223],⟨areaIndex (0,5,8),true,(49897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[182, 35, 26, 2, 7, 184],⟨areaIndex (1,3,8),false,(115521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[160, 197, 10, 3, 210, 202],⟨areaIndex (3,4,8),true,(95189/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(95189/1000000)⟩, ⟨areaIndex (1,3,8),false,(115521/250000)⟩, ⟨areaIndex (0,5,8),true,(49897/250000)⟩,
   ⟨areaIndex (3,8,9),true,(5307/50000)⟩, ⟨areaIndex (2,3,8),true,(58589/250000)⟩, ⟨areaIndex (2,7,9),true,(115629/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(9657/100000)⟩, ⟨areaIndex (1,2,7),true,(119853/1000000)⟩, ⟨areaIndex (1,2,5),true,(6707/40000)⟩,
   ⟨areaIndex (1,2,3),true,(6707/40000)⟩, ⟨areaIndex (3,4,9),true,(147143/500000)⟩, ⟨areaIndex (2,5,8),true,(20413/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[181, 193, 5, 16, 28, 196, 195],⟨areaIndex (4,7,8),true,(58579/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[181, 196, 4, 1, 25, 7, 194],⟨areaIndex (5,7,8),true,(12241/100000)⟩⟩,
   .regular ⟨.polynomial 0,[215, 1],⟨areaIndex (1,3,4),true,(44813/62500)⟩⟩, .regular ⟨.polynomial 19,[216, 1],⟨areaIndex (1,3,5),true,(36113/50000)⟩⟩,
   .regular ⟨.polynomial 20,[231, 6, 202],⟨areaIndex (0,3,5),true,(96397/250000)⟩⟩, .regular ⟨.polynomial 21,[12, 218, 209],⟨areaIndex (1,2,8),true,(305853/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[192, 222, 6],⟨areaIndex (1,4,8),false,(130029/250000)⟩⟩, .regular ⟨.polynomial 34,[191, 35, 7],⟨areaIndex (2,3,8),false,(115697/250000)⟩⟩,
   .regular ⟨.polynomial 22,[215, 212, 7],⟨areaIndex (2,4,8),true,(151579/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 206, 8],⟨areaIndex (3,4,7),true,(305347/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 13, 205],⟨areaIndex (3,4,9),true,(294329/1000000)⟩⟩, .regular ⟨.polynomial 24,[209, 208, 9],⟨areaIndex (3,5,7),true,(30841/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(30841/100000)⟩, ⟨areaIndex (3,4,9),true,(294329/1000000)⟩, ⟨areaIndex (3,4,7),true,(305347/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(151579/500000)⟩, ⟨areaIndex (2,3,8),false,(115697/250000)⟩, ⟨areaIndex (1,4,8),false,(130029/250000)⟩,
   ⟨areaIndex (1,2,8),true,(305853/1000000)⟩, ⟨areaIndex (0,3,5),true,(96397/250000)⟩, ⟨areaIndex (1,3,5),true,(36113/50000)⟩,
   ⟨areaIndex (1,3,4),true,(44813/62500)⟩, ⟨areaIndex (5,7,8),true,(12241/100000)⟩, ⟨areaIndex (4,7,8),true,(58579/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 4,[21, 1, 9, 221, 196],⟨areaIndex (1,3,9),true,(26949/200000)⟩⟩, .regular ⟨.polynomial 26,[229, 2, 0, 13, 199],⟨areaIndex (3,8,9),true,(21233/200000)⟩⟩,
   .regular ⟨.polynomial 28,[229, 209, 27, 210, 7],⟨areaIndex (4,5,9),true,(11879/125000)⟩⟩, .regular ⟨.polynomial 29,[246, 225, 10, 23, 200],⟨areaIndex (0,2,5),true,(65239/500000)⟩⟩,
   .regular ⟨.polynomial 8,[227, 229, 16, 23, 7, 233, 8],⟨areaIndex (1,4,7),true,(56259/250000)⟩⟩, .regular ⟨.polynomial 30,[23, 226, 210, 228, 2, 32, 178],⟨areaIndex (4,7,9),true,(102019/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[221, 25, 233, 33, 14, 225, 204],⟨areaIndex (2,5,7),true,(27803/250000)⟩⟩, .regular ⟨.polynomial 31,[242, 217, 10, 15, 13, 222, 180],⟨areaIndex (1,4,8),true,(290439/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[227, 25, 2],⟨areaIndex (2,4,9),true,(38831/125000)⟩⟩, .regular ⟨.polynomial 14,[2, 225, 19],⟨areaIndex (2,5,8),true,(163311/500000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 8, 217],⟨areaIndex (3,4,9),true,(147177/500000)⟩⟩, .support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 24] ⟨areaIndex (1,2,3),true,(1677/10000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1677/10000)⟩, ⟨areaIndex (3,4,9),true,(147177/500000)⟩, ⟨areaIndex (2,5,8),true,(163311/500000)⟩,
   ⟨areaIndex (2,4,9),true,(38831/125000)⟩, ⟨areaIndex (1,4,8),true,(290439/1000000)⟩, ⟨areaIndex (2,5,7),true,(27803/250000)⟩,
   ⟨areaIndex (4,7,9),true,(102019/1000000)⟩, ⟨areaIndex (1,4,7),true,(56259/250000)⟩, ⟨areaIndex (0,2,5),true,(65239/500000)⟩,
   ⟨areaIndex (4,5,9),true,(11879/125000)⟩, ⟨areaIndex (3,8,9),true,(21233/200000)⟩, ⟨areaIndex (1,3,9),true,(26949/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(1677/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[215, 217, 249, 250, 257, 19, 245],⟨areaIndex (1,2,7),true,(59927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[212, 16, 9, 243, 246, 235, 5],⟨areaIndex (2,7,9),true,(115633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[213, 27, 7, 243, 3, 238],⟨areaIndex (2,3,8),true,(234359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[214, 28, 8, 244, 15, 5],⟨areaIndex (3,8,9),true,(26543/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[213, 29, 20, 1, 13, 24, 255],⟨areaIndex (0,5,8),true,(200147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[214, 30, 21, 2, 6, 216],⟨areaIndex (1,3,8),false,(18483/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[192, 229, 9, 3, 242, 234],⟨areaIndex (3,4,8),true,(9519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[213, 225, 5, 13, 23, 228, 227],⟨areaIndex (4,7,8),true,(117159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[213, 228, 4, 1, 21, 39, 226],⟨areaIndex (5,7,8),true,(30603/250000)⟩⟩,
   .regular ⟨.polynomial 0,[247, 1],⟨areaIndex (1,3,4),true,(717009/1000000)⟩⟩, .regular ⟨.polynomial 19,[248, 1],⟨areaIndex (1,3,5),true,(361131/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(361131/500000)⟩, ⟨areaIndex (1,3,4),true,(717009/1000000)⟩, ⟨areaIndex (5,7,8),true,(30603/250000)⟩,
   ⟨areaIndex (4,7,8),true,(117159/1000000)⟩, ⟨areaIndex (3,4,8),true,(9519/100000)⟩, ⟨areaIndex (1,3,8),false,(18483/40000)⟩,
   ⟨areaIndex (0,5,8),true,(200147/1000000)⟩, ⟨areaIndex (3,8,9),true,(26543/250000)⟩, ⟨areaIndex (2,3,8),true,(234359/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(115633/1000000)⟩, ⟨areaIndex (1,2,7),true,(59927/500000)⟩, ⟨areaIndex (1,2,5),true,(1677/10000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[263, 6, 234],⟨areaIndex (0,3,5),true,(386147/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 250, 241],⟨areaIndex (1,2,8),true,(152927/500000)⟩⟩,
   .regular ⟨.polynomial 1,[224, 254, 6],⟨areaIndex (1,4,8),false,(104023/200000)⟩⟩, .regular ⟨.polynomial 22,[246, 243, 6],⟨areaIndex (2,4,8),true,(303159/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 11, 235],⟨areaIndex (3,4,9),true,(147181/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 9, 257, 252, 227],⟨areaIndex (2,3,8),true,(5859/25000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 1, 7, 251, 226],⟨areaIndex (1,3,9),true,(3369/25000)⟩⟩, .regular ⟨.polynomial 26,[259, 2, 0, 11, 229],⟨areaIndex (3,8,9),true,(106177/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[275, 254, 7, 19, 229],⟨areaIndex (0,2,5),true,(65291/500000)⟩⟩, .regular ⟨.polynomial 31,[268, 243, 5, 9, 7, 248, 206],⟨areaIndex (1,4,8),true,(290441/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 2, 241],⟨areaIndex (3,4,9),true,(294367/1000000)⟩⟩, .support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 16] ⟨areaIndex (1,2,3),true,(167703/1000000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(167703/1000000)⟩, ⟨areaIndex (3,4,9),true,(294367/1000000)⟩, ⟨areaIndex (1,4,8),true,(290441/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(65291/500000)⟩, ⟨areaIndex (3,8,9),true,(106177/1000000)⟩, ⟨areaIndex (1,3,9),true,(3369/25000)⟩,
   ⟨areaIndex (2,3,8),true,(5859/25000)⟩, ⟨areaIndex (3,4,9),true,(147181/500000)⟩, ⟨areaIndex (2,4,8),true,(303159/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(104023/200000)⟩, ⟨areaIndex (1,2,8),true,(152927/500000)⟩, ⟨areaIndex (0,3,5),true,(386147/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(167703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[235, 17, 3, 265, 272, 233],⟨areaIndex (2,4,8),false,(482481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[236, 18, 4, 266, 7, 3],⟨areaIndex (3,8,9),true,(53089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[235, 19, 11, 9, 6, 14, 277],⟨areaIndex (0,5,8),true,(40071/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[236, 20, 12, 10, 4, 238],⟨areaIndex (1,3,8),false,(462073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[3, 20, 257, 260, 262, 6, 2],⟨areaIndex (3,7,9),true,(67177/500000)⟩⟩,
   .regular ⟨.polynomial 20,[281, 2, 252],⟨areaIndex (0,3,5),true,(77271/200000)⟩⟩, .regular ⟨.polynomial 39,[283, 279, 1],⟨areaIndex (0,3,9),true,(160177/500000)⟩⟩,
   .regular ⟨.polynomial 29,[287, 266, 1, 7, 241],⟨areaIndex (0,2,5),true,(65309/500000)⟩⟩, .support 16 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 4] ⟨areaIndex (1,2,3),true,(20963/125000)⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (1,2,5),true,(20963/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[243, 27, 19, 17, 2, 4, 285],⟨areaIndex (0,5,8),true,(200433/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(200433/1000000)⟩, ⟨areaIndex (1,2,5),true,(20963/125000)⟩, ⟨areaIndex (1,2,3),true,(20963/125000)⟩,
   ⟨areaIndex (0,2,5),true,(65309/500000)⟩, ⟨areaIndex (0,3,9),true,(160177/500000)⟩, ⟨areaIndex (0,3,5),true,(77271/200000)⟩,
   ⟨areaIndex (3,7,9),true,(67177/500000)⟩, ⟨areaIndex (1,3,8),false,(462073/1000000)⟩, ⟨areaIndex (0,5,8),true,(40071/200000)⟩,
   ⟨areaIndex (3,8,9),true,(53089/500000)⟩, ⟨areaIndex (2,4,8),false,(482481/1000000)⟩, ⟨areaIndex (1,2,5),true,(167703/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[287, 0, 258],⟨areaIndex (0,3,5),true,(386433/1000000)⟩⟩, .regular ⟨.polynomial 29,[292, 271, 0, 2, 246],⟨areaIndex (0,2,5),true,(16329/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[246, 30, 22, 20, 0, 1, 288],⟨areaIndex (0,5,8),true,(100231/500000)⟩⟩, .regular ⟨.polynomial 20,[290, 0, 261],⟨areaIndex (0,3,5),true,(193231/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(193231/500000)⟩, ⟨areaIndex (0,5,8),true,(100231/500000)⟩, ⟨areaIndex (0,2,5),true,(16329/125000)⟩,
   ⟨areaIndex (0,3,5),true,(386433/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(193231/500000)⟩, ⟨areaIndex (0,3,9),true,(160177/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,8),true,(152927/500000)⟩, ⟨areaIndex (1,3,5),true,(361131/500000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),false,(104023/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(303159/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(9519/100000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmpStage1
