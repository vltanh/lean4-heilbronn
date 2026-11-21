module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmpmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(306769/500000)), ((21139/200000),(57989/200000)), ((231349/500000),(881577/1000000)), ((219381/500000),(907/1000)), ((21139/200000),(57989/200000)), ((323409/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((335427/1000000),(377629/500000)), ((212863/1000000),(616999/1000000)), ((460003/1000000),(40503/50000)), ((121449/250000),(428363/500000)), ((71/100),(1)), ((119863/1000000),(293323/500000))]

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
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(202185482727/250000000000)⟩, ⟨areaIndex (2,4,9),false,(373368190969/500000000000)⟩,
   ⟨areaIndex (2,3,8),false,(241911840549/500000000000)⟩, ⟨areaIndex (2,3,4),false,(861103721/1000000000)⟩, ⟨areaIndex (1,4,5),false,(57989/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(166179570583/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(736863/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(57989/200000)⟩, ⟨areaIndex (0,1,3),false,(69862583959/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(84011/200000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(142011/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(172753/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(121831546693/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (202185482727/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (373368190969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (241911840549/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (861103721/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (57989/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[1, 11])] (166179570583/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (736863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (57989/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (69862583959/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (84011/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (142011/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (172753/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (121831546693/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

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

def relation9 : Relation := .six 2 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,4,8,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,1,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,8) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (3,4,9) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,7) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 3 4 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 5 1 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 35],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 39, 24],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 40, 22],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 34, 45, 36, 5],⟨areaIndex (1,2,3),true,(107947/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 26, 45, 35, 8],⟨areaIndex (1,3,9),true,(111661/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 28, 46, 33, 9],⟨areaIndex (1,4,8),true,(248717/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 25, 32, 30, 5],⟨areaIndex (2,3,7),true,(117491/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 24, 41, 30, 5],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 43, 31, 52, 36, 47, 11],⟨areaIndex (1,4,7),true,(40981/200000)⟩⟩, .regular ⟨.polynomial 9,[34, 53, 46, 2, 49, 38, 16],⟨areaIndex (2,5,7),true,(95727/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 36, 33, 54, 48, 39, 8],⟨areaIndex (2,3,7),true,(192667/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 5, 34],⟨areaIndex (1,3,8),false,(138147/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(138147/250000)⟩, ⟨areaIndex (2,3,7),true,(192667/1000000)⟩, ⟨areaIndex (2,5,7),true,(95727/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(40981/200000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (2,3,7),true,(117491/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(248717/1000000)⟩, ⟨areaIndex (1,3,9),true,(111661/1000000)⟩, ⟨areaIndex (1,2,3),true,(107947/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 38, 28],⟨areaIndex (2,5,8),true,(281727/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 5, 30],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [57, 2] ⟨areaIndex (1,2,3),true,(64147/500000)⟩, .regular ⟨.polynomial 15,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 30, 62, 63, 70, 59, 58],⟨areaIndex (1,2,7),true,(4659/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[25, 43, 52, 0, 54, 47, 35],⟨areaIndex (4,5,7),true,(12069/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[25, 42, 9, 57, 60, 49, 45],⟨areaIndex (2,7,9),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[26, 42, 13, 57, 4, 52],⟨areaIndex (2,3,8),true,(229851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[27, 43, 14, 58, 15, 6],⟨areaIndex (3,8,9),true,(20127/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 45, 50, 10, 75, 74, 73],⟨areaIndex (0,1,7),true,(14491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[26, 46, 51, 11, 54, 52],⟨areaIndex (2,5,7),true,(98601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[27, 46, 51, 3, 8, 30],⟨areaIndex (1,3,8),false,(494107/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(494107/1000000)⟩, ⟨areaIndex (2,5,7),true,(98601/1000000)⟩, ⟨areaIndex (0,1,7),true,(14491/125000)⟩,
   ⟨areaIndex (3,8,9),true,(20127/200000)⟩, ⟨areaIndex (2,3,8),true,(229851/1000000)⟩, ⟨areaIndex (2,7,9),true,(56171/500000)⟩,
   ⟨areaIndex (4,5,7),true,(12069/125000)⟩, ⟨areaIndex (1,2,7),true,(4659/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),true,(64147/500000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,5,8),true,(281727/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[8, 44, 11, 4, 57, 49],⟨areaIndex (3,4,8),true,(94727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[26, 40, 6, 2, 53, 43, 42],⟨areaIndex (4,7,8),true,(28597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[26, 43, 5, 1, 47, 8, 41],⟨areaIndex (5,7,8),true,(2961/25000)⟩⟩, .regular ⟨.polynomial 0,[62, 1],⟨areaIndex (1,3,4),true,(357119/500000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 1],⟨areaIndex (1,3,5),true,(71829/100000)⟩⟩, .regular ⟨.polynomial 17,[7, 78, 68],⟨areaIndex (0,1,3),true,(37741/125000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 65, 56],⟨areaIndex (1,2,8),true,(12099/40000)⟩⟩, .regular ⟨.polynomial 1,[38, 69, 6],⟨areaIndex (1,4,8),false,(260289/500000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 58, 6],⟨areaIndex (2,4,8),true,(75097/250000)⟩⟩, .regular ⟨.polynomial 20,[8, 12, 50],⟨areaIndex (3,4,9),true,(144181/500000)⟩⟩,
   .regular ⟨.polynomial 21,[54, 53, 7],⟨areaIndex (3,5,7),true,(7611/25000)⟩⟩, .regular ⟨.polynomial 22,[20, 10, 73, 68, 42],⟨areaIndex (2,3,8),true,(230099/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(230099/1000000)⟩, ⟨areaIndex (3,5,7),true,(7611/25000)⟩, ⟨areaIndex (3,4,9),true,(144181/500000)⟩,
   ⟨areaIndex (2,4,8),true,(75097/250000)⟩, ⟨areaIndex (1,4,8),false,(260289/500000)⟩, ⟨areaIndex (1,2,8),true,(12099/40000)⟩,
   ⟨areaIndex (0,1,3),true,(37741/125000)⟩, ⟨areaIndex (1,3,5),true,(71829/100000)⟩, ⟨areaIndex (1,3,4),true,(357119/500000)⟩,
   ⟨areaIndex (5,7,8),true,(2961/25000)⟩, ⟨areaIndex (4,7,8),true,(28597/250000)⟩, ⟨areaIndex (3,4,8),true,(94727/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[21, 2, 8, 67, 40],⟨areaIndex (1,3,9),true,(1201/10000)⟩⟩, .regular ⟨.polynomial 23,[75, 3, 0, 12, 44],⟨areaIndex (3,8,9),true,(51341/500000)⟩⟩,
   .regular ⟨.polynomial 24,[71, 58, 2, 63, 22],⟨areaIndex (3,4,8),true,(94753/1000000)⟩⟩, .regular ⟨.polynomial 25,[76, 56, 75, 57, 7],⟨areaIndex (4,5,9),true,(93923/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 75, 1, 23, 7, 79, 43],⟨areaIndex (1,4,7),true,(4279/20000)⟩⟩, .regular ⟨.polynomial 26,[23, 72, 56, 74, 1, 30, 25],⟨areaIndex (4,7,9),true,(101011/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 25, 79, 31, 13, 71, 49],⟨areaIndex (2,5,7),true,(109579/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 69, 4, 26, 81, 72, 11],⟨areaIndex (2,3,7),true,(198639/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[89, 64, 11, 15, 13, 69, 28],⟨areaIndex (1,4,8),true,(286617/1000000)⟩⟩, .regular ⟨.polynomial 28,[74, 26, 3],⟨areaIndex (2,4,9),true,(306353/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 72, 19],⟨areaIndex (2,5,8),true,(321019/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 66, 21],⟨areaIndex (3,4,7),true,(302141/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(302141/1000000)⟩, ⟨areaIndex (2,5,8),true,(321019/1000000)⟩, ⟨areaIndex (2,4,9),true,(306353/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(286617/1000000)⟩, ⟨areaIndex (2,3,7),true,(198639/1000000)⟩, ⟨areaIndex (2,5,7),true,(109579/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(101011/1000000)⟩, ⟨areaIndex (1,4,7),true,(4279/20000)⟩, ⟨areaIndex (4,5,9),true,(93923/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94753/1000000)⟩, ⟨areaIndex (3,8,9),true,(51341/500000)⟩, ⟨areaIndex (1,3,9),true,(1201/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[9, 10, 65],⟨areaIndex (3,4,9),true,(58087/200000)⟩⟩, .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 25] ⟨areaIndex (1,2,3),true,(7819/50000)⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[61, 64, 96, 97, 104, 19, 92],⟨areaIndex (1,2,7),true,(119437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[58, 3, 10, 90, 93, 82, 5],⟨areaIndex (2,7,9),true,(57593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[59, 13, 7, 90, 2, 85],⟨areaIndex (2,3,8),true,(116539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[60, 14, 8, 91, 16, 4],⟨areaIndex (3,8,9),true,(25833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[58, 6, 83, 10, 108, 24, 106],⟨areaIndex (0,1,7),true,(29623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[59, 16, 22, 2, 65, 64],⟨areaIndex (1,2,8),false,(661943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[60, 17, 23, 3, 6, 63],⟨areaIndex (1,3,8),false,(233361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[41, 77, 10, 4, 90, 82],⟨areaIndex (3,4,8),true,(47529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[59, 73, 6, 15, 25, 76, 75],⟨areaIndex (4,7,8),true,(7303/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[59, 76, 5, 1, 24, 41, 74],⟨areaIndex (5,7,8),true,(121863/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(121863/1000000)⟩, ⟨areaIndex (4,7,8),true,(7303/62500)⟩, ⟨areaIndex (3,4,8),true,(47529/500000)⟩,
   ⟨areaIndex (1,3,8),false,(233361/500000)⟩, ⟨areaIndex (1,2,8),false,(661943/1000000)⟩, ⟨areaIndex (0,1,7),true,(29623/250000)⟩,
   ⟨areaIndex (3,8,9),true,(25833/250000)⟩, ⟨areaIndex (2,3,8),true,(116539/500000)⟩, ⟨areaIndex (2,7,9),true,(57593/500000)⟩,
   ⟨areaIndex (1,2,7),true,(119437/1000000)⟩, ⟨areaIndex (1,2,3),true,(7819/50000)⟩, ⟨areaIndex (3,4,9),true,(58087/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[95, 1],⟨areaIndex (1,3,4),true,(358349/500000)⟩⟩, .regular ⟨.polynomial 16,[96, 1],⟨areaIndex (1,3,5),true,(721713/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 111, 101],⟨areaIndex (0,1,3),true,(76123/250000)⟩⟩, .regular ⟨.polynomial 18,[12, 98, 89],⟨areaIndex (1,2,8),true,(305437/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[71, 102, 6],⟨areaIndex (1,4,8),false,(520247/1000000)⟩⟩, .regular ⟨.polynomial 30,[69, 32, 7],⟨areaIndex (2,3,8),false,(232829/500000)⟩⟩,
   .regular ⟨.polynomial 19,[95, 92, 7],⟨areaIndex (2,4,8),true,(4732/15625)⟩⟩, .regular ⟨.polynomial 31,[96, 15, 25],⟨areaIndex (2,4,9),true,(309197/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 14, 85],⟨areaIndex (3,4,9),true,(29139/100000)⟩⟩, .regular ⟨.polynomial 21,[89, 88, 9],⟨areaIndex (3,5,7),true,(307863/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 12, 108, 103, 77],⟨areaIndex (2,3,8),true,(58283/250000)⟩⟩, .regular ⟨.polynomial 4,[21, 2, 10, 102, 75],⟨areaIndex (1,3,9),true,(130321/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(130321/1000000)⟩, ⟨areaIndex (2,3,8),true,(58283/250000)⟩, ⟨areaIndex (3,5,7),true,(307863/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(29139/100000)⟩, ⟨areaIndex (2,4,9),true,(309197/1000000)⟩, ⟨areaIndex (2,4,8),true,(4732/15625)⟩,
   ⟨areaIndex (2,3,8),false,(232829/500000)⟩, ⟨areaIndex (1,4,8),false,(520247/1000000)⟩, ⟨areaIndex (1,2,8),true,(305437/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(76123/250000)⟩, ⟨areaIndex (1,3,5),true,(721713/1000000)⟩, ⟨areaIndex (1,3,4),true,(358349/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[110, 3, 0, 14, 79],⟨areaIndex (3,8,9),true,(52379/500000)⟩⟩, .regular ⟨.polynomial 24,[106, 93, 2, 98, 57],⟨areaIndex (3,4,8),true,(11883/125000)⟩⟩,
   .regular ⟨.polynomial 25,[111, 91, 110, 92, 9],⟨areaIndex (4,5,9),true,(93983/1000000)⟩⟩, .regular ⟨.polynomial 8,[108, 110, 1, 24, 8, 114, 9],⟨areaIndex (1,4,7),true,(22347/100000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 25, 8, 115, 107, 0, 80],⟨areaIndex (1,7,9),true,(12243/125000)⟩⟩, .regular ⟨.polynomial 26,[59, 108, 92, 110, 2, 33, 61],⟨areaIndex (4,7,9),true,(50821/500000)⟩⟩,
   .regular ⟨.polynomial 9,[103, 27, 115, 34, 16, 107, 85],⟨areaIndex (2,5,7),true,(27737/250000)⟩⟩, .regular ⟨.polynomial 10,[18, 105, 5, 28, 117, 108, 14],⟨areaIndex (2,3,7),true,(24977/125000)⟩⟩,
   .regular ⟨.polynomial 27,[125, 100, 13, 18, 16, 105, 64],⟨areaIndex (1,4,8),true,(72503/250000)⟩⟩, .regular ⟨.polynomial 33,[5, 4, 3],⟨areaIndex (1,4,9),true,(26441/62500)⟩⟩,
   .regular ⟨.polynomial 28,[111, 30, 4],⟨areaIndex (2,4,9),true,(77457/250000)⟩⟩, .regular ⟨.polynomial 12,[4, 109, 23],⟨areaIndex (2,5,8),true,(325811/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(325811/1000000)⟩, ⟨areaIndex (2,4,9),true,(77457/250000)⟩, ⟨areaIndex (1,4,9),true,(26441/62500)⟩,
   ⟨areaIndex (1,4,8),true,(72503/250000)⟩, ⟨areaIndex (2,3,7),true,(24977/125000)⟩, ⟨areaIndex (2,5,7),true,(27737/250000)⟩,
   ⟨areaIndex (4,7,9),true,(50821/500000)⟩, ⟨areaIndex (1,7,9),true,(12243/125000)⟩, ⟨areaIndex (1,4,7),true,(22347/100000)⟩,
   ⟨areaIndex (4,5,9),true,(93983/1000000)⟩, ⟨areaIndex (3,4,8),true,(11883/125000)⟩, ⟨areaIndex (3,8,9),true,(52379/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[10, 103, 25],⟨areaIndex (3,4,7),true,(19057/62500)⟩⟩, .regular ⟨.polynomial 13,[11, 12, 102],⟨areaIndex (3,4,9),true,(146411/500000)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [22, 29] ⟨areaIndex (1,2,3),true,(166087/1000000)⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[98, 101, 133, 134, 141, 23, 129],⟨areaIndex (1,2,7),true,(119811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[32, 114, 123, 0, 125, 118, 106],⟨areaIndex (4,5,7),true,(96567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[96, 4, 13, 128, 131, 120, 6],⟨areaIndex (2,7,9),true,(28887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[97, 16, 9, 128, 3, 123],⟨areaIndex (2,3,8),true,(58541/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[98, 17, 10, 129, 19, 5],⟨areaIndex (3,8,9),true,(21041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[96, 18, 25, 1, 102, 101],⟨areaIndex (1,2,8),false,(661429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[97, 19, 26, 2, 6, 100],⟨areaIndex (1,3,8),false,(115679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[78, 24, 15, 14, 148, 31, 145],⟨areaIndex (0,1,7),true,(11887/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[79, 115, 11, 4, 128, 120],⟨areaIndex (3,4,8),true,(9517/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(9517/100000)⟩, ⟨areaIndex (0,1,7),true,(11887/100000)⟩, ⟨areaIndex (1,3,8),false,(115679/250000)⟩,
   ⟨areaIndex (1,2,8),false,(661429/1000000)⟩, ⟨areaIndex (3,8,9),true,(21041/200000)⟩, ⟨areaIndex (2,3,8),true,(58541/250000)⟩,
   ⟨areaIndex (2,7,9),true,(28887/250000)⟩, ⟨areaIndex (4,5,7),true,(96567/1000000)⟩, ⟨areaIndex (1,2,7),true,(119811/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(166087/1000000)⟩, ⟨areaIndex (3,4,9),true,(146411/500000)⟩, ⟨areaIndex (3,4,7),true,(19057/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[97, 111, 6, 17, 29, 114, 113],⟨areaIndex (4,7,8),true,(117131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[97, 114, 5, 1, 27, 8, 112],⟨areaIndex (5,7,8),true,(122333/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[133, 1],⟨areaIndex (1,3,4),true,(716981/1000000)⟩⟩, .regular ⟨.polynomial 16,[134, 1],⟨areaIndex (1,3,5),true,(722183/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 149, 139],⟨areaIndex (0,1,3),true,(30487/100000)⟩⟩, .regular ⟨.polynomial 18,[13, 136, 127],⟨areaIndex (1,2,8),true,(305811/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[109, 140, 6],⟨areaIndex (1,4,8),false,(104027/200000)⟩⟩, .regular ⟨.polynomial 30,[107, 36, 7],⟨areaIndex (2,3,8),false,(231543/500000)⟩⟩,
   .regular ⟨.polynomial 19,[133, 130, 7],⟨areaIndex (2,4,8),true,(303131/1000000)⟩⟩, .regular ⟨.polynomial 31,[134, 15, 27],⟨areaIndex (2,4,9),true,(31019/100000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 14, 123],⟨areaIndex (3,4,9),true,(2347/8000)⟩⟩, .regular ⟨.polynomial 21,[127, 126, 9],⟨areaIndex (3,5,7),true,(308333/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308333/1000000)⟩, ⟨areaIndex (3,4,9),true,(2347/8000)⟩, ⟨areaIndex (2,4,9),true,(31019/100000)⟩,
   ⟨areaIndex (2,4,8),true,(303131/1000000)⟩, ⟨areaIndex (2,3,8),false,(231543/500000)⟩, ⟨areaIndex (1,4,8),false,(104027/200000)⟩,
   ⟨areaIndex (1,2,8),true,(305811/1000000)⟩, ⟨areaIndex (0,1,3),true,(30487/100000)⟩, ⟨areaIndex (1,3,5),true,(722183/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(716981/1000000)⟩, ⟨areaIndex (5,7,8),true,(122333/1000000)⟩, ⟨areaIndex (4,7,8),true,(117131/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[21, 12, 146, 141, 115],⟨areaIndex (2,3,8),true,(29273/125000)⟩⟩, .regular ⟨.polynomial 4,[22, 2, 10, 140, 113],⟨areaIndex (1,3,9),true,(134019/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[148, 3, 0, 14, 117],⟨areaIndex (3,8,9),true,(105787/1000000)⟩⟩, .regular ⟨.polynomial 24,[144, 131, 2, 136, 95],⟨areaIndex (3,4,8),true,(23793/250000)⟩⟩,
   .regular ⟨.polynomial 25,[149, 129, 30, 130, 9],⟨areaIndex (4,5,9),true,(4727/50000)⟩⟩, .regular ⟨.polynomial 8,[146, 148, 1, 25, 8, 152, 9],⟨areaIndex (1,4,7),true,(224873/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 26, 8, 153, 145, 0, 118],⟨areaIndex (1,7,9),true,(49303/500000)⟩⟩, .regular ⟨.polynomial 26,[26, 146, 130, 148, 2, 35, 99],⟨areaIndex (4,7,9),true,(101889/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[141, 28, 153, 36, 16, 145, 123],⟨areaIndex (2,5,7),true,(4447/40000)⟩⟩, .regular ⟨.polynomial 10,[18, 143, 5, 29, 155, 146, 14],⟨areaIndex (2,3,7),true,(200003/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[163, 138, 13, 18, 16, 143, 102],⟨areaIndex (1,4,8),true,(4538/15625)⟩⟩, .regular ⟨.polynomial 33,[5, 4, 3],⟨areaIndex (1,4,9),true,(53171/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(53171/125000)⟩, ⟨areaIndex (1,4,8),true,(4538/15625)⟩, ⟨areaIndex (2,3,7),true,(200003/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4447/40000)⟩, ⟨areaIndex (4,7,9),true,(101889/1000000)⟩, ⟨areaIndex (1,7,9),true,(49303/500000)⟩,
   ⟨areaIndex (1,4,7),true,(224873/1000000)⟩, ⟨areaIndex (4,5,9),true,(4727/50000)⟩, ⟨areaIndex (3,4,8),true,(23793/250000)⟩,
   ⟨areaIndex (3,8,9),true,(105787/1000000)⟩, ⟨areaIndex (1,3,9),true,(134019/1000000)⟩, ⟨areaIndex (2,3,8),true,(29273/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[149, 30, 4],⟨areaIndex (2,4,9),true,(310437/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 147, 23],⟨areaIndex (2,5,8),true,(81627/250000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 141, 25],⟨areaIndex (3,4,7),true,(305303/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 12, 140],⟨areaIndex (3,4,9),true,(293959/1000000)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [22, 30] ⟨areaIndex (1,2,3),true,(2617/15625)⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[136, 139, 171, 172, 179, 23, 167],⟨areaIndex (1,2,7),true,(119859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[33, 152, 161, 0, 163, 156, 144],⟨areaIndex (4,5,7),true,(96569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[134, 4, 13, 166, 169, 158, 6],⟨areaIndex (2,7,9),true,(115611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[135, 16, 9, 166, 3, 161],⟨areaIndex (2,3,8),true,(117167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[136, 17, 10, 167, 19, 5],⟨areaIndex (3,8,9),true,(105969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[134, 18, 25, 1, 140, 139],⟨areaIndex (1,2,8),false,(132261/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[135, 19, 26, 2, 6, 138],⟨areaIndex (1,3,8),false,(231067/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(231067/500000)⟩, ⟨areaIndex (1,2,8),false,(132261/200000)⟩, ⟨areaIndex (3,8,9),true,(105969/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(117167/500000)⟩, ⟨areaIndex (2,7,9),true,(115611/1000000)⟩, ⟨areaIndex (4,5,7),true,(96569/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119859/1000000)⟩, ⟨areaIndex (1,2,3),true,(2617/15625)⟩, ⟨areaIndex (3,4,9),true,(293959/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(305303/1000000)⟩, ⟨areaIndex (2,5,8),true,(81627/250000)⟩, ⟨areaIndex (2,4,9),true,(310437/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[116, 24, 15, 14, 186, 31, 183],⟨areaIndex (0,1,7),true,(118969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[117, 153, 11, 4, 166, 158],⟨areaIndex (3,4,8),true,(95187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[135, 149, 6, 17, 29, 152, 151],⟨areaIndex (4,7,8),true,(117163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[135, 152, 5, 1, 27, 8, 150],⟨areaIndex (5,7,8),true,(153/1250)⟩⟩,
   .regular ⟨.polynomial 0,[171, 1],⟨areaIndex (1,3,4),true,(717013/1000000)⟩⟩, .regular ⟨.polynomial 16,[172, 1],⟨areaIndex (1,3,5),true,(2889/4000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 187, 177],⟨areaIndex (0,1,3),true,(304969/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 174, 165],⟨areaIndex (1,2,8),true,(305859/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[147, 178, 6],⟨areaIndex (1,4,8),false,(260059/500000)⟩⟩, .regular ⟨.polynomial 30,[145, 36, 7],⟨areaIndex (2,3,8),false,(231393/500000)⟩⟩,
   .regular ⟨.polynomial 19,[171, 168, 7],⟨areaIndex (2,4,8),true,(303163/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 162, 8],⟨areaIndex (3,4,7),true,(6107/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6107/20000)⟩, ⟨areaIndex (2,4,8),true,(303163/1000000)⟩, ⟨areaIndex (2,3,8),false,(231393/500000)⟩,
   ⟨areaIndex (1,4,8),false,(260059/500000)⟩, ⟨areaIndex (1,2,8),true,(305859/1000000)⟩, ⟨areaIndex (0,1,3),true,(304969/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(2889/4000)⟩, ⟨areaIndex (1,3,4),true,(717013/1000000)⟩, ⟨areaIndex (5,7,8),true,(153/1250)⟩,
   ⟨areaIndex (4,7,8),true,(117163/1000000)⟩, ⟨areaIndex (3,4,8),true,(95187/1000000)⟩, ⟨areaIndex (0,1,7),true,(118969/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[10, 14, 161],⟨areaIndex (3,4,9),true,(73539/250000)⟩⟩, .regular ⟨.polynomial 21,[165, 164, 9],⟨areaIndex (3,5,7),true,(771/2500)⟩⟩,
   .regular ⟨.polynomial 4,[21, 1, 9, 177, 150],⟨areaIndex (1,3,9),true,(33663/250000)⟩⟩, .regular ⟨.polynomial 23,[185, 2, 0, 13, 154],⟨areaIndex (3,8,9),true,(1061/10000)⟩⟩,
   .regular ⟨.polynomial 25,[185, 165, 28, 166, 7],⟨areaIndex (4,5,9),true,(94957/1000000)⟩⟩, .regular ⟨.polynomial 8,[182, 184, 15, 23, 6, 188, 7],⟨areaIndex (1,4,7),true,(225039/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 181, 165, 183, 1, 32, 134],⟨areaIndex (4,7,9),true,(51/500)⟩⟩, .regular ⟨.polynomial 9,[176, 25, 188, 33, 13, 180, 158],⟨areaIndex (2,5,7),true,(111209/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 178, 18, 26, 190, 181, 11],⟨areaIndex (2,3,7),true,(50007/250000)⟩⟩, .regular ⟨.polynomial 27,[198, 173, 10, 15, 13, 178, 137],⟨areaIndex (1,4,8),true,(58097/200000)⟩⟩,
   .regular ⟨.polynomial 28,[183, 26, 3],⟨areaIndex (2,4,9),true,(310611/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 181, 19],⟨areaIndex (2,5,8),true,(326609/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(326609/1000000)⟩, ⟨areaIndex (2,4,9),true,(310611/1000000)⟩, ⟨areaIndex (1,4,8),true,(58097/200000)⟩,
   ⟨areaIndex (2,3,7),true,(50007/250000)⟩, ⟨areaIndex (2,5,7),true,(111209/1000000)⟩, ⟨areaIndex (4,7,9),true,(51/500)⟩,
   ⟨areaIndex (1,4,7),true,(225039/1000000)⟩, ⟨areaIndex (4,5,9),true,(94957/1000000)⟩, ⟨areaIndex (3,8,9),true,(1061/10000)⟩,
   ⟨areaIndex (1,3,9),true,(33663/250000)⟩, ⟨areaIndex (3,5,7),true,(771/2500)⟩, ⟨areaIndex (3,4,9),true,(73539/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[22, 8, 173],⟨areaIndex (3,4,9),true,(294287/1000000)⟩⟩, .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 25] ⟨areaIndex (1,2,3),true,(167689/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[169, 172, 204, 205, 212, 18, 200],⟨areaIndex (1,2,7),true,(23973/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[28, 185, 194, 0, 196, 189, 177],⟨areaIndex (4,5,7),true,(9657/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[167, 16, 10, 199, 202, 191, 5],⟨areaIndex (2,7,9),true,(115629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[168, 27, 7, 199, 3, 194],⟨areaIndex (2,3,8),true,(117179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[169, 28, 8, 200, 15, 5],⟨areaIndex (3,8,9),true,(106141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[167, 29, 20, 1, 5, 170],⟨areaIndex (1,3,8),false,(23103/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[148, 18, 12, 11, 218, 25, 215],⟨areaIndex (0,1,7),true,(118989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[149, 185, 9, 3, 198, 190],⟨areaIndex (3,4,8),true,(95189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[167, 181, 5, 14, 23, 184, 183],⟨areaIndex (4,7,8),true,(117167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[167, 184, 4, 1, 21, 7, 182],⟨areaIndex (5,7,8),true,(12241/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(12241/100000)⟩, ⟨areaIndex (4,7,8),true,(117167/1000000)⟩, ⟨areaIndex (3,4,8),true,(95189/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(118989/1000000)⟩, ⟨areaIndex (1,3,8),false,(23103/50000)⟩, ⟨areaIndex (3,8,9),true,(106141/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(117179/500000)⟩, ⟨areaIndex (2,7,9),true,(115629/1000000)⟩, ⟨areaIndex (4,5,7),true,(9657/100000)⟩,
   ⟨areaIndex (1,2,7),true,(23973/200000)⟩, ⟨areaIndex (1,2,3),true,(167689/1000000)⟩, ⟨areaIndex (3,4,9),true,(294287/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[203, 1],⟨areaIndex (1,3,4),true,(717017/1000000)⟩⟩, .regular ⟨.polynomial 16,[204, 1],⟨areaIndex (1,3,5),true,(36113/50000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 219, 209],⟨areaIndex (0,1,3),true,(304989/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 206, 197],⟨areaIndex (1,2,8),true,(61173/200000)⟩⟩,
   .regular ⟨.polynomial 1,[179, 210, 6],⟨areaIndex (1,4,8),false,(130029/250000)⟩⟩, .regular ⟨.polynomial 19,[202, 199, 6],⟨areaIndex (2,4,8),true,(303167/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 11, 191],⟨areaIndex (3,4,9),true,(29433/100000)⟩⟩, .regular ⟨.polynomial 21,[195, 194, 7],⟨areaIndex (3,5,7),true,(30841/100000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 1, 7, 207, 180],⟨areaIndex (1,3,9),true,(26951/200000)⟩⟩, .regular ⟨.polynomial 23,[215, 2, 0, 11, 184],⟨areaIndex (3,8,9),true,(53083/500000)⟩⟩,
   .regular ⟨.polynomial 9,[203, 19, 215, 25, 8, 207, 185],⟨areaIndex (2,5,7),true,(55607/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 205, 13, 20, 217, 208, 6],⟨areaIndex (2,3,7),true,(200031/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(200031/1000000)⟩, ⟨areaIndex (2,5,7),true,(55607/500000)⟩, ⟨areaIndex (3,8,9),true,(53083/500000)⟩,
   ⟨areaIndex (1,3,9),true,(26951/200000)⟩, ⟨areaIndex (3,5,7),true,(30841/100000)⟩, ⟨areaIndex (3,4,9),true,(29433/100000)⟩,
   ⟨areaIndex (2,4,8),true,(303167/1000000)⟩, ⟨areaIndex (1,4,8),false,(130029/250000)⟩, ⟨areaIndex (1,2,8),true,(61173/200000)⟩,
   ⟨areaIndex (0,1,3),true,(304989/1000000)⟩, ⟨areaIndex (1,3,5),true,(36113/50000)⟩, ⟨areaIndex (1,3,4),true,(717017/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[225, 200, 6, 10, 8, 205, 164],⟨areaIndex (1,4,8),true,(72623/250000)⟩⟩, .regular ⟨.polynomial 12,[2, 207, 13],⟨areaIndex (2,5,8),true,(10207/31250)⟩⟩,
   .regular ⟨.polynomial 13,[16, 4, 199],⟨areaIndex (3,4,9),true,(58871/200000)⟩⟩, .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 19] ⟨areaIndex (1,2,3),true,(83857/500000)⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[191, 18, 3, 222, 0, 217],⟨areaIndex (2,3,8),true,(234361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[192, 19, 4, 223, 8, 2],⟨areaIndex (3,8,9),true,(53087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[190, 20, 12, 1, 2, 193],⟨areaIndex (1,3,8),false,(462051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[191, 21, 13, 2, 191],⟨areaIndex (3,4,8),false,(40447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[172, 12, 9, 8, 242, 17, 239],⟨areaIndex (0,1,7),true,(118993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[173, 209, 7, 4, 222, 214],⟨areaIndex (3,4,8),true,(9519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[190, 207, 4, 0, 14, 30, 205],⟨areaIndex (5,7,8),true,(30603/250000)⟩⟩, .regular ⟨.polynomial 16,[226, 0],⟨areaIndex (1,3,5),true,(361131/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(361131/500000)⟩, ⟨areaIndex (5,7,8),true,(30603/250000)⟩, ⟨areaIndex (3,4,8),true,(9519/100000)⟩,
   ⟨areaIndex (0,1,7),true,(118993/1000000)⟩, ⟨areaIndex (3,4,8),false,(40447/125000)⟩, ⟨areaIndex (1,3,8),false,(462051/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(53087/500000)⟩, ⟨areaIndex (2,3,8),true,(234361/1000000)⟩, ⟨areaIndex (1,2,3),true,(83857/500000)⟩,
   ⟨areaIndex (3,4,9),true,(58871/200000)⟩, ⟨areaIndex (2,5,8),true,(10207/31250)⟩, ⟨areaIndex (1,4,8),true,(72623/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[3, 241, 231],⟨areaIndex (0,1,3),true,(304993/1000000)⟩⟩, .regular ⟨.polynomial 1,[200, 231, 3],⟨areaIndex (1,4,8),false,(104023/200000)⟩⟩,
   .regular ⟨.polynomial 30,[198, 20, 4],⟨areaIndex (2,3,8),false,(462747/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 221, 4],⟨areaIndex (2,5,8),true,(163313/500000)⟩⟩,
   .regular ⟨.polynomial 21,[216, 215, 5],⟨areaIndex (3,5,7),true,(77103/250000)⟩⟩, .regular ⟨.polynomial 27,[242, 217, 23, 5, 25, 222, 181],⟨areaIndex (1,4,8),true,(290493/1000000)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 11] ⟨areaIndex (1,2,3),true,(167717/1000000)⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[203, 9, 25, 14, 0, 206],⟨areaIndex (1,3,8),false,(462049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[184, 3, 21, 20, 254, 7, 251],⟨areaIndex (0,1,7),true,(59497/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 250, 240],⟨areaIndex (0,1,3),true,(152497/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(152497/500000)⟩, ⟨areaIndex (0,1,7),true,(59497/500000)⟩, ⟨areaIndex (1,3,8),false,(462049/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(167717/1000000)⟩, ⟨areaIndex (1,4,8),true,(290493/1000000)⟩, ⟨areaIndex (3,5,7),true,(77103/250000)⟩,
   ⟨areaIndex (2,5,8),true,(163313/500000)⟩, ⟨areaIndex (2,3,8),false,(462747/1000000)⟩, ⟨areaIndex (1,4,8),false,(104023/200000)⟩,
   ⟨areaIndex (0,1,3),true,(304993/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(152497/500000)⟩, ⟨areaIndex (0,1,3),false,(69862583959/100000000000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,4),false,(57989/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(59497/500000)⟩,
   ⟨areaIndex (0,2,4),true,(121831546693/500000000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(167717/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(172753/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,4),true,(717017/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),true,(361131/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,8),false,(462049/1000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,4,5),false,(57989/200000)⟩, ⟨areaIndex (1,4,8),true,(290493/1000000)⟩, ⟨areaIndex (1,4,8),false,(104023/200000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),false,(861103721/1000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(234361/1000000)⟩, ⟨areaIndex (2,3,8),false,(462747/1000000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(303167/1000000)⟩, ⟨areaIndex (2,5,8),true,(163313/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(9519/100000)⟩,
   ⟨areaIndex (3,4,8),false,(40447/125000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(117167/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmpStage2
