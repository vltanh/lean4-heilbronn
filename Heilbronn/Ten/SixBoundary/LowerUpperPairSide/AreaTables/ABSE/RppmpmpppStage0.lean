module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((93/250),(440339/500000)), ((88717/200000),(907/1000)), ((75939/500000),(440339/500000)), ((545333/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((75939/500000),(40127/62500)), ((127601/1000000),(141839/200000)), ((303413/1000000),(907/1000)), ((13019/100000),(767603/1000000)), ((112577/200000),(1)), ((127601/1000000),(289019/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(105378767/125000000)⟩, ⟨areaIndex (2,3,9),false,(122365643/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(233978313841/250000000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (0,5,9),false,(153083/250000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,9),false,(401097050117/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(90297079131/250000000000)⟩, ⟨areaIndex (0,1,4),false,(166965141407/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (105378767/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (122365643/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (233978313841/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (153083/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (401097050117/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (90297079131/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (166965141407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 1 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 2 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 2 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 2 4 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 2 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 4 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 8 1 2 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 8 2 5 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 1 2 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 1 2 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,3,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,1,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,5,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,5,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(3,7,9),(5,7,9)]), ((-1023/1000),[(3,7,9)]), ((1023/1000),[(3,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,1,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,1,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,2,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,4,9) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,5,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,3,7) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,3,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,5,8) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨3,1,2,7,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 9 1 2 5 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 9 2 5 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 5 0 3 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 8 9 1 3 5 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 8 9 2 3 5 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,1,4,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,5,7,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,7,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (5,7,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def terms72 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation73 : Relation := .fan (0,3,9) 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 7 0 1 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 8 9 2 3 4 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (4,7,8,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (2,3,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (2,3,5) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (2,4,8,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 8 2 3 4 5

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 5 9 1 2 4 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,4,8,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (3,5,7,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def terms89 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation90 : Relation := .affine (1,5,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   clause89_holds S hs,
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 12],⟨areaIndex (2,7,8),false,(243181/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 31, 15],⟨areaIndex (2,7,9),false,(471031/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 31, 15],⟨areaIndex (2,8,9),false,(471031/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 36, 62, 46, 9],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 32, 62, 47, 10],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[64, 35, 63, 40, 7],⟨areaIndex (0,2,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 39, 60, 2, 13],⟨areaIndex (1,3,9),true,(104489/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 35, 57, 2, 10],⟨areaIndex (0,2,5),true,(251/2500)⟩⟩,
   .regular ⟨.polynomial 8,[3, 22, 46, 38, 8],⟨areaIndex (1,5,7),true,(55731/500000)⟩⟩, .regular ⟨.polynomial 9,[45, 23, 39, 32, 9],⟨areaIndex (3,5,7),true,(119969/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 32, 59, 45, 9],⟨areaIndex (0,3,7),true,(142543/1000000)⟩⟩, .regular ⟨.polynomial 11,[68, 33, 60, 45, 10],⟨areaIndex (0,3,8),true,(17783/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(17783/125000)⟩, ⟨areaIndex (0,3,7),true,(142543/1000000)⟩, ⟨areaIndex (3,5,7),true,(119969/500000)⟩,
   ⟨areaIndex (1,5,7),true,(55731/500000)⟩, ⟨areaIndex (0,2,5),true,(251/2500)⟩, ⟨areaIndex (1,3,9),true,(104489/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93731/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (2,8,9),false,(471031/1000000)⟩, ⟨areaIndex (2,7,9),false,(471031/1000000)⟩, ⟨areaIndex (2,7,8),false,(243181/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 25, 59, 41, 9],⟨areaIndex (0,5,8),true,(110171/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 28, 42, 35, 12],⟨areaIndex (3,5,8),true,(17783/125000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 76, 44, 75, 49, 74, 16],⟨areaIndex (0,1,7),true,(23369/200000)⟩⟩, .regular ⟨.polynomial 15,[61, 4, 54, 74, 60, 71, 26],⟨areaIndex (2,4,7),true,(98997/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 64, 46, 70, 51, 66, 22],⟨areaIndex (3,5,7),true,(4851/20000)⟩⟩, .regular ⟨.polynomial 17,[49, 65, 47, 69, 1, 67, 23],⟨areaIndex (4,5,7),true,(114573/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 59, 48, 79, 69, 14, 22],⟨areaIndex (0,2,7),true,(25957/250000)⟩⟩, .regular ⟨.polynomial 19,[49, 12, 33, 15, 47, 60, 23],⟨areaIndex (2,7,9),true,(118051/500000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 24, 50, 13, 34, 16, 48],⟨areaIndex (1,3,7),false,(612733/1000000)⟩⟩, .regular ⟨.polynomial 20,[38, 13, 69, 53, 73, 51, 21],⟨areaIndex (0,4,7),true,(94783/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 50, 43, 17, 15, 52, 24],⟨areaIndex (1,7,9),true,(60277/250000)⟩⟩, .regular ⟨.polynomial 22,[18, 43, 51, 63, 66, 9, 26],⟨areaIndex (2,3,8),true,(93577/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(93577/1000000)⟩, ⟨areaIndex (1,7,9),true,(60277/250000)⟩, ⟨areaIndex (0,4,7),true,(94783/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(612733/1000000)⟩, ⟨areaIndex (2,7,9),true,(118051/500000)⟩, ⟨areaIndex (0,2,7),true,(25957/250000)⟩,
   ⟨areaIndex (4,5,7),true,(114573/1000000)⟩, ⟨areaIndex (3,5,7),true,(4851/20000)⟩, ⟨areaIndex (2,4,7),true,(98997/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(23369/200000)⟩, ⟨areaIndex (3,5,8),true,(17783/125000)⟩, ⟨areaIndex (0,5,8),true,(110171/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54, 44, 38, 0, 52, 46, 22],⟨areaIndex (3,5,8),true,(210811/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 42, 53, 64, 68, 7, 28],⟨areaIndex (2,4,7),true,(22357/200000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 42, 64, 57, 69, 45, 26],⟨areaIndex (1,4,8),true,(98453/1000000)⟩⟩, .regular ⟨.polynomial 26,[38, 15, 67],⟨areaIndex (0,1,8),false,(129043/200000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 77, 65],⟨areaIndex (0,1,8),true,(60569/200000)⟩⟩, .regular ⟨.polynomial 28,[14, 77, 6],⟨areaIndex (0,1,9),true,(450953/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 8, 4],⟨areaIndex (0,2,4),true,(77599/250000)⟩⟩, .regular ⟨.polynomial 30,[12, 80, 58],⟨areaIndex (0,2,8),true,(72457/250000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 80, 12],⟨areaIndex (0,2,9),true,(43293/100000)⟩⟩, .regular ⟨.polynomial 32,[21, 80, 53],⟨areaIndex (0,3,9),true,(41033/125000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 81, 47],⟨areaIndex (0,5,9),true,(296171/1000000)⟩⟩, .regular ⟨.polynomial 34,[75, 8, 60],⟨areaIndex (1,3,4),true,(284453/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(284453/1000000)⟩, ⟨areaIndex (0,5,9),true,(296171/1000000)⟩, ⟨areaIndex (0,3,9),true,(41033/125000)⟩,
   ⟨areaIndex (0,2,9),true,(43293/100000)⟩, ⟨areaIndex (0,2,8),true,(72457/250000)⟩, ⟨areaIndex (0,2,4),true,(77599/250000)⟩,
   ⟨areaIndex (0,1,9),true,(450953/1000000)⟩, ⟨areaIndex (0,1,8),true,(60569/200000)⟩, ⟨areaIndex (0,1,8),false,(129043/200000)⟩,
   ⟨areaIndex (1,4,8),true,(98453/1000000)⟩, ⟨areaIndex (2,4,7),true,(22357/200000)⟩, ⟨areaIndex (3,5,8),true,(210811/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[75, 27, 18],⟨areaIndex (1,4,5),true,(63807/200000)⟩⟩, .regular ⟨.polynomial 36,[28, 74, 52],⟨areaIndex (1,5,8),true,(148731/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 69, 63],⟨areaIndex (2,3,4),true,(279577/1000000)⟩⟩, .regular ⟨.polynomial 38,[41, 40, 67],⟨areaIndex (3,5,9),false,(760867/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 67, 62],⟨areaIndex (2,3,7),true,(279577/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 71, 23],⟨areaIndex (2,4,5),true,(159679/500000)⟩⟩,
   .regular ⟨.polynomial 41,[72, 42, 22],⟨areaIndex (5,7,9),false,(513929/1000000)⟩⟩, .support 42 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [64, 22] ⟨areaIndex (1,3,9),true,(111891/1000000)⟩,
   .support 43 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [65, 1] ⟨areaIndex (3,5,9),true,(138837/1000000)⟩, .regular ⟨.polynomial 44,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 45,[7],⟨areaIndex (2,4,5),false,(720423/1000000)⟩⟩, .regular ⟨.polynomial 45,[5],⟨areaIndex (2,3,4),false,(340321/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(340321/500000)⟩, ⟨areaIndex (2,4,5),false,(720423/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),true,(138837/1000000)⟩, ⟨areaIndex (1,3,9),true,(111891/1000000)⟩, ⟨areaIndex (5,7,9),false,(513929/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(159679/500000)⟩, ⟨areaIndex (2,3,7),true,(279577/1000000)⟩, ⟨areaIndex (3,5,9),false,(760867/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279577/1000000)⟩, ⟨areaIndex (1,5,8),true,(148731/500000)⟩, ⟨areaIndex (1,4,5),true,(63807/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[59, 88, 36, 19, 101, 11, 74],⟨areaIndex (4,5,8),true,(129521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[59, 88, 27, 34, 17, 93, 80],⟨areaIndex (2,7,8),true,(57463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[22, 87, 99, 35, 103, 13, 1],⟨areaIndex (4,5,7),true,(132193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[56, 64, 98, 38, 60, 59],⟨areaIndex (0,1,8),false,(613379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,9, false⟩,[57, 65, 99, 39, 22, 90],⟨areaIndex (1,8,9),true,(173893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,9, false⟩,[58, 66, 100, 40, 20, 81],⟨areaIndex (2,8,9),true,(42789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[58, 37, 45, 95, 97, 87, 82],⟨areaIndex (2,7,9),true,(263081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[58, 68, 2, 17, 19, 81, 79],⟨areaIndex (3,4,8),true,(14003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 0, 87, 32, 101, 97, 95],⟨areaIndex (1,7,8),true,(59207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 40, 87, 16, 119, 118, 117],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[12, 41, 88, 17, 12],⟨areaIndex (2,3,7),false,(11429/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 42, 89, 18, 13],⟨areaIndex (3,5,7),false,(534423/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(534423/1000000)⟩, ⟨areaIndex (2,3,7),false,(11429/20000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (1,7,8),true,(59207/500000)⟩, ⟨areaIndex (3,4,8),true,(14003/125000)⟩, ⟨areaIndex (2,7,9),true,(263081/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(42789/250000)⟩, ⟨areaIndex (1,8,9),true,(173893/1000000)⟩, ⟨areaIndex (0,1,8),false,(613379/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(132193/1000000)⟩, ⟨areaIndex (2,7,8),true,(57463/500000)⟩, ⟨areaIndex (4,5,8),true,(129521/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[14, 43, 90, 19, 60, 15],⟨areaIndex (5,7,9),false,(96499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[2, 83, 11, 37, 30, 117, 39],⟨areaIndex (0,4,8),true,(26213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[3, 84, 12, 38, 63, 60],⟨areaIndex (2,8,9),false,(101697/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[4, 85, 13, 39, 21, 89, 12],⟨areaIndex (4,5,8),true,(2129/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,3, true⟩,[64, 78, 9, 94, 60, 68, 20],⟨areaIndex (1,3,7),false,(503597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[65, 79, 10, 95, 19, 98],⟨areaIndex (2,3,7),false,(496513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[66, 80, 11, 96, 67, 26],⟨areaIndex (3,7,9),false,(58711/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[67, 80, 13, 96, 28, 93, 91],⟨areaIndex (3,4,8),true,(56791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[1, 80, 88, 90, 123, 119, 33],⟨areaIndex (0,5,8),true,(62591/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[8, 81, 82, 84, 64, 114, 112],⟨areaIndex (1,2,8),true,(47701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[9, 82, 83, 85, 98, 15],⟨areaIndex (2,8,9),true,(7379/40000)⟩⟩, .regular ⟨.polynomial 46,[14, 83],⟨areaIndex (1,5,9),true,(89783/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(89783/125000)⟩, ⟨areaIndex (2,8,9),true,(7379/40000)⟩, ⟨areaIndex (1,2,8),true,(47701/500000)⟩,
   ⟨areaIndex (0,5,8),true,(62591/500000)⟩, ⟨areaIndex (3,4,8),true,(56791/500000)⟩, ⟨areaIndex (3,7,9),false,(58711/100000)⟩,
   ⟨areaIndex (2,3,7),false,(496513/1000000)⟩, ⟨areaIndex (1,3,7),false,(503597/1000000)⟩, ⟨areaIndex (4,5,8),true,(2129/15625)⟩,
   ⟨areaIndex (2,8,9),false,(101697/250000)⟩, ⟨areaIndex (0,4,8),true,(26213/200000)⟩, ⟨areaIndex (5,7,9),false,(96499/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[22, 84],⟨areaIndex (2,5,9),true,(89347/125000)⟩⟩, .regular ⟨.polynomial 47,[15, 122, 16],⟨areaIndex (0,1,8),true,(183019/500000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 122, 51],⟨areaIndex (0,1,9),true,(122183/250000)⟩⟩, .regular ⟨.polynomial 49,[56, 124, 25],⟨areaIndex (0,2,8),true,(155877/500000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 123, 92],⟨areaIndex (0,4,9),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 51,[8, 124, 90],⟨areaIndex (0,5,9),true,(155591/500000)⟩⟩,
   .regular ⟨.polynomial 52,[118, 21, 100],⟨areaIndex (1,3,7),true,(152207/500000)⟩⟩, .regular ⟨.polynomial 53,[55, 110, 11],⟨areaIndex (2,3,4),true,(300159/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[56, 30, 102],⟨areaIndex (2,3,7),true,(301503/1000000)⟩⟩, .regular ⟨.polynomial 55,[55, 111, 30],⟨areaIndex (2,4,5),true,(168489/500000)⟩⟩,
   .regular ⟨.polynomial 56,[112, 32, 97],⟨areaIndex (2,5,8),true,(150463/500000)⟩⟩, .regular ⟨.polynomial 2,[83, 12, 96],⟨areaIndex (2,5,8),false,(141389/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(141389/250000)⟩, ⟨areaIndex (2,5,8),true,(150463/500000)⟩, ⟨areaIndex (2,4,5),true,(168489/500000)⟩,
   ⟨areaIndex (2,3,7),true,(301503/1000000)⟩, ⟨areaIndex (2,3,4),true,(300159/1000000)⟩, ⟨areaIndex (1,3,7),true,(152207/500000)⟩,
   ⟨areaIndex (0,5,9),true,(155591/500000)⟩, ⟨areaIndex (0,4,9),true,(63413/200000)⟩, ⟨areaIndex (0,2,8),true,(155877/500000)⟩,
   ⟨areaIndex (0,1,9),true,(122183/250000)⟩, ⟨areaIndex (0,1,8),true,(183019/500000)⟩, ⟨areaIndex (2,5,9),true,(89347/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[145, 132, 26, 50, 92],⟨areaIndex (0,3,7),true,(14373/100000)⟩⟩, .regular ⟨.polynomial 4,[147, 12, 77, 128, 91],⟨areaIndex (1,2,5),true,(54619/500000)⟩⟩,
   .regular ⟨.polynomial 58,[145, 112, 141, 6, 40],⟨areaIndex (0,3,4),true,(6371/62500)⟩⟩, .regular ⟨.polynomial 59,[146, 109, 2, 63, 21],⟨areaIndex (0,3,8),true,(157079/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[84, 109, 9, 121, 22],⟨areaIndex (1,3,9),true,(116279/1000000)⟩⟩, .regular ⟨.polynomial 7,[149, 16, 11, 3, 92],⟨areaIndex (0,2,5),true,(53673/500000)⟩⟩,
   .regular ⟨.polynomial 61,[0, 116, 143, 126, 43],⟨areaIndex (0,3,5),true,(51723/500000)⟩⟩, .regular ⟨.polynomial 12,[15, 104, 138, 8, 28],⟨areaIndex (0,5,8),true,(140071/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[68, 104, 21, 114, 91],⟨areaIndex (3,8,9),true,(21267/200000)⟩⟩, .regular ⟨.polynomial 63,[7, 141, 123, 18, 138, 15, 99],⟨areaIndex (1,5,7),true,(121831/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[130, 142, 124, 60, 13, 16, 100],⟨areaIndex (3,5,7),true,(272179/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 143, 125, 18, 69, 17, 101],⟨areaIndex (4,5,7),true,(17221/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17221/125000)⟩, ⟨areaIndex (3,5,7),true,(272179/1000000)⟩, ⟨areaIndex (1,5,7),true,(121831/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(21267/200000)⟩, ⟨areaIndex (0,5,8),true,(140071/1000000)⟩, ⟨areaIndex (0,3,5),true,(51723/500000)⟩,
   ⟨areaIndex (0,2,5),true,(53673/500000)⟩, ⟨areaIndex (1,3,9),true,(116279/1000000)⟩, ⟨areaIndex (0,3,8),true,(157079/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(6371/62500)⟩, ⟨areaIndex (1,2,5),true,(54619/500000)⟩, ⟨areaIndex (0,3,7),true,(14373/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[126, 143, 46, 18, 13, 144, 102],⟨areaIndex (5,7,8),true,(104319/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 18, 127, 158, 148, 93, 101],⟨areaIndex (0,2,7),true,(1357/12500)⟩⟩,
   .regular ⟨.polynomial 65,[120, 8, 147, 134, 10, 128, 14],⟨areaIndex (0,3,7),true,(157603/1000000)⟩⟩, .regular ⟨.polynomial 20,[116, 9, 147, 17, 22, 129, 99],⟨areaIndex (0,4,7),true,(107677/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 27, 121, 14, 11, 130, 54],⟨areaIndex (1,7,9),true,(285423/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 8, 28, 141, 144, 76, 104],⟨areaIndex (2,3,8),true,(20877/200000)⟩⟩,
   .regular ⟨.polynomial 23,[132, 9, 116, 0, 29, 124, 100],⟨areaIndex (3,5,8),true,(55987/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 120, 30, 142, 146, 7, 106],⟨areaIndex (2,4,7),true,(733/6250)⟩⟩,
   .regular ⟨.polynomial 25,[18, 120, 32, 135, 147, 40, 104],⟨areaIndex (1,4,8),true,(53159/500000)⟩⟩, .regular ⟨.polynomial 66,[147, 117, 11, 12, 26, 118, 45],⟨areaIndex (1,8,9),true,(6187/31250)⟩⟩,
   .regular ⟨.polynomial 67,[142, 118, 136, 13, 25, 119, 46],⟨areaIndex (2,8,9),true,(191741/1000000)⟩⟩, .regular ⟨.polynomial 68,[49, 7, 146],⟨areaIndex (0,1,4),true,(355301/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(355301/1000000)⟩, ⟨areaIndex (2,8,9),true,(191741/1000000)⟩, ⟨areaIndex (1,8,9),true,(6187/31250)⟩,
   ⟨areaIndex (1,4,8),true,(53159/500000)⟩, ⟨areaIndex (2,4,7),true,(733/6250)⟩, ⟨areaIndex (3,5,8),true,(55987/250000)⟩,
   ⟨areaIndex (2,3,8),true,(20877/200000)⟩, ⟨areaIndex (1,7,9),true,(285423/1000000)⟩, ⟨areaIndex (0,4,7),true,(107677/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(157603/1000000)⟩, ⟨areaIndex (0,2,7),true,(1357/12500)⟩, ⟨areaIndex (5,7,8),true,(104319/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[50, 156, 7],⟨areaIndex (0,1,9),true,(533047/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 158, 59],⟨areaIndex (0,2,8),true,(158243/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 157, 123],⟨areaIndex (0,5,9),true,(326071/1000000)⟩⟩, .regular ⟨.polynomial 34,[151, 6, 43],⟨areaIndex (1,3,4),true,(3129/10000)⟩⟩,
   .regular ⟨.polynomial 35,[151, 18, 16],⟨areaIndex (1,4,5),true,(352599/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 56, 16],⟨areaIndex (1,5,8),true,(86141/250000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 145, 46],⟨areaIndex (2,3,4),true,(310967/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 65, 137],⟨areaIndex (2,3,7),true,(312311/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 146, 20],⟨areaIndex (2,4,5),true,(21753/62500)⟩⟩, .regular ⟨.polynomial 69,[147, 67, 20],⟨areaIndex (2,5,8),true,(62449/200000)⟩⟩,
   .regular ⟨.polynomial 70,[140, 25, 130],⟨areaIndex (3,7,9),true,(58467/200000)⟩⟩, .regular ⟨.polynomial 71,[22, 132, 131],⟨areaIndex (5,7,9),true,(290319/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(290319/1000000)⟩, ⟨areaIndex (3,7,9),true,(58467/200000)⟩, ⟨areaIndex (2,5,8),true,(62449/200000)⟩,
   ⟨areaIndex (2,4,5),true,(21753/62500)⟩, ⟨areaIndex (2,3,7),true,(312311/1000000)⟩, ⟨areaIndex (2,3,4),true,(310967/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(86141/250000)⟩, ⟨areaIndex (1,4,5),true,(352599/1000000)⟩, ⟨areaIndex (1,3,4),true,(3129/10000)⟩,
   ⟨areaIndex (0,5,9),true,(326071/1000000)⟩, ⟨areaIndex (0,2,8),true,(158243/500000)⟩, ⟨areaIndex (0,1,9),true,(533047/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 42 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [1, 55] ⟨areaIndex (1,3,9),true,(5937/40000)⟩, .support 43 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [2, 60] ⟨areaIndex (3,5,9),true,(19307/125000)⟩,
   .regular ⟨.polynomial 45,[7],⟨areaIndex (2,4,5),false,(689033/1000000)⟩⟩, .regular ⟨.polynomial 45,[6],⟨areaIndex (2,3,4),false,(40747/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[135, 164, 36, 50, 177, 11, 150],⟨areaIndex (4,5,8),true,(8707/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[135, 164, 25, 67, 15, 55, 156],⟨areaIndex (2,7,8),true,(59103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[74, 69, 175, 68, 179, 13, 1],⟨areaIndex (4,5,7),true,(72017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[131, 32, 33, 48, 170, 160, 54],⟨areaIndex (2,7,9),true,(284989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[63, 150, 71, 168, 20, 41, 28],⟨areaIndex (0,4,8),true,(29957/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[132, 142, 23, 15, 17, 155, 153],⟨areaIndex (3,4,8),true,(114851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 0, 161, 28, 175, 51, 169],⟨areaIndex (1,7,8),true,(123157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[85, 36, 161, 15, 85],⟨areaIndex (3,5,7),false,(501689/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(501689/1000000)⟩, ⟨areaIndex (1,7,8),true,(123157/1000000)⟩, ⟨areaIndex (3,4,8),true,(114851/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(29957/200000)⟩, ⟨areaIndex (2,7,9),true,(284989/1000000)⟩, ⟨areaIndex (4,5,7),true,(72017/500000)⟩,
   ⟨areaIndex (2,7,8),true,(59103/500000)⟩, ⟨areaIndex (4,5,8),true,(8707/62500)⟩, ⟨areaIndex (2,3,4),false,(40747/62500)⟩,
   ⟨areaIndex (2,4,5),false,(689033/1000000)⟩, ⟨areaIndex (3,5,9),true,(19307/125000)⟩, ⟨areaIndex (1,3,9),true,(5937/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[86, 37, 162, 16, 132, 10],⟨areaIndex (5,7,9),false,(450469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[67, 155, 7, 31, 192, 34],⟨areaIndex (0,3,8),true,(40781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[68, 156, 8, 32, 135, 132],⟨areaIndex (2,8,9),false,(393909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[69, 157, 9, 33, 18, 161, 8],⟨areaIndex (4,5,8),true,(151501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,3, true⟩,[136, 16, 8, 166, 132, 140, 15],⟨areaIndex (1,3,7),false,(242457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[137, 17, 9, 167, 180, 140],⟨areaIndex (1,7,9),false,(95667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[138, 18, 10, 168, 92, 171],⟨areaIndex (2,3,7),false,(96867/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[139, 19, 11, 169, 139],⟨areaIndex (2,7,9),false,(7183/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[140, 153, 33, 22, 25, 166, 164],⟨areaIndex (3,4,8),true,(23409/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[8, 153, 154, 44, 55, 186, 184],⟨areaIndex (1,2,8),true,(3011/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[9, 154, 155, 45, 48, 4],⟨areaIndex (1,7,8),false,(255677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[10, 155, 156, 46, 70, 15],⟨areaIndex (2,8,9),true,(103201/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(103201/500000)⟩, ⟨areaIndex (1,7,8),false,(255677/1000000)⟩, ⟨areaIndex (1,2,8),true,(3011/31250)⟩,
   ⟨areaIndex (3,4,8),true,(23409/200000)⟩, ⟨areaIndex (2,7,9),false,(7183/15625)⟩, ⟨areaIndex (2,3,7),false,(96867/200000)⟩,
   ⟨areaIndex (1,7,9),false,(95667/200000)⟩, ⟨areaIndex (1,3,7),false,(242457/500000)⟩, ⟨areaIndex (4,5,8),true,(151501/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(393909/1000000)⟩, ⟨areaIndex (0,3,8),true,(40781/250000)⟩, ⟨areaIndex (5,7,9),false,(450469/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 72,[166, 47],⟨areaIndex (2,3,5),true,(704169/1000000)⟩⟩, .regular ⟨.polynomial 0,[19, 157],⟨areaIndex (2,5,9),true,(89757/125000)⟩⟩,
   .regular ⟨.polynomial 49,[48, 195, 20],⟨areaIndex (0,2,8),true,(159883/500000)⟩⟩, .regular ⟨.polynomial 73,[13, 194, 54],⟨areaIndex (0,3,9),true,(362459/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 195, 164],⟨areaIndex (0,4,9),true,(67157/200000)⟩⟩, .regular ⟨.polynomial 52,[189, 18, 171],⟨areaIndex (1,3,7),true,(309157/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[48, 181, 9],⟨areaIndex (2,3,4),true,(31443/100000)⟩⟩, .regular ⟨.polynomial 54,[49, 25, 173],⟨areaIndex (2,3,7),true,(315591/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[48, 182, 25],⟨areaIndex (2,4,5),true,(177157/500000)⟩⟩, .regular ⟨.polynomial 56,[183, 27, 56],⟨areaIndex (2,5,8),true,(12621/40000)⟩⟩,
   .regular ⟨.polynomial 4,[216, 8, 64, 197, 160],⟨areaIndex (1,2,5),true,(6913/62500)⟩⟩, .regular ⟨.polynomial 58,[214, 181, 64, 4, 109],⟨areaIndex (0,3,4),true,(107021/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(107021/1000000)⟩, ⟨areaIndex (1,2,5),true,(6913/62500)⟩, ⟨areaIndex (2,5,8),true,(12621/40000)⟩,
   ⟨areaIndex (2,4,5),true,(177157/500000)⟩, ⟨areaIndex (2,3,7),true,(315591/1000000)⟩, ⟨areaIndex (2,3,4),true,(31443/100000)⟩,
   ⟨areaIndex (1,3,7),true,(309157/1000000)⟩, ⟨areaIndex (0,4,9),true,(67157/200000)⟩, ⟨areaIndex (0,3,9),true,(362459/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(159883/500000)⟩, ⟨areaIndex (2,5,9),true,(89757/125000)⟩, ⟨areaIndex (2,3,5),true,(704169/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 7,[216, 10, 45, 1, 159],⟨areaIndex (0,2,5),true,(109887/1000000)⟩⟩, .regular ⟨.polynomial 61,[0, 183, 210, 12, 34],⟨areaIndex (0,3,5),true,(54937/500000)⟩⟩,
   .regular ⟨.polynomial 74,[100, 180, 207, 8, 15],⟨areaIndex (0,3,7),true,(33739/200000)⟩⟩, .regular ⟨.polynomial 12,[12, 172, 206, 5, 24],⟨areaIndex (0,5,8),true,(149989/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[58, 172, 16, 182, 159],⟨areaIndex (3,8,9),true,(59427/500000)⟩⟩, .regular ⟨.polynomial 75,[15, 173, 33, 174, 28],⟨areaIndex (2,8,9),true,(5177/25000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 210, 192, 53, 207, 51, 168],⟨areaIndex (1,5,7),true,(32487/250000)⟩⟩, .regular ⟨.polynomial 16,[18, 211, 193, 15, 11, 52, 169],⟨areaIndex (3,5,7),true,(72803/250000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 212, 194, 15, 60, 53, 170],⟨areaIndex (4,5,7),true,(7379/50000)⟩⟩, .regular ⟨.polynomial 64,[195, 212, 39, 54, 11, 213, 171],⟨areaIndex (5,7,8),true,(55141/500000)⟩⟩,
   .regular ⟨.polynomial 20,[183, 9, 214, 13, 17, 196, 166],⟨areaIndex (0,4,7),true,(7031/62500)⟩⟩, .regular ⟨.polynomial 21,[17, 21, 48, 12, 46, 197, 121],⟨areaIndex (1,7,9),true,(295623/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(295623/1000000)⟩, ⟨areaIndex (0,4,7),true,(7031/62500)⟩, ⟨areaIndex (5,7,8),true,(55141/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7379/50000)⟩, ⟨areaIndex (3,5,7),true,(72803/250000)⟩, ⟨areaIndex (1,5,7),true,(32487/250000)⟩,
   ⟨areaIndex (2,8,9),true,(5177/25000)⟩, ⟨areaIndex (3,8,9),true,(59427/500000)⟩, ⟨areaIndex (0,5,8),true,(149989/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(33739/200000)⟩, ⟨areaIndex (0,3,5),true,(54937/500000)⟩, ⟨areaIndex (0,2,5),true,(109887/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 76,[228, 40, 57, 213, 59, 198, 171],⟨areaIndex (0,2,7),true,(113687/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 8, 23, 209, 212, 66, 172],⟨areaIndex (2,3,8),true,(107651/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[200, 9, 50, 0, 24, 192, 30],⟨areaIndex (3,5,8),true,(237291/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 188, 25, 210, 214, 6, 174],⟨areaIndex (2,4,7),true,(118989/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[21, 185, 198, 10, 19, 11, 126],⟨areaIndex (4,8,9),true,(99903/1000000)⟩⟩, .regular ⟨.polynomial 67,[28, 185, 203, 12, 21, 186, 41],⟨areaIndex (2,8,9),true,(211069/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[116, 7, 213],⟨areaIndex (0,1,4),true,(9003/25000)⟩⟩, .regular ⟨.polynomial 28,[117, 223, 7],⟨areaIndex (0,1,9),true,(543247/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 225, 50],⟨areaIndex (0,2,8),true,(324893/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 224, 190],⟨areaIndex (0,5,9),true,(335989/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[217, 15, 13],⟨areaIndex (1,4,5),true,(11579/31250)⟩⟩, .regular ⟨.polynomial 37,[9, 210, 38],⟨areaIndex (2,3,4),true,(4964/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4964/15625)⟩, ⟨areaIndex (1,4,5),true,(11579/31250)⟩, ⟨areaIndex (0,5,9),true,(335989/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(324893/1000000)⟩, ⟨areaIndex (0,1,9),true,(543247/1000000)⟩, ⟨areaIndex (0,1,4),true,(9003/25000)⟩,
   ⟨areaIndex (2,8,9),true,(211069/1000000)⟩, ⟨areaIndex (4,8,9),true,(99903/1000000)⟩, ⟨areaIndex (2,4,7),true,(118989/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(237291/1000000)⟩, ⟨areaIndex (2,3,8),true,(107651/1000000)⟩, ⟨areaIndex (0,2,7),true,(113687/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[10, 54, 202],⟨areaIndex (2,3,7),true,(318857/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 211, 16],⟨areaIndex (2,4,5),true,(359569/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[212, 56, 16],⟨areaIndex (2,5,8),true,(20093/62500)⟩⟩, .regular ⟨.polynomial 70,[205, 22, 195],⟨areaIndex (3,7,9),true,(152427/500000)⟩⟩,
   .regular ⟨.polynomial 78,[202, 11, 196],⟨areaIndex (4,7,9),true,(285903/1000000)⟩⟩, .regular ⟨.polynomial 71,[19, 198, 197],⟨areaIndex (5,7,9),true,(148141/500000)⟩⟩,
   .support 42 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [2, 49] ⟨areaIndex (1,3,9),true,(160349/1000000)⟩, .support 43 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [3, 54] ⟨areaIndex (3,5,9),true,(85307/500000)⟩,
   .regular ⟨.polynomial 45,[8],⟨areaIndex (2,4,5),false,(10661/15625)⟩⟩, .regular ⟨.polynomial 45,[7],⟨areaIndex (2,3,4),false,(640431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[200, 229, 23, 132, 13, 48, 221],⟨areaIndex (2,7,8),true,(29821/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[139, 60, 240, 133, 244, 12, 55],⟨areaIndex (4,5,7),true,(5993/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(5993/40000)⟩, ⟨areaIndex (2,7,8),true,(29821/250000)⟩, ⟨areaIndex (2,3,4),false,(640431/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(10661/15625)⟩, ⟨areaIndex (3,5,9),true,(85307/500000)⟩, ⟨areaIndex (1,3,9),true,(160349/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(148141/500000)⟩, ⟨areaIndex (4,7,9),true,(285903/1000000)⟩, ⟨areaIndex (3,7,9),true,(152427/500000)⟩,
   ⟨areaIndex (2,5,8),true,(20093/62500)⟩, ⟨areaIndex (2,4,5),true,(359569/1000000)⟩, ⟨areaIndex (2,3,7),true,(318857/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[196, 28, 29, 42, 235, 225, 46],⟨areaIndex (2,7,9),true,(18063/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[56, 215, 62, 233, 18, 37, 26],⟨areaIndex (0,4,8),true,(39153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[4, 53, 225, 24, 239, 44, 233],⟨areaIndex (1,7,8),true,(124389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[149, 31, 225, 14, 149],⟨areaIndex (3,5,7),false,(495143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[150, 32, 226, 15, 196, 8],⟨areaIndex (5,7,9),false,(442727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[58, 219, 6, 27, 256, 38],⟨areaIndex (0,3,8),true,(85377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[59, 220, 7, 28, 199, 58],⟨areaIndex (2,8,9),false,(194433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,3, true⟩,[199, 13, 6, 229, 195, 203, 12],⟨areaIndex (1,3,7),false,(475879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[200, 14, 7, 230, 243, 203],⟨areaIndex (1,7,9),false,(471057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[201, 15, 8, 231, 155, 234],⟨areaIndex (2,3,7),false,(2987/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[202, 16, 9, 232, 202],⟨areaIndex (2,7,9),false,(453749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[203, 216, 29, 20, 23, 229, 227],⟨areaIndex (3,4,8),true,(117787/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(117787/1000000)⟩, ⟨areaIndex (2,7,9),false,(453749/1000000)⟩, ⟨areaIndex (2,3,7),false,(2987/6250)⟩,
   ⟨areaIndex (1,7,9),false,(471057/1000000)⟩, ⟨areaIndex (1,3,7),false,(475879/1000000)⟩, ⟨areaIndex (2,8,9),false,(194433/500000)⟩,
   ⟨areaIndex (0,3,8),true,(85377/500000)⟩, ⟨areaIndex (5,7,9),false,(442727/1000000)⟩, ⟨areaIndex (3,5,7),false,(495143/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(124389/1000000)⟩, ⟨areaIndex (0,4,8),true,(39153/250000)⟩, ⟨areaIndex (2,7,9),true,(18063/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[7, 216, 217, 38, 49, 249, 247],⟨areaIndex (1,2,8),true,(48349/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[8, 217, 218, 39, 42, 4],⟨areaIndex (1,7,8),false,(122929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[9, 218, 219, 40, 60, 13],⟨areaIndex (2,8,9),true,(42309/200000)⟩⟩, .regular ⟨.polynomial 72,[229, 41],⟨areaIndex (2,3,5),true,(177533/250000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 220],⟨areaIndex (2,5,9),true,(359567/500000)⟩⟩, .regular ⟨.polynomial 47,[151, 258, 14],⟨areaIndex (0,1,8),true,(372013/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 259, 19],⟨areaIndex (0,2,8),true,(325971/1000000)⟩⟩, .regular ⟨.polynomial 73,[13, 258, 50],⟨areaIndex (0,3,9),true,(23913/62500)⟩⟩,
   .regular ⟨.polynomial 50,[18, 259, 39],⟨areaIndex (0,4,9),true,(69903/200000)⟩⟩, .regular ⟨.polynomial 52,[253, 18, 235],⟨areaIndex (1,3,7),true,(310389/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[44, 245, 10],⟨areaIndex (2,3,4),true,(159219/500000)⟩⟩, .regular ⟨.polynomial 54,[45, 24, 237],⟨areaIndex (2,3,7),true,(63987/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(63987/200000)⟩, ⟨areaIndex (2,3,4),true,(159219/500000)⟩, ⟨areaIndex (1,3,7),true,(310389/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(69903/200000)⟩, ⟨areaIndex (0,3,9),true,(23913/62500)⟩, ⟨areaIndex (0,2,8),true,(325971/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(372013/1000000)⟩, ⟨areaIndex (2,5,9),true,(359567/500000)⟩, ⟨areaIndex (2,3,5),true,(177533/250000)⟩,
   ⟨areaIndex (2,8,9),true,(42309/200000)⟩, ⟨areaIndex (1,7,8),false,(122929/500000)⟩, ⟨areaIndex (1,2,8),true,(48349/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[44, 246, 24],⟨areaIndex (2,4,5),true,(180907/500000)⟩⟩, .regular ⟨.polynomial 56,[247, 26, 51],⟨areaIndex (2,5,8),true,(161283/500000)⟩⟩,
   .regular ⟨.polynomial 4,[280, 9, 61, 261, 224],⟨areaIndex (1,2,5),true,(111093/1000000)⟩⟩, .regular ⟨.polynomial 58,[278, 245, 61, 4, 173],⟨areaIndex (0,3,4),true,(21947/200000)⟩⟩,
   .regular ⟨.polynomial 7,[280, 11, 42, 1, 223],⟨areaIndex (0,2,5),true,(5567/50000)⟩⟩, .regular ⟨.polynomial 61,[0, 247, 274, 13, 32],⟨areaIndex (0,3,5),true,(3499/31250)⟩⟩,
   .regular ⟨.polynomial 79,[12, 244, 271, 262, 16],⟨areaIndex (0,3,8),true,(175899/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 236, 270, 5, 24],⟨areaIndex (0,5,8),true,(77551/500000)⟩⟩,
   .regular ⟨.polynomial 62,[54, 236, 17, 246, 223],⟨areaIndex (3,8,9),true,(12207/100000)⟩⟩, .regular ⟨.polynomial 75,[16, 237, 32, 238, 28],⟨areaIndex (2,8,9),true,(52943/250000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 274, 256, 50, 271, 48, 232],⟨areaIndex (1,5,7),true,(132709/1000000)⟩⟩, .regular ⟨.polynomial 16,[19, 275, 257, 15, 11, 49, 233],⟨areaIndex (3,5,7),true,(75331/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(75331/250000)⟩, ⟨areaIndex (1,5,7),true,(132709/1000000)⟩, ⟨areaIndex (2,8,9),true,(52943/250000)⟩,
   ⟨areaIndex (3,8,9),true,(12207/100000)⟩, ⟨areaIndex (0,5,8),true,(77551/500000)⟩, ⟨areaIndex (0,3,8),true,(175899/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(3499/31250)⟩, ⟨areaIndex (0,2,5),true,(5567/50000)⟩, ⟨areaIndex (0,3,4),true,(21947/200000)⟩,
   ⟨areaIndex (1,2,5),true,(111093/1000000)⟩, ⟨areaIndex (2,5,8),true,(161283/500000)⟩, ⟨areaIndex (2,4,5),true,(180907/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[11, 276, 258, 15, 56, 50, 234],⟨areaIndex (4,5,7),true,(4779/31250)⟩⟩, .regular ⟨.polynomial 64,[259, 276, 38, 51, 11, 277, 235],⟨areaIndex (5,7,8),true,(113437/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[45, 9, 278, 13, 17, 260, 230],⟨areaIndex (0,4,7),true,(11623/100000)⟩⟩, .regular ⟨.polynomial 21,[17, 22, 47, 12, 44, 261, 185],⟨areaIndex (1,7,9),true,(299879/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[292, 39, 54, 277, 56, 262, 235],⟨areaIndex (0,2,7),true,(58043/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 8, 24, 273, 276, 62, 236],⟨areaIndex (2,3,8),true,(109527/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[264, 9, 48, 0, 25, 256, 31],⟨areaIndex (3,5,8),true,(243929/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 50, 26, 274, 278, 6, 238],⟨areaIndex (2,4,7),true,(120591/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[21, 249, 262, 10, 19, 11, 190],⟨areaIndex (4,8,9),true,(5153/50000)⟩⟩, .regular ⟨.polynomial 67,[29, 249, 267, 12, 21, 250, 41],⟨areaIndex (2,8,9),true,(216399/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[180, 7, 277],⟨areaIndex (0,1,4),true,(181927/500000)⟩⟩, .regular ⟨.polynomial 28,[181, 287, 7],⟨areaIndex (0,1,9),true,(547503/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(547503/1000000)⟩, ⟨areaIndex (0,1,4),true,(181927/500000)⟩, ⟨areaIndex (2,8,9),true,(216399/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(5153/50000)⟩, ⟨areaIndex (2,4,7),true,(120591/1000000)⟩, ⟨areaIndex (3,5,8),true,(243929/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(109527/1000000)⟩, ⟨areaIndex (0,2,7),true,(58043/500000)⟩, ⟨areaIndex (1,7,9),true,(299879/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11623/100000)⟩, ⟨areaIndex (5,7,8),true,(113437/1000000)⟩, ⟨areaIndex (4,5,7),true,(4779/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[7, 289, 49],⟨areaIndex (0,2,8),true,(32837/100000)⟩⟩, .regular ⟨.polynomial 32,[18, 288, 16],⟨areaIndex (0,3,9),true,(390969/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 289, 255],⟨areaIndex (0,5,9),true,(170551/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 274, 39],⟨areaIndex (2,3,4),true,(160157/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 53, 266],⟨areaIndex (2,3,7),true,(321811/1000000)⟩⟩, .regular ⟨.polynomial 80,[43, 52, 61],⟨areaIndex (2,3,9),true,(57971/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 276, 17],⟨areaIndex (2,4,5),true,(366519/1000000)⟩⟩, .regular ⟨.polynomial 69,[277, 56, 17],⟨areaIndex (2,5,8),true,(325721/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[270, 23, 260],⟨areaIndex (3,7,9),true,(30807/100000)⟩⟩, .regular ⟨.polynomial 78,[267, 12, 261],⟨areaIndex (4,7,9),true,(14453/50000)⟩⟩,
   .regular ⟨.polynomial 71,[20, 263, 262],⟨areaIndex (5,7,9),true,(299437/1000000)⟩⟩, .support 42 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [2, 51] ⟨areaIndex (1,3,9),true,(82381/500000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(82381/500000)⟩, ⟨areaIndex (5,7,9),true,(299437/1000000)⟩, ⟨areaIndex (4,7,9),true,(14453/50000)⟩,
   ⟨areaIndex (3,7,9),true,(30807/100000)⟩, ⟨areaIndex (2,5,8),true,(325721/1000000)⟩, ⟨areaIndex (2,4,5),true,(366519/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(57971/500000)⟩, ⟨areaIndex (2,3,7),true,(321811/1000000)⟩, ⟨areaIndex (2,3,4),true,(160157/500000)⟩,
   ⟨areaIndex (0,5,9),true,(170551/500000)⟩, ⟨areaIndex (0,3,9),true,(390969/1000000)⟩, ⟨areaIndex (0,2,8),true,(32837/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 43 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [3, 55] ⟨areaIndex (3,5,9),true,(34949/200000)⟩, .regular ⟨.polynomial 45,[6],⟨areaIndex (2,3,4),false,(633481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[264, 293, 23, 196, 13, 49, 285],⟨areaIndex (2,7,8),true,(23947/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[259, 27, 28, 41, 298, 9, 46],⟨areaIndex (2,7,9),true,(293217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[56, 278, 61, 296, 17, 36, 25],⟨areaIndex (0,4,8),true,(80333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[3, 53, 288, 23, 302, 43, 296],⟨areaIndex (1,7,8),true,(62457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[212, 30, 288, 13, 212],⟨areaIndex (3,5,7),false,(492189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[213, 31, 289, 14, 259, 6],⟨areaIndex (5,7,9),false,(219779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[58, 282, 5, 26, 261, 57],⟨areaIndex (2,8,9),false,(24127/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,3, true⟩,[261, 10, 5, 291, 257, 265, 9],⟨areaIndex (1,3,7),false,(117827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[262, 11, 6, 292, 305, 265],⟨areaIndex (1,7,9),false,(233603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[263, 12, 7, 293, 217, 17],⟨areaIndex (2,3,7),false,(94399/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(94399/200000)⟩, ⟨areaIndex (1,7,9),false,(233603/500000)⟩, ⟨areaIndex (1,3,7),false,(117827/250000)⟩,
   ⟨areaIndex (2,8,9),false,(24127/62500)⟩, ⟨areaIndex (5,7,9),false,(219779/500000)⟩, ⟨areaIndex (3,5,7),false,(492189/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(62457/500000)⟩, ⟨areaIndex (0,4,8),true,(80333/500000)⟩, ⟨areaIndex (2,7,9),true,(293217/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(23947/200000)⟩, ⟨areaIndex (2,3,4),false,(633481/1000000)⟩, ⟨areaIndex (3,5,9),true,(34949/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[264, 13, 8, 294, 264],⟨areaIndex (2,7,9),false,(225297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[265, 278, 27, 17, 21, 291, 289],⟨areaIndex (3,4,8),true,(29519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[6, 278, 279, 36, 47, 311, 309],⟨areaIndex (1,2,8),true,(24207/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[7, 279, 280, 37, 40, 4],⟨areaIndex (1,7,8),false,(241429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[8, 280, 281, 38, 298, 3],⟨areaIndex (2,7,8),false,(30031/125000)⟩⟩, .regular ⟨.polynomial 0,[14, 281],⟨areaIndex (2,5,9),true,(143917/200000)⟩⟩,
   .regular ⟨.polynomial 47,[212, 319, 12],⟨areaIndex (0,1,8),true,(186269/500000)⟩⟩, .regular ⟨.polynomial 49,[38, 320, 16],⟨areaIndex (0,2,8),true,(328821/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 319, 35],⟨areaIndex (0,4,9),true,(178363/500000)⟩⟩, .regular ⟨.polynomial 52,[313, 15, 295],⟨areaIndex (1,3,7),true,(155457/500000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 305, 8],⟨areaIndex (2,3,4),true,(320603/1000000)⟩⟩, .regular ⟨.polynomial 81,[30, 305, 47],⟨areaIndex (2,3,5),true,(143227/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(143227/200000)⟩, ⟨areaIndex (2,3,4),true,(320603/1000000)⟩, ⟨areaIndex (1,3,7),true,(155457/500000)⟩,
   ⟨areaIndex (0,4,9),true,(178363/500000)⟩, ⟨areaIndex (0,2,8),true,(328821/1000000)⟩, ⟨areaIndex (0,1,8),true,(186269/500000)⟩,
   ⟨areaIndex (2,5,9),true,(143917/200000)⟩, ⟨areaIndex (2,7,8),false,(30031/125000)⟩, ⟨areaIndex (1,7,8),false,(241429/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(24207/250000)⟩, ⟨areaIndex (3,4,8),true,(29519/250000)⟩, ⟨areaIndex (2,7,9),false,(225297/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[42, 21, 298],⟨areaIndex (2,3,7),true,(161131/500000)⟩⟩, .regular ⟨.polynomial 56,[307, 22, 47],⟨areaIndex (2,5,8),true,(81543/250000)⟩⟩,
   .regular ⟨.polynomial 3,[340, 32, 337, 321, 284],⟨areaIndex (1,2,3),true,(13567/125000)⟩⟩, .regular ⟨.polynomial 4,[341, 9, 58, 322, 285],⟨areaIndex (1,2,5),true,(27837/250000)⟩⟩,
   .regular ⟨.polynomial 58,[339, 306, 58, 5, 234],⟨areaIndex (0,3,4),true,(110737/1000000)⟩⟩, .regular ⟨.polynomial 7,[341, 11, 38, 1, 284],⟨areaIndex (0,2,5),true,(22417/200000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 304, 331, 322, 14],⟨areaIndex (0,3,8),true,(2802/15625)⟩⟩, .regular ⟨.polynomial 12,[11, 296, 330, 5, 22],⟨areaIndex (0,5,8),true,(39449/250000)⟩⟩,
   .regular ⟨.polynomial 62,[50, 296, 46, 306, 15],⟨areaIndex (3,8,9),true,(25233/200000)⟩⟩, .regular ⟨.polynomial 63,[5, 333, 315, 45, 330, 42, 291],⟨areaIndex (1,5,7),true,(133999/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 334, 316, 44, 9, 43, 292],⟨areaIndex (3,5,7),true,(1227/4000)⟩⟩, .regular ⟨.polynomial 17,[40, 335, 317, 14, 51, 44, 293],⟨areaIndex (4,5,7),true,(156189/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(156189/1000000)⟩, ⟨areaIndex (3,5,7),true,(1227/4000)⟩, ⟨areaIndex (1,5,7),true,(133999/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(25233/200000)⟩, ⟨areaIndex (0,5,8),true,(39449/250000)⟩, ⟨areaIndex (0,3,8),true,(2802/15625)⟩,
   ⟨areaIndex (0,2,5),true,(22417/200000)⟩, ⟨areaIndex (0,3,4),true,(110737/1000000)⟩, ⟨areaIndex (1,2,5),true,(27837/250000)⟩,
   ⟨areaIndex (1,2,3),true,(13567/125000)⟩, ⟨areaIndex (2,5,8),true,(81543/250000)⟩, ⟨areaIndex (2,3,7),true,(161131/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 64,[318, 335, 33, 45, 10, 336, 294],⟨areaIndex (5,7,8),true,(115021/1000000)⟩⟩, .regular ⟨.polynomial 20,[39, 7, 337, 42, 16, 319, 289],⟨areaIndex (0,4,7),true,(118217/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 20, 41, 10, 38, 320, 244],⟨areaIndex (1,7,9),true,(301383/1000000)⟩⟩, .regular ⟨.polynomial 76,[351, 35, 48, 336, 51, 321, 294],⟨areaIndex (0,2,7),true,(23487/200000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 7, 22, 332, 335, 57, 295],⟨areaIndex (2,3,8),true,(3461/31250)⟩⟩, .regular ⟨.polynomial 23,[323, 8, 42, 0, 23, 315, 28],⟨areaIndex (3,5,8),true,(62039/250000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 44, 24, 333, 337, 6, 297],⟨areaIndex (2,4,7),true,(60707/500000)⟩⟩, .regular ⟨.polynomial 77,[20, 308, 321, 57, 48, 10, 249],⟨areaIndex (4,8,9),true,(21209/200000)⟩⟩,
   .regular ⟨.polynomial 67,[20, 308, 326, 11, 19, 309, 37],⟨areaIndex (2,8,9),true,(110023/500000)⟩⟩, .regular ⟨.polynomial 68,[239, 7, 336],⟨areaIndex (0,1,4),true,(365841/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[240, 346, 7],⟨areaIndex (0,1,9),true,(549007/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 348, 44],⟨areaIndex (0,2,8),true,(33017/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(33017/100000)⟩, ⟨areaIndex (0,1,9),true,(549007/1000000)⟩, ⟨areaIndex (0,1,4),true,(365841/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(110023/500000)⟩, ⟨areaIndex (4,8,9),true,(21209/200000)⟩, ⟨areaIndex (2,4,7),true,(60707/500000)⟩,
   ⟨areaIndex (3,5,8),true,(62039/250000)⟩, ⟨areaIndex (2,3,8),true,(3461/31250)⟩, ⟨areaIndex (0,2,7),true,(23487/200000)⟩,
   ⟨areaIndex (1,7,9),true,(301383/1000000)⟩, ⟨areaIndex (0,4,7),true,(118217/1000000)⟩, ⟨areaIndex (5,7,8),true,(115021/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[17, 347, 15],⟨areaIndex (0,3,9),true,(398493/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 348, 314],⟨areaIndex (0,5,9),true,(85949/250000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 333, 36],⟨areaIndex (2,3,4),true,(80457/250000)⟩⟩, .regular ⟨.polynomial 39,[10, 48, 325],⟨areaIndex (2,3,7),true,(323487/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[40, 48, 55],⟨areaIndex (2,3,9),true,(32323/250000)⟩⟩, .regular ⟨.polynomial 40,[10, 335, 17],⟨areaIndex (2,4,5),true,(370603/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[337, 9, 10],⟨areaIndex (2,4,9),true,(419091/1000000)⟩⟩, .regular ⟨.polynomial 69,[337, 52, 18],⟨areaIndex (2,5,8),true,(81939/250000)⟩⟩,
   .regular ⟨.polynomial 70,[330, 23, 320],⟨areaIndex (3,7,9),true,(62433/200000)⟩⟩, .regular ⟨.polynomial 78,[327, 13, 321],⟨areaIndex (4,7,9),true,(58409/200000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 323, 322],⟨areaIndex (5,7,9),true,(301021/1000000)⟩⟩, .support 42 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [2, 49] ⟨areaIndex (1,3,9),true,(84173/500000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(84173/500000)⟩, ⟨areaIndex (5,7,9),true,(301021/1000000)⟩, ⟨areaIndex (4,7,9),true,(58409/200000)⟩,
   ⟨areaIndex (3,7,9),true,(62433/200000)⟩, ⟨areaIndex (2,5,8),true,(81939/250000)⟩, ⟨areaIndex (2,4,9),true,(419091/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(370603/1000000)⟩, ⟨areaIndex (2,3,9),true,(32323/250000)⟩, ⟨areaIndex (2,3,7),true,(323487/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(80457/250000)⟩, ⟨areaIndex (0,5,9),true,(85949/250000)⟩, ⟨areaIndex (0,3,9),true,(398493/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 43 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [3, 52] ⟨areaIndex (3,5,9),true,(35607/200000)⟩, .regular ⟨.polynomial 45,[7],⟨areaIndex (2,3,4),false,(629397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[324, 353, 24, 256, 14, 47, 345],⟨areaIndex (2,7,8),true,(59981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[319, 28, 29, 41, 358, 10, 45],⟨areaIndex (2,7,9),true,(295537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[54, 338, 58, 356, 18, 35, 26],⟨areaIndex (0,4,8),true,(3251/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[3, 51, 348, 24, 362, 43, 356],⟨areaIndex (1,7,8),true,(125199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[272, 31, 348, 14, 272],⟨areaIndex (3,5,7),false,(490513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[273, 32, 349, 15, 319, 6],⟨areaIndex (5,7,9),false,(437663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[56, 342, 5, 27, 321, 55],⟨areaIndex (2,8,9),false,(383901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,3, true⟩,[321, 10, 5, 351, 42, 325, 9],⟨areaIndex (1,3,7),false,(93553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[322, 11, 6, 352, 365, 325],⟨areaIndex (1,7,9),false,(465273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[323, 12, 7, 353, 277, 18],⟨areaIndex (2,3,7),false,(234409/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(234409/500000)⟩, ⟨areaIndex (1,7,9),false,(465273/1000000)⟩, ⟨areaIndex (1,3,7),false,(93553/200000)⟩,
   ⟨areaIndex (2,8,9),false,(383901/1000000)⟩, ⟨areaIndex (5,7,9),false,(437663/1000000)⟩, ⟨areaIndex (3,5,7),false,(490513/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125199/1000000)⟩, ⟨areaIndex (0,4,8),true,(3251/20000)⟩, ⟨areaIndex (2,7,9),true,(295537/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(59981/500000)⟩, ⟨areaIndex (2,3,4),false,(629397/1000000)⟩, ⟨areaIndex (3,5,9),true,(35607/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[324, 13, 8, 354, 324],⟨areaIndex (2,7,9),false,(44901/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[325, 338, 28, 17, 22, 351, 349],⟨areaIndex (3,4,8),true,(118243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[6, 338, 339, 37, 46, 371, 369],⟨areaIndex (1,2,8),true,(48449/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[7, 339, 340, 38, 41, 4],⟨areaIndex (1,7,8),false,(119533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[8, 340, 341, 39, 358, 3],⟨areaIndex (2,7,8),false,(119213/500000)⟩⟩, .regular ⟨.polynomial 0,[14, 341],⟨areaIndex (2,5,9),true,(179953/250000)⟩⟩,
   .regular ⟨.polynomial 47,[272, 379, 12],⟨areaIndex (0,1,8),true,(372823/1000000)⟩⟩, .regular ⟨.polynomial 49,[39, 380, 16],⟨areaIndex (0,2,8),true,(330397/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 379, 36],⟨areaIndex (0,4,9),true,(72319/200000)⟩⟩, .regular ⟨.polynomial 52,[373, 15, 355],⟨areaIndex (1,3,7),true,(311199/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[41, 365, 8],⟨areaIndex (2,3,4),true,(64399/200000)⟩⟩, .regular ⟨.polynomial 81,[31, 365, 48],⟨areaIndex (2,3,5),true,(723237/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(723237/1000000)⟩, ⟨areaIndex (2,3,4),true,(64399/200000)⟩, ⟨areaIndex (1,3,7),true,(311199/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(72319/200000)⟩, ⟨areaIndex (0,2,8),true,(330397/1000000)⟩, ⟨areaIndex (0,1,8),true,(372823/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(179953/250000)⟩, ⟨areaIndex (2,7,8),false,(119213/500000)⟩, ⟨areaIndex (1,7,8),false,(119533/500000)⟩,
   ⟨areaIndex (1,2,8),true,(48449/500000)⟩, ⟨areaIndex (3,4,8),true,(118243/1000000)⟩, ⟨areaIndex (2,7,9),false,(44901/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 54,[43, 21, 358],⟨areaIndex (2,3,7),true,(161857/500000)⟩⟩, .regular ⟨.polynomial 56,[367, 22, 48],⟨areaIndex (2,5,8),true,(327983/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[400, 8, 56, 381, 344],⟨areaIndex (1,2,5),true,(55739/500000)⟩⟩, .regular ⟨.polynomial 83,[384, 32, 382, 44, 14],⟨areaIndex (1,2,4),true,(2239/20000)⟩⟩,
   .regular ⟨.polynomial 7,[400, 10, 38, 1, 343],⟨areaIndex (0,2,5),true,(28119/250000)⟩⟩, .regular ⟨.polynomial 84,[35, 28, 11, 367, 295],⟨areaIndex (4,5,9),true,(18319/125000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 364, 391, 382, 14],⟨areaIndex (0,3,8),true,(181211/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 356, 390, 5, 22],⟨areaIndex (0,5,8),true,(39873/250000)⟩⟩,
   .regular ⟨.polynomial 62,[51, 356, 47, 366, 15],⟨areaIndex (3,8,9),true,(12903/100000)⟩⟩, .regular ⟨.polynomial 85,[10, 1, 371, 13, 39, 2, 299],⟨areaIndex (0,4,8),true,(82271/500000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 394, 376, 47, 391, 44, 352],⟨areaIndex (1,5,7),true,(134579/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 395, 377, 46, 10, 45, 353],⟨areaIndex (3,5,7),true,(7767/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(7767/25000)⟩, ⟨areaIndex (1,5,7),true,(134579/1000000)⟩, ⟨areaIndex (0,4,8),true,(82271/500000)⟩,
   ⟨areaIndex (3,8,9),true,(12903/100000)⟩, ⟨areaIndex (0,5,8),true,(39873/250000)⟩, ⟨areaIndex (0,3,8),true,(181211/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(18319/125000)⟩, ⟨areaIndex (0,2,5),true,(28119/250000)⟩, ⟨areaIndex (1,2,4),true,(2239/20000)⟩,
   ⟨areaIndex (1,2,5),true,(55739/500000)⟩, ⟨areaIndex (2,5,8),true,(327983/1000000)⟩, ⟨areaIndex (2,3,7),true,(161857/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[42, 396, 378, 15, 53, 46, 354],⟨areaIndex (4,5,7),true,(31653/200000)⟩⟩, .regular ⟨.polynomial 64,[379, 396, 34, 47, 11, 397, 355],⟨areaIndex (5,7,8),true,(115841/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 9, 398, 44, 17, 380, 350],⟨areaIndex (0,4,7),true,(119737/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 21, 42, 12, 39, 381, 305],⟨areaIndex (1,7,9),true,(151301/500000)⟩⟩,
   .regular ⟨.polynomial 76,[412, 36, 50, 397, 53, 382, 355],⟨areaIndex (0,2,7),true,(118083/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 8, 23, 393, 396, 59, 356],⟨areaIndex (2,3,8),true,(55777/500000)⟩⟩,
   .regular ⟨.polynomial 23,[384, 9, 43, 0, 24, 376, 29],⟨areaIndex (3,5,8),true,(250601/1000000)⟩⟩, .regular ⟨.polynomial 86,[15, 44, 394, 25, 400, 13, 358],⟨areaIndex (2,4,7),true,(24419/200000)⟩⟩,
   .regular ⟨.polynomial 77,[21, 369, 382, 59, 50, 11, 310],⟨areaIndex (4,8,9),true,(1083/10000)⟩⟩, .regular ⟨.polynomial 67,[21, 369, 387, 12, 20, 370, 38],⟨areaIndex (2,8,9),true,(111481/500000)⟩⟩,
   .regular ⟨.polynomial 28,[300, 406, 6],⟨areaIndex (0,1,9),true,(275113/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 408, 44],⟨areaIndex (0,2,8),true,(66209/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(66209/200000)⟩, ⟨areaIndex (0,1,9),true,(275113/500000)⟩, ⟨areaIndex (2,8,9),true,(111481/500000)⟩,
   ⟨areaIndex (4,8,9),true,(1083/10000)⟩, ⟨areaIndex (2,4,7),true,(24419/200000)⟩, ⟨areaIndex (3,5,8),true,(250601/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(55777/500000)⟩, ⟨areaIndex (0,2,7),true,(118083/1000000)⟩, ⟨areaIndex (1,7,9),true,(151301/500000)⟩,
   ⟨areaIndex (0,4,7),true,(119737/1000000)⟩, ⟨areaIndex (5,7,8),true,(115841/1000000)⟩, ⟨areaIndex (4,5,7),true,(31653/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[17, 407, 15],⟨areaIndex (0,3,9),true,(403241/1000000)⟩⟩, .regular ⟨.polynomial 87,[15, 408, 4],⟨areaIndex (0,4,9),true,(182921/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 409, 375],⟨areaIndex (0,5,9),true,(86373/250000)⟩⟩, .regular ⟨.polynomial 37,[9, 394, 37],⟨areaIndex (2,3,4),true,(322797/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 49, 386],⟨areaIndex (2,3,7),true,(81129/250000)⟩⟩, .regular ⟨.polynomial 80,[41, 49, 56],⟨areaIndex (2,3,9),true,(34721/250000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 396, 17],⟨areaIndex (2,4,5),true,(4667/12500)⟩⟩, .regular ⟨.polynomial 82,[398, 9, 10],⟨areaIndex (2,4,9),true,(212131/500000)⟩⟩,
   .regular ⟨.polynomial 69,[398, 53, 18],⟨areaIndex (2,5,8),true,(328803/1000000)⟩⟩, .regular ⟨.polynomial 88,[21, 60, 49],⟨areaIndex (3,5,9),true,(92591/500000)⟩⟩,
   .regular ⟨.polynomial 70,[392, 25, 382],⟨areaIndex (3,7,9),true,(31503/100000)⟩⟩, .regular ⟨.polynomial 78,[389, 14, 383],⟨areaIndex (4,7,9),true,(2943/10000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2943/10000)⟩, ⟨areaIndex (3,7,9),true,(31503/100000)⟩, ⟨areaIndex (3,5,9),true,(92591/500000)⟩,
   ⟨areaIndex (2,5,8),true,(328803/1000000)⟩, ⟨areaIndex (2,4,9),true,(212131/500000)⟩, ⟨areaIndex (2,4,5),true,(4667/12500)⟩,
   ⟨areaIndex (2,3,9),true,(34721/250000)⟩, ⟨areaIndex (2,3,7),true,(81129/250000)⟩, ⟨areaIndex (2,3,4),true,(322797/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(86373/250000)⟩, ⟨areaIndex (0,4,9),true,(182921/500000)⟩, ⟨areaIndex (0,3,9),true,(403241/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 71,[22, 385, 384],⟨areaIndex (5,7,9),true,(301841/1000000)⟩⟩, .support 42 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [2, 51] ⟨areaIndex (1,3,9),true,(170983/1000000)⟩,
   .regular ⟨.polynomial 45,[7],⟨areaIndex (2,3,4),false,(7833/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[385, 414, 24, 317, 15, 48, 406],⟨areaIndex (2,7,8),true,(120077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[380, 28, 29, 42, 419, 10, 46],⟨areaIndex (2,7,9),true,(297121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 51, 408, 23, 422, 43, 416],⟨areaIndex (1,7,8),true,(125383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[332, 30, 408, 13, 332],⟨areaIndex (3,5,7),false,(122371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[333, 31, 409, 14, 379, 9],⟨areaIndex (5,7,9),false,(217987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[56, 402, 4, 26, 381, 55],⟨areaIndex (2,8,9),false,(191371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[381, 8, 4, 411, 424, 384],⟨areaIndex (1,7,9),false,(29017/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[382, 9, 5, 412, 336, 16],⟨areaIndex (2,3,7),false,(466877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[383, 10, 6, 413, 383],⟨areaIndex (2,7,9),false,(44819/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(44819/100000)⟩, ⟨areaIndex (2,3,7),false,(466877/1000000)⟩, ⟨areaIndex (1,7,9),false,(29017/62500)⟩,
   ⟨areaIndex (2,8,9),false,(191371/500000)⟩, ⟨areaIndex (5,7,9),false,(217987/500000)⟩, ⟨areaIndex (3,5,7),false,(122371/250000)⟩,
   ⟨areaIndex (1,7,8),true,(125383/1000000)⟩, ⟨areaIndex (2,7,9),true,(297121/1000000)⟩, ⟨areaIndex (2,7,8),true,(120077/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(7833/12500)⟩, ⟨areaIndex (1,3,9),true,(170983/1000000)⟩, ⟨areaIndex (5,7,9),true,(301841/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[384, 397, 26, 15, 20, 410, 408],⟨areaIndex (3,4,8),true,(2367/20000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[5, 397, 398, 35, 46, 430, 428],⟨areaIndex (1,2,8),true,(96941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[6, 398, 399, 36, 39, 4],⟨areaIndex (1,7,8),false,(59373/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[7, 399, 400, 37, 417, 3],⟨areaIndex (2,7,8),false,(11857/50000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 400],⟨areaIndex (2,5,9),true,(719927/1000000)⟩⟩, .regular ⟨.polynomial 47,[331, 438, 11],⟨areaIndex (0,1,8),true,(373007/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 439, 14],⟨areaIndex (0,2,8),true,(8279/25000)⟩⟩, .regular ⟨.polynomial 52,[431, 13, 413],⟨areaIndex (1,3,7),true,(311383/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 423, 7],⟨areaIndex (2,3,4),true,(40363/125000)⟩⟩, .regular ⟨.polynomial 81,[28, 423, 45],⟨areaIndex (2,3,5),true,(182049/250000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 18, 416],⟨areaIndex (2,3,7),true,(324631/1000000)⟩⟩, .regular ⟨.polynomial 56,[425, 19, 45],⟨areaIndex (2,5,8),true,(164459/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(164459/500000)⟩, ⟨areaIndex (2,3,7),true,(324631/1000000)⟩, ⟨areaIndex (2,3,5),true,(182049/250000)⟩,
   ⟨areaIndex (2,3,4),true,(40363/125000)⟩, ⟨areaIndex (1,3,7),true,(311383/1000000)⟩, ⟨areaIndex (0,2,8),true,(8279/25000)⟩,
   ⟨areaIndex (0,1,8),true,(373007/1000000)⟩, ⟨areaIndex (2,5,9),true,(719927/1000000)⟩, ⟨areaIndex (2,7,8),false,(11857/50000)⟩,
   ⟨areaIndex (1,7,8),false,(59373/250000)⟩, ⟨areaIndex (1,2,8),true,(96941/1000000)⟩, ⟨areaIndex (3,4,8),true,(2367/20000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 3,[458, 30, 455, 439, 402],⟨areaIndex (1,2,3),true,(111611/1000000)⟩⟩, .regular ⟨.polynomial 4,[459, 8, 56, 440, 403],⟨areaIndex (1,2,5),true,(55773/500000)⟩⟩,
   .regular ⟨.polynomial 83,[443, 30, 441, 42, 14],⟨areaIndex (1,2,4),true,(113369/1000000)⟩⟩, .regular ⟨.polynomial 7,[459, 10, 36, 1, 402],⟨areaIndex (0,2,5),true,(56357/500000)⟩⟩,
   .regular ⟨.polynomial 84,[33, 30, 11, 426, 354],⟨areaIndex (4,5,9),true,(150047/1000000)⟩⟩, .regular ⟨.polynomial 79,[11, 423, 450, 441, 14],⟨areaIndex (0,3,8),true,(45621/250000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 415, 449, 6, 21],⟨areaIndex (0,5,8),true,(40097/250000)⟩⟩, .regular ⟨.polynomial 62,[49, 415, 45, 425, 15],⟨areaIndex (3,8,9),true,(32797/250000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 1, 430, 13, 37, 2, 358],⟨areaIndex (0,4,8),true,(83087/500000)⟩⟩, .regular ⟨.polynomial 63,[7, 453, 435, 46, 450, 42, 411],⟨areaIndex (1,5,7),true,(134979/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 454, 436, 45, 11, 43, 412],⟨areaIndex (3,5,7),true,(313229/1000000)⟩⟩, .regular ⟨.polynomial 17,[40, 455, 437, 45, 51, 44, 413],⟨areaIndex (4,5,7),true,(159839/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(159839/1000000)⟩, ⟨areaIndex (3,5,7),true,(313229/1000000)⟩, ⟨areaIndex (1,5,7),true,(134979/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(83087/500000)⟩, ⟨areaIndex (3,8,9),true,(32797/250000)⟩, ⟨areaIndex (0,5,8),true,(40097/250000)⟩,
   ⟨areaIndex (0,3,8),true,(45621/250000)⟩, ⟨areaIndex (4,5,9),true,(150047/1000000)⟩, ⟨areaIndex (0,2,5),true,(56357/500000)⟩,
   ⟨areaIndex (1,2,4),true,(113369/1000000)⟩, ⟨areaIndex (1,2,5),true,(55773/500000)⟩, ⟨areaIndex (1,2,3),true,(111611/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 64,[438, 455, 32, 45, 12, 456, 414],⟨areaIndex (5,7,8),true,(116317/1000000)⟩⟩, .regular ⟨.polynomial 20,[37, 9, 457, 42, 47, 439, 409],⟨areaIndex (0,4,7),true,(60447/500000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 21, 39, 12, 36, 440, 364],⟨areaIndex (1,7,9),true,(151717/500000)⟩⟩, .regular ⟨.polynomial 76,[471, 34, 48, 456, 52, 441, 414],⟨areaIndex (0,2,7),true,(11853/100000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 8, 23, 452, 455, 57, 415],⟨areaIndex (2,3,8),true,(4483/40000)⟩⟩, .regular ⟨.polynomial 23,[443, 9, 40, 0, 24, 435, 29],⟨areaIndex (3,5,8),true,(126043/500000)⟩⟩,
   .regular ⟨.polynomial 86,[15, 41, 453, 25, 459, 13, 417],⟨areaIndex (2,4,7),true,(12301/100000)⟩⟩, .regular ⟨.polynomial 77,[22, 428, 441, 57, 48, 11, 369],⟨areaIndex (4,8,9),true,(109973/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 428, 446, 12, 21, 429, 37],⟨areaIndex (2,8,9),true,(112479/500000)⟩⟩, .regular ⟨.polynomial 28,[359, 465, 6],⟨areaIndex (0,1,9),true,(275529/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 467, 42],⟨areaIndex (0,2,8),true,(331607/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 466, 15],⟨areaIndex (0,3,9),true,(25417/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(25417/62500)⟩, ⟨areaIndex (0,2,8),true,(331607/1000000)⟩, ⟨areaIndex (0,1,9),true,(275529/500000)⟩,
   ⟨areaIndex (2,8,9),true,(112479/500000)⟩, ⟨areaIndex (4,8,9),true,(109973/1000000)⟩, ⟨areaIndex (2,4,7),true,(12301/100000)⟩,
   ⟨areaIndex (3,5,8),true,(126043/500000)⟩, ⟨areaIndex (2,3,8),true,(4483/40000)⟩, ⟨areaIndex (0,2,7),true,(11853/100000)⟩,
   ⟨areaIndex (1,7,9),true,(151717/500000)⟩, ⟨areaIndex (0,4,7),true,(60447/500000)⟩, ⟨areaIndex (5,7,8),true,(116317/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 87,[15, 467, 4],⟨areaIndex (0,4,9),true,(369147/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 468, 434],⟨areaIndex (0,5,9),true,(86597/250000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 453, 37],⟨areaIndex (2,3,4),true,(12937/40000)⟩⟩, .regular ⟨.polynomial 39,[10, 47, 445],⟨areaIndex (2,3,7),true,(10161/31250)⟩⟩,
   .regular ⟨.polynomial 80,[41, 47, 53],⟨areaIndex (2,3,9),true,(72637/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 455, 17],⟨areaIndex (2,4,5),true,(375849/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[457, 9, 10],⟨areaIndex (2,4,9),true,(427931/1000000)⟩⟩, .regular ⟨.polynomial 69,[457, 51, 18],⟨areaIndex (2,5,8),true,(164697/500000)⟩⟩,
   .regular ⟨.polynomial 88,[21, 57, 48],⟨areaIndex (3,5,9),true,(38457/200000)⟩⟩, .regular ⟨.polynomial 70,[451, 25, 441],⟨areaIndex (3,7,9),true,(79297/250000)⟩⟩,
   .regular ⟨.polynomial 78,[448, 14, 442],⟨areaIndex (4,7,9),true,(295973/1000000)⟩⟩, .regular ⟨.polynomial 71,[22, 444, 443],⟨areaIndex (5,7,9),true,(302317/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(302317/1000000)⟩, ⟨areaIndex (4,7,9),true,(295973/1000000)⟩, ⟨areaIndex (3,7,9),true,(79297/250000)⟩,
   ⟨areaIndex (3,5,9),true,(38457/200000)⟩, ⟨areaIndex (2,5,8),true,(164697/500000)⟩, ⟨areaIndex (2,4,9),true,(427931/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(375849/1000000)⟩, ⟨areaIndex (2,3,9),true,(72637/500000)⟩, ⟨areaIndex (2,3,7),true,(10161/31250)⟩,
   ⟨areaIndex (2,3,4),true,(12937/40000)⟩, ⟨areaIndex (0,5,9),true,(86597/250000)⟩, ⟨areaIndex (0,4,9),true,(369147/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 89,[35],⟨areaIndex (1,2,5),true,(111611/1000000)⟩⟩, .regular ⟨.polynomial 45,[7],⟨areaIndex (2,3,4),false,(624151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[444, 473, 24, 376, 15, 48, 465],⟨areaIndex (2,7,8),true,(120151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[439, 28, 29, 43, 478, 10, 46],⟨areaIndex (2,7,9),true,(37271/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 51, 467, 23, 481, 44, 475],⟨areaIndex (1,7,8),true,(125539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[391, 30, 467, 13, 391],⟨areaIndex (3,5,7),false,(30553/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[392, 31, 468, 14, 438, 9],⟨areaIndex (5,7,9),false,(217327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[56, 461, 4, 26, 440, 55],⟨areaIndex (2,8,9),false,(382057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[440, 8, 4, 470, 483, 443],⟨areaIndex (1,7,9),false,(463691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[441, 9, 5, 471, 395, 16],⟨areaIndex (2,3,7),false,(23283/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[442, 10, 6, 472, 442],⟨areaIndex (2,7,9),false,(223857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[443, 456, 26, 15, 20, 469, 467],⟨areaIndex (3,4,8),true,(118419/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(118419/1000000)⟩, ⟨areaIndex (2,7,9),false,(223857/500000)⟩, ⟨areaIndex (2,3,7),false,(23283/50000)⟩,
   ⟨areaIndex (1,7,9),false,(463691/1000000)⟩, ⟨areaIndex (2,8,9),false,(382057/1000000)⟩, ⟨areaIndex (5,7,9),false,(217327/500000)⟩,
   ⟨areaIndex (3,5,7),false,(30553/62500)⟩, ⟨areaIndex (1,7,8),true,(125539/1000000)⟩, ⟨areaIndex (2,7,9),true,(37271/125000)⟩,
   ⟨areaIndex (2,7,8),true,(120151/1000000)⟩, ⟨areaIndex (2,3,4),false,(624151/1000000)⟩, ⟨areaIndex (1,2,5),true,(111611/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[5, 456, 457, 35, 11, 489, 487],⟨areaIndex (1,2,8),true,(48491/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[6, 457, 458, 36, 39, 4],⟨areaIndex (1,7,8),false,(47277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[7, 458, 459, 37, 476, 3],⟨areaIndex (2,7,8),false,(236227/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 459],⟨areaIndex (2,5,9),true,(720001/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[390, 497, 11],⟨areaIndex (0,1,8),true,(373163/1000000)⟩⟩, .regular ⟨.polynomial 49,[37, 498, 14],⟨areaIndex (0,2,8),true,(331681/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[490, 13, 472],⟨areaIndex (1,3,7),true,(311539/1000000)⟩⟩, .regular ⟨.polynomial 53,[38, 482, 7],⟨areaIndex (2,3,4),true,(161747/500000)⟩⟩,
   .regular ⟨.polynomial 81,[28, 482, 45],⟨areaIndex (2,3,5),true,(731381/1000000)⟩⟩, .regular ⟨.polynomial 54,[40, 18, 475],⟨areaIndex (2,3,7),true,(162613/500000)⟩⟩,
   .regular ⟨.polynomial 56,[484, 19, 45],⟨areaIndex (2,5,8),true,(82367/250000)⟩⟩, .regular ⟨.polynomial 3,[517, 30, 514, 498, 461],⟨areaIndex (1,2,3),true,(112467/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(112467/1000000)⟩, ⟨areaIndex (2,5,8),true,(82367/250000)⟩, ⟨areaIndex (2,3,7),true,(162613/500000)⟩,
   ⟨areaIndex (2,3,5),true,(731381/1000000)⟩, ⟨areaIndex (2,3,4),true,(161747/500000)⟩, ⟨areaIndex (1,3,7),true,(311539/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(331681/1000000)⟩, ⟨areaIndex (0,1,8),true,(373163/1000000)⟩, ⟨areaIndex (2,5,9),true,(720001/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(236227/1000000)⟩, ⟨areaIndex (1,7,8),false,(47277/200000)⟩, ⟨areaIndex (1,2,8),true,(48491/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 83,[501, 29, 499, 41, 13],⟨areaIndex (1,2,4),true,(57221/500000)⟩⟩, .regular ⟨.polynomial 60,[1, 27, 6, 32, 15],⟨areaIndex (1,3,9),true,(173799/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[518, 10, 36, 25, 461],⟨areaIndex (0,2,5),true,(112853/1000000)⟩⟩, .regular ⟨.polynomial 84,[33, 30, 11, 485, 413],⟨areaIndex (4,5,9),true,(76753/500000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 482, 509, 500, 14],⟨areaIndex (0,3,8),true,(917/5000)⟩⟩, .regular ⟨.polynomial 12,[11, 474, 508, 6, 21],⟨areaIndex (0,5,8),true,(20117/125000)⟩⟩,
   .regular ⟨.polynomial 62,[49, 474, 45, 484, 15],⟨areaIndex (3,8,9),true,(66343/500000)⟩⟩, .regular ⟨.polynomial 85,[11, 1, 489, 13, 37, 2, 417],⟨areaIndex (0,4,8),true,(167407/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[31, 512, 494, 46, 509, 42, 470],⟨areaIndex (1,5,7),true,(135219/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 513, 495, 45, 11, 43, 471],⟨areaIndex (3,5,7),true,(314831/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 514, 496, 45, 51, 44, 472],⟨areaIndex (4,5,7),true,(16123/100000)⟩⟩, .regular ⟨.polynomial 64,[497, 514, 32, 45, 12, 515, 473],⟨areaIndex (5,7,8),true,(58291/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(58291/500000)⟩, ⟨areaIndex (4,5,7),true,(16123/100000)⟩, ⟨areaIndex (3,5,7),true,(314831/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(135219/1000000)⟩, ⟨areaIndex (0,4,8),true,(167407/1000000)⟩, ⟨areaIndex (3,8,9),true,(66343/500000)⟩,
   ⟨areaIndex (0,5,8),true,(20117/125000)⟩, ⟨areaIndex (0,3,8),true,(917/5000)⟩, ⟨areaIndex (4,5,9),true,(76753/500000)⟩,
   ⟨areaIndex (0,2,5),true,(112853/1000000)⟩, ⟨areaIndex (1,3,9),true,(173799/1000000)⟩, ⟨areaIndex (1,2,4),true,(57221/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 20,[37, 9, 516, 42, 47, 498, 468],⟨areaIndex (0,4,7),true,(24361/200000)⟩⟩, .regular ⟨.polynomial 21,[18, 21, 39, 36, 11, 499, 423],⟨areaIndex (1,7,9),true,(1901/6250)⟩⟩,
   .regular ⟨.polynomial 76,[530, 34, 48, 515, 52, 500, 473],⟨areaIndex (0,2,7),true,(23761/200000)⟩⟩, .regular ⟨.polynomial 22,[38, 8, 23, 511, 514, 57, 474],⟨areaIndex (2,3,8),true,(112417/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[502, 9, 40, 0, 24, 494, 29],⟨areaIndex (3,5,8),true,(25303/100000)⟩⟩, .regular ⟨.polynomial 86,[16, 41, 512, 25, 518, 13, 476],⟨areaIndex (2,4,7),true,(24753/200000)⟩⟩,
   .regular ⟨.polynomial 77,[22, 487, 500, 57, 48, 11, 428],⟨areaIndex (4,8,9),true,(111219/1000000)⟩⟩, .regular ⟨.polynomial 67,[22, 487, 505, 12, 21, 488, 37],⟨areaIndex (2,8,9),true,(113127/500000)⟩⟩,
   .regular ⟨.polynomial 28,[418, 524, 6],⟨areaIndex (0,1,9),true,(68973/125000)⟩⟩, .regular ⟨.polynomial 30,[6, 526, 42],⟨areaIndex (0,2,8),true,(82989/250000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 525, 15],⟨areaIndex (0,3,9),true,(204543/500000)⟩⟩, .regular ⟨.polynomial 87,[15, 526, 4],⟨areaIndex (0,4,9),true,(185813/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(185813/500000)⟩, ⟨areaIndex (0,3,9),true,(204543/500000)⟩, ⟨areaIndex (0,2,8),true,(82989/250000)⟩,
   ⟨areaIndex (0,1,9),true,(68973/125000)⟩, ⟨areaIndex (2,8,9),true,(113127/500000)⟩, ⟨areaIndex (4,8,9),true,(111219/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(24753/200000)⟩, ⟨areaIndex (3,5,8),true,(25303/100000)⟩, ⟨areaIndex (2,3,8),true,(112417/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(23761/200000)⟩, ⟨areaIndex (1,7,9),true,(1901/6250)⟩, ⟨areaIndex (0,4,7),true,(24361/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 33,[18, 527, 493],⟨areaIndex (0,5,9),true,(43367/125000)⟩⟩, .regular ⟨.polynomial 37,[9, 512, 37],⟨areaIndex (2,3,4),true,(80959/250000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 47, 504],⟨areaIndex (2,3,7),true,(5087/15625)⟩⟩, .regular ⟨.polynomial 80,[41, 47, 53],⟨areaIndex (2,3,9),true,(2339/15625)⟩⟩,
   .regular ⟨.polynomial 40,[10, 514, 17],⟨areaIndex (2,4,5),true,(75599/200000)⟩⟩, .regular ⟨.polynomial 82,[516, 9, 10],⟨areaIndex (2,4,9),true,(430473/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[516, 51, 18],⟨areaIndex (2,5,8),true,(329733/1000000)⟩⟩, .regular ⟨.polynomial 88,[21, 57, 48],⟨areaIndex (3,5,9),true,(39473/200000)⟩⟩,
   .regular ⟨.polynomial 70,[510, 25, 500],⟨areaIndex (3,7,9),true,(159343/500000)⟩⟩, .regular ⟨.polynomial 78,[507, 14, 501],⟨areaIndex (4,7,9),true,(297219/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[22, 503, 502],⟨areaIndex (5,7,9),true,(151291/500000)⟩⟩, .regular ⟨.polynomial 89,[35],⟨areaIndex (1,2,5),true,(112467/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(112467/1000000)⟩, ⟨areaIndex (5,7,9),true,(151291/500000)⟩, ⟨areaIndex (4,7,9),true,(297219/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(159343/500000)⟩, ⟨areaIndex (3,5,9),true,(39473/200000)⟩, ⟨areaIndex (2,5,8),true,(329733/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(430473/1000000)⟩, ⟨areaIndex (2,4,5),true,(75599/200000)⟩, ⟨areaIndex (2,3,9),true,(2339/15625)⟩,
   ⟨areaIndex (2,3,7),true,(5087/15625)⟩, ⟨areaIndex (2,3,4),true,(80959/250000)⟩, ⟨areaIndex (0,5,9),true,(43367/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 45,[7],⟨areaIndex (2,3,4),false,(124401/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[503, 532, 24, 435, 15, 48, 524],⟨areaIndex (2,7,8),true,(601/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[498, 28, 29, 43, 537, 10, 46],⟨areaIndex (2,7,9),true,(29891/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 51, 526, 23, 540, 44, 534],⟨areaIndex (1,7,8),true,(5027/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[450, 30, 526, 13, 450],⟨areaIndex (3,5,7),false,(30527/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[451, 31, 527, 14, 497, 9],⟨areaIndex (5,7,9),false,(433747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[56, 520, 4, 26, 499, 55],⟨areaIndex (2,8,9),false,(381631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[499, 8, 4, 529, 542, 502],⟨areaIndex (1,7,9),false,(57921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[500, 9, 5, 530, 454, 16],⟨areaIndex (2,3,7),false,(464887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[501, 10, 6, 531, 501],⟨areaIndex (2,7,9),false,(447449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[502, 515, 26, 15, 20, 528, 526],⟨areaIndex (3,4,8),true,(1851/15625)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[5, 515, 516, 35, 11, 548, 546],⟨areaIndex (1,2,8),true,(97173/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(97173/1000000)⟩, ⟨areaIndex (3,4,8),true,(1851/15625)⟩, ⟨areaIndex (2,7,9),false,(447449/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(464887/1000000)⟩, ⟨areaIndex (1,7,9),false,(57921/125000)⟩, ⟨areaIndex (2,8,9),false,(381631/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(433747/1000000)⟩, ⟨areaIndex (3,5,7),false,(30527/62500)⟩, ⟨areaIndex (1,7,8),true,(5027/40000)⟩,
   ⟨areaIndex (2,7,9),true,(29891/100000)⟩, ⟨areaIndex (2,7,8),true,(601/5000)⟩, ⟨areaIndex (2,3,4),false,(124401/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[6, 516, 517, 36, 39, 4],⟨areaIndex (1,7,8),false,(117837/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[7, 517, 518, 37, 535, 3],⟨areaIndex (2,7,8),false,(117817/500000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 518],⟨areaIndex (2,5,9),true,(14401/20000)⟩⟩, .regular ⟨.polynomial 47,[449, 556, 11],⟨areaIndex (0,1,8),true,(373299/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 557, 14],⟨areaIndex (0,2,8),true,(66401/200000)⟩⟩, .regular ⟨.polynomial 52,[549, 13, 531],⟨areaIndex (1,3,7),true,(12467/40000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 541, 7],⟨areaIndex (2,3,4),true,(323881/1000000)⟩⟩, .regular ⟨.polynomial 81,[28, 541, 45],⟨areaIndex (2,3,5),true,(733399/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 18, 534],⟨areaIndex (2,3,7),true,(325617/1000000)⟩⟩, .regular ⟨.polynomial 56,[543, 19, 45],⟨areaIndex (2,5,8),true,(164891/500000)⟩⟩,
   .regular ⟨.polynomial 3,[576, 30, 573, 557, 520],⟨areaIndex (1,2,3),true,(5653/50000)⟩⟩, .regular ⟨.polynomial 83,[560, 29, 558, 41, 13],⟨areaIndex (1,2,4),true,(23039/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(23039/200000)⟩, ⟨areaIndex (1,2,3),true,(5653/50000)⟩, ⟨areaIndex (2,5,8),true,(164891/500000)⟩,
   ⟨areaIndex (2,3,7),true,(325617/1000000)⟩, ⟨areaIndex (2,3,5),true,(733399/1000000)⟩, ⟨areaIndex (2,3,4),true,(323881/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12467/40000)⟩, ⟨areaIndex (0,2,8),true,(66401/200000)⟩, ⟨areaIndex (0,1,8),true,(373299/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14401/20000)⟩, ⟨areaIndex (2,7,8),false,(117817/500000)⟩, ⟨areaIndex (1,7,8),false,(117837/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 60,[1, 27, 6, 32, 15],⟨areaIndex (1,3,9),true,(35573/200000)⟩⟩, .regular ⟨.polynomial 7,[577, 10, 36, 25, 520],⟨areaIndex (0,2,5),true,(2831/25000)⟩⟩,
   .regular ⟨.polynomial 84,[33, 30, 11, 544, 472],⟨areaIndex (4,5,9),true,(156083/1000000)⟩⟩, .regular ⟨.polynomial 79,[11, 541, 568, 559, 14],⟨areaIndex (0,3,8),true,(184007/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 533, 567, 6, 21],⟨areaIndex (0,5,8),true,(161271/1000000)⟩⟩, .regular ⟨.polynomial 62,[49, 533, 45, 543, 15],⟨areaIndex (3,8,9),true,(66833/500000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 1, 548, 13, 37, 2, 476],⟨areaIndex (0,4,8),true,(42079/250000)⟩⟩, .regular ⟨.polynomial 63,[31, 571, 553, 46, 568, 42, 529],⟨areaIndex (1,5,7),true,(8469/62500)⟩⟩,
   .regular ⟨.polynomial 16,[12, 572, 554, 45, 11, 43, 530],⟨areaIndex (3,5,7),true,(157939/500000)⟩⟩, .regular ⟨.polynomial 17,[40, 573, 555, 45, 51, 44, 531],⟨areaIndex (4,5,7),true,(40581/250000)⟩⟩,
   .regular ⟨.polynomial 64,[556, 573, 32, 45, 12, 574, 532],⟨areaIndex (5,7,8),true,(14593/125000)⟩⟩, .regular ⟨.polynomial 20,[37, 9, 575, 42, 47, 557, 527],⟨areaIndex (0,4,7),true,(122619/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(122619/1000000)⟩, ⟨areaIndex (5,7,8),true,(14593/125000)⟩, ⟨areaIndex (4,5,7),true,(40581/250000)⟩,
   ⟨areaIndex (3,5,7),true,(157939/500000)⟩, ⟨areaIndex (1,5,7),true,(8469/62500)⟩, ⟨areaIndex (0,4,8),true,(42079/250000)⟩,
   ⟨areaIndex (3,8,9),true,(66833/500000)⟩, ⟨areaIndex (0,5,8),true,(161271/1000000)⟩, ⟨areaIndex (0,3,8),true,(184007/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(156083/1000000)⟩, ⟨areaIndex (0,2,5),true,(2831/25000)⟩, ⟨areaIndex (1,3,9),true,(35573/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 21,[18, 21, 39, 36, 11, 558, 482],⟨areaIndex (1,7,9),true,(305187/1000000)⟩⟩, .regular ⟨.polynomial 76,[589, 34, 48, 574, 52, 559, 532],⟨areaIndex (0,2,7),true,(59503/500000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 8, 23, 570, 573, 57, 533],⟨areaIndex (2,3,8),true,(22551/200000)⟩⟩, .regular ⟨.polynomial 23,[561, 9, 40, 0, 24, 553, 29],⟨areaIndex (3,5,8),true,(253689/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[16, 41, 571, 25, 577, 13, 535],⟨areaIndex (2,4,7),true,(62151/500000)⟩⟩, .regular ⟨.polynomial 77,[22, 546, 559, 57, 48, 11, 487],⟨areaIndex (4,8,9),true,(56057/500000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 546, 564, 12, 21, 547, 37],⟨areaIndex (2,8,9),true,(56773/250000)⟩⟩, .regular ⟨.polynomial 28,[477, 583, 6],⟨areaIndex (0,1,9),true,(552811/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 585, 42],⟨areaIndex (0,2,8),true,(166103/500000)⟩⟩, .regular ⟨.polynomial 32,[17, 584, 15],⟨areaIndex (0,3,9),true,(410673/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[15, 585, 4],⟨areaIndex (0,4,9),true,(37343/100000)⟩⟩, .regular ⟨.polynomial 33,[18, 586, 552],⟨areaIndex (0,5,9),true,(347271/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(347271/1000000)⟩, ⟨areaIndex (0,4,9),true,(37343/100000)⟩, ⟨areaIndex (0,3,9),true,(410673/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(166103/500000)⟩, ⟨areaIndex (0,1,9),true,(552811/1000000)⟩, ⟨areaIndex (2,8,9),true,(56773/250000)⟩,
   ⟨areaIndex (4,8,9),true,(56057/500000)⟩, ⟨areaIndex (2,4,7),true,(62151/500000)⟩, ⟨areaIndex (3,5,8),true,(253689/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(22551/200000)⟩, ⟨areaIndex (0,2,7),true,(59503/500000)⟩, ⟨areaIndex (1,7,9),true,(305187/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 37,[9, 571, 37],⟨areaIndex (2,3,4),true,(324219/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 47, 563],⟨areaIndex (2,3,7),true,(65191/200000)⟩⟩,
   .regular ⟨.polynomial 80,[41, 47, 53],⟨areaIndex (2,3,9),true,(152709/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 573, 17],⟨areaIndex (2,4,5),true,(189813/500000)⟩⟩,
   .regular ⟨.polynomial 69,[574, 50, 17],⟨areaIndex (2,5,8),true,(41243/125000)⟩⟩, .regular ⟨.polynomial 88,[20, 56, 47],⟨areaIndex (3,5,9),true,(200817/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[568, 24, 558],⟨areaIndex (3,7,9),true,(159833/500000)⟩⟩, .regular ⟨.polynomial 78,[565, 13, 559],⟨areaIndex (4,7,9),true,(149057/500000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 561, 560],⟨areaIndex (5,7,9),true,(37843/125000)⟩⟩, .regular ⟨.polynomial 89,[34],⟨areaIndex (1,2,5),true,(5653/50000)⟩⟩,
   .regular ⟨.polynomial 45,[6],⟨areaIndex (2,3,4),false,(310187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[561, 590, 23, 493, 14, 47, 582],⟨areaIndex (2,7,8),true,(6013/50000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(6013/50000)⟩, ⟨areaIndex (2,3,4),false,(310187/500000)⟩, ⟨areaIndex (1,2,5),true,(5653/50000)⟩,
   ⟨areaIndex (5,7,9),true,(37843/125000)⟩, ⟨areaIndex (4,7,9),true,(149057/500000)⟩, ⟨areaIndex (3,7,9),true,(159833/500000)⟩,
   ⟨areaIndex (3,5,9),true,(200817/1000000)⟩, ⟨areaIndex (2,5,8),true,(41243/125000)⟩, ⟨areaIndex (2,4,5),true,(189813/500000)⟩,
   ⟨areaIndex (2,3,9),true,(152709/1000000)⟩, ⟨areaIndex (2,3,7),true,(65191/200000)⟩, ⟨areaIndex (2,3,4),true,(324219/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[556, 27, 28, 42, 595, 9, 45],⟨areaIndex (2,7,9),true,(149721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 50, 584, 22, 598, 43, 592],⟨areaIndex (1,7,8),true,(125781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[508, 29, 584, 12, 508],⟨areaIndex (3,5,7),false,(97609/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[509, 30, 585, 13, 555, 9],⟨areaIndex (5,7,9),false,(433033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[55, 578, 4, 25, 557, 54],⟨areaIndex (2,8,9),false,(381357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,9, true⟩,[557, 8, 4, 587, 600, 560],⟨areaIndex (1,7,9),false,(46317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[558, 9, 5, 588, 512, 15],⟨areaIndex (2,3,7),false,(464381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[559, 10, 6, 589, 559],⟨areaIndex (2,7,9),false,(447287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[560, 573, 25, 15, 19, 586, 584],⟨areaIndex (3,4,8),true,(118507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, false⟩,[5, 573, 574, 34, 37, 3],⟨areaIndex (1,7,8),false,(58781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[6, 574, 575, 35, 592, 2],⟨areaIndex (2,7,8),false,(29399/125000)⟩⟩, .regular ⟨.polynomial 0,[11, 575],⟨areaIndex (2,5,9),true,(72011/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(72011/100000)⟩, ⟨areaIndex (2,7,8),false,(29399/125000)⟩, ⟨areaIndex (1,7,8),false,(58781/250000)⟩,
   ⟨areaIndex (3,4,8),true,(118507/1000000)⟩, ⟨areaIndex (2,7,9),false,(447287/1000000)⟩, ⟨areaIndex (2,3,7),false,(464381/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(46317/100000)⟩, ⟨areaIndex (2,8,9),false,(381357/1000000)⟩, ⟨areaIndex (5,7,9),false,(433033/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(97609/200000)⟩, ⟨areaIndex (1,7,8),true,(125781/1000000)⟩, ⟨areaIndex (2,7,9),true,(149721/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 47,[506, 613, 10],⟨areaIndex (0,1,8),true,(74681/200000)⟩⟩, .regular ⟨.polynomial 49,[35, 614, 13],⟨areaIndex (0,2,8),true,(166133/500000)⟩⟩,
   .regular ⟨.polynomial 52,[606, 12, 588],⟨areaIndex (1,3,7),true,(311781/1000000)⟩⟩, .regular ⟨.polynomial 53,[36, 598, 6],⟨areaIndex (2,3,4),true,(162131/500000)⟩⟩,
   .regular ⟨.polynomial 81,[26, 598, 43],⟨areaIndex (2,3,5),true,(734833/1000000)⟩⟩, .regular ⟨.polynomial 54,[38, 17, 591],⟨areaIndex (2,3,7),true,(65203/200000)⟩⟩,
   .regular ⟨.polynomial 56,[600, 18, 43],⟨areaIndex (2,5,8),true,(82501/250000)⟩⟩, .regular ⟨.polynomial 3,[633, 28, 630, 614, 577],⟨areaIndex (1,2,3),true,(113463/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 25, 5, 29, 13],⟨areaIndex (1,3,9),true,(180631/1000000)⟩⟩, .regular ⟨.polynomial 7,[633, 9, 33, 23, 576],⟨areaIndex (0,2,5),true,(56753/500000)⟩⟩,
   .regular ⟨.polynomial 74,[516, 596, 623, 7, 12],⟨areaIndex (0,3,7),true,(184479/1000000)⟩⟩, .regular ⟨.polynomial 79,[10, 597, 624, 615, 13],⟨areaIndex (0,3,8),true,(184479/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(184479/1000000)⟩, ⟨areaIndex (0,3,7),true,(184479/1000000)⟩, ⟨areaIndex (0,2,5),true,(56753/500000)⟩,
   ⟨areaIndex (1,3,9),true,(180631/1000000)⟩, ⟨areaIndex (1,2,3),true,(113463/1000000)⟩, ⟨areaIndex (2,5,8),true,(82501/250000)⟩,
   ⟨areaIndex (2,3,7),true,(65203/200000)⟩, ⟨areaIndex (2,3,5),true,(734833/1000000)⟩, ⟨areaIndex (2,3,4),true,(162131/500000)⟩,
   ⟨areaIndex (1,3,7),true,(311781/1000000)⟩, ⟨areaIndex (0,2,8),true,(166133/500000)⟩, ⟨areaIndex (0,1,8),true,(74681/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 12,[10, 589, 623, 5, 19],⟨areaIndex (0,5,8),true,(32301/200000)⟩⟩, .regular ⟨.polynomial 62,[46, 589, 42, 599, 14],⟨areaIndex (3,8,9),true,(67191/500000)⟩⟩,
   .regular ⟨.polynomial 63,[28, 626, 608, 42, 623, 38, 584],⟨areaIndex (1,5,7),true,(67883/500000)⟩⟩, .regular ⟨.polynomial 16,[10, 627, 609, 41, 9, 39, 585],⟨areaIndex (3,5,7),true,(316639/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[36, 628, 610, 41, 47, 40, 586],⟨areaIndex (4,5,7),true,(163113/1000000)⟩⟩, .regular ⟨.polynomial 64,[611, 628, 29, 41, 10, 629, 587],⟨areaIndex (5,7,8),true,(116861/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 8, 630, 38, 43, 612, 582],⟨areaIndex (0,4,7),true,(30803/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 19, 36, 33, 10, 613, 537],⟨areaIndex (1,7,9),true,(61181/200000)⟩⟩,
   .regular ⟨.polynomial 76,[644, 31, 44, 629, 48, 614, 587],⟨areaIndex (0,2,7),true,(59597/500000)⟩⟩, .regular ⟨.polynomial 22,[35, 7, 21, 625, 628, 53, 588],⟨areaIndex (2,3,8),true,(56499/500000)⟩⟩,
   .regular ⟨.polynomial 77,[18, 599, 612, 51, 42, 8, 540],⟨areaIndex (4,8,9),true,(112779/1000000)⟩⟩, .regular ⟨.polynomial 67,[18, 599, 617, 9, 17, 600, 32],⟨areaIndex (2,8,9),true,(113879/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(113879/500000)⟩, ⟨areaIndex (4,8,9),true,(112779/1000000)⟩, ⟨areaIndex (2,3,8),true,(56499/500000)⟩,
   ⟨areaIndex (0,2,7),true,(59597/500000)⟩, ⟨areaIndex (1,7,9),true,(61181/200000)⟩, ⟨areaIndex (0,4,7),true,(30803/250000)⟩,
   ⟨areaIndex (5,7,8),true,(116861/1000000)⟩, ⟨areaIndex (4,5,7),true,(163113/1000000)⟩, ⟨areaIndex (3,5,7),true,(316639/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(67883/500000)⟩, ⟨areaIndex (3,8,9),true,(67191/500000)⟩, ⟨areaIndex (0,5,8),true,(32301/200000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 68,[530, 5, 627],⟨areaIndex (0,1,4),true,(92709/250000)⟩⟩, .regular ⟨.polynomial 28,[531, 637, 5],⟨areaIndex (0,1,9),true,(553529/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 638, 37],⟨areaIndex (0,2,9),true,(127909/250000)⟩⟩, .regular ⟨.polynomial 32,[15, 638, 13],⟨areaIndex (0,3,9),true,(411861/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 639, 605],⟨areaIndex (0,5,9),true,(69501/200000)⟩⟩, .regular ⟨.polynomial 35,[632, 14, 12],⟨areaIndex (1,4,5),true,(391879/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[15, 10, 45],⟨areaIndex (1,5,9),true,(148883/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 626, 34],⟨areaIndex (2,3,4),true,(64901/200000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 44, 618],⟨areaIndex (2,3,7),true,(163129/500000)⟩⟩, .regular ⟨.polynomial 80,[38, 44, 50],⟨areaIndex (2,3,9),true,(154727/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[629, 10, 11],⟨areaIndex (2,4,9),true,(433537/1000000)⟩⟩, .regular ⟨.polynomial 88,[19, 52, 43],⟨areaIndex (3,5,9),true,(25409/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(25409/125000)⟩, ⟨areaIndex (2,4,9),true,(433537/1000000)⟩, ⟨areaIndex (2,3,9),true,(154727/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(163129/500000)⟩, ⟨areaIndex (2,3,4),true,(64901/200000)⟩, ⟨areaIndex (1,5,9),true,(148883/200000)⟩,
   ⟨areaIndex (1,4,5),true,(391879/1000000)⟩, ⟨areaIndex (0,5,9),true,(69501/200000)⟩, ⟨areaIndex (0,3,9),true,(411861/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(127909/250000)⟩, ⟨areaIndex (0,1,9),true,(553529/1000000)⟩, ⟨areaIndex (0,1,4),true,(92709/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 70,[622, 22, 612],⟨areaIndex (3,7,9),true,(160191/500000)⟩⟩, .regular ⟨.polynomial 89,[29],⟨areaIndex (1,2,5),true,(113463/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6],⟨areaIndex (2,4,5),false,(135099/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[607, 23, 24, 36, 646, 5, 39],⟨areaIndex (2,7,9),true,(149911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[558, 24, 634, 7, 604, 4],⟨areaIndex (5,7,9),false,(173/400)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[0, 617, 618, 23, 3, 650, 648],⟨areaIndex (1,2,8),true,(487/5000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(487/5000)⟩, ⟨areaIndex (5,7,9),false,(173/400)⟩, ⟨areaIndex (2,7,9),true,(149911/500000)⟩,
   ⟨areaIndex (2,4,5),false,(135099/200000)⟩, ⟨areaIndex (1,2,5),true,(113463/1000000)⟩, ⟨areaIndex (3,7,9),true,(160191/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,4),true,(92709/250000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (0,1,8),true,(74681/200000)⟩,
   ⟨areaIndex (0,1,9),true,(553529/1000000)⟩, ⟨areaIndex (0,2,9),true,(127909/250000)⟩, ⟨areaIndex (0,3,7),true,(184479/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(184479/1000000)⟩, ⟨areaIndex (0,3,9),true,(411861/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(69501/200000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(487/5000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(311781/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(391879/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(67883/500000)⟩,
   ⟨areaIndex (1,5,9),true,(148883/200000)⟩, ⟨areaIndex (1,7,9),true,(61181/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(56499/500000)⟩, ⟨areaIndex (2,3,9),true,(154727/1000000)⟩, ⟨areaIndex (2,4,5),false,(135099/200000)⟩,
   ⟨areaIndex (2,4,9),true,(433537/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(72011/100000)⟩,
   ⟨areaIndex (2,7,9),true,(149911/500000)⟩, ⟨areaIndex (2,8,9),true,(113879/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(160191/500000)⟩, ⟨areaIndex (3,8,9),true,(67191/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmpppStage0
