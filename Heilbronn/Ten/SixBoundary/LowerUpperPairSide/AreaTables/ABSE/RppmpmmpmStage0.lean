module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmmpmStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164010139/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (1,5,9),false,(233978313841/250000000000)⟩,
   ⟨areaIndex (1,4,9),false,(424061/500000)⟩, ⟨areaIndex (1,3,9),false,(330512719339/500000000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(424061/500000)⟩, ⟨areaIndex (0,4,9),false,(420683642713/500000000000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(301919718937/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(401097050117/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(75939/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (164010139/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (233978313841/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424061/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (330512719339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (424061/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (420683642713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (301919718937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (401097050117/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (75939/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 0 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 1 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 9 1 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 8 1 4 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 5 0 2 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 1 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,4)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,1,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 9 1 3 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 4 0 3 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 0 1 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 8 9 0 1 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,3,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,3,4,5)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,5,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((1),[(4,5,9),(4,7,9)]), ((-1023/1000),[(4,5,9)]), ((1023/1000),[(4,5,7)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .fan (1,2,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,5,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,3,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,5,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (3,5,9) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 9 2 3 7 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 7 9 0 1 4 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,4,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,5,7,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (3,4,7,9)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (1,5,8) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 1 3 0 5 7 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 3 8 1 2 4 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 4 7 0 1 3 5

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 5 9 1 3 7 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,2,4,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,4,7,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (1,5,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (0,3,9) 8

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (0,4,9) 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .fan (1,3,5) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (2,4,9) 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 0 9 1 3 4 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 3 8 1 2 4 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (1,3,5,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨9,2,4,5,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 0 8 1 3 5 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 3 4 1 5 8 9

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (0,1,3,7)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (1,3,7,9)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (2,4,8,9)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (0,1,8) 7

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 3 7 0 1 4 5

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 5 8 1 3 4 7

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (1,4,7,9)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .fan (3,7,9) 8

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨8,0,1,5,9⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨9,1,4,5,8⟩

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .six 0 3 5 7 8 9

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .six 0 4 5 7 8 9

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .six 0 7 4 5 8 9

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .six 0 8 1 3 4 7

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 1 5 0 3 7 8

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .six 3 7 0 1 8 9

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .six 3 7 0 4 5 9

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .six 3 8 0 1 4 7

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .six 3 8 0 4 7 9

def clause137 : Clause := [(relation137.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 21],⟨areaIndex (4,7,8),false,(15517/62500)⟩⟩, .regular ⟨.polynomial 1,[4, 14],⟨areaIndex (1,7,8),false,(15517/62500)⟩⟩,
   .regular ⟨.polynomial 2,[8, 44, 40],⟨areaIndex (3,4,7),false,(238061/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 41, 20],⟨areaIndex (1,7,9),false,(238061/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 41, 20],⟨areaIndex (1,8,9),false,(238061/500000)⟩⟩, .regular ⟨.polynomial 5,[61, 44, 60, 49, 10],⟨areaIndex (0,1,4),true,(8619/50000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 44, 0, 48, 12],⟨areaIndex (0,1,7),true,(66403/500000)⟩⟩, .regular ⟨.polynomial 7,[50, 45, 49, 46, 13],⟨areaIndex (1,5,7),true,(63031/500000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 44, 48, 46, 14],⟨areaIndex (1,7,9),true,(238497/1000000)⟩⟩, .regular ⟨.polynomial 9,[65, 32, 62, 53, 14],⟨areaIndex (0,3,4),true,(130933/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 27, 48, 32, 13],⟨areaIndex (3,4,7),true,(238497/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 39, 49, 43, 8],⟨areaIndex (1,2,7),true,(108993/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(108993/1000000)⟩, ⟨areaIndex (3,4,7),true,(238497/1000000)⟩, ⟨areaIndex (0,3,4),true,(130933/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(238497/1000000)⟩, ⟨areaIndex (1,5,7),true,(63031/500000)⟩, ⟨areaIndex (0,1,7),true,(66403/500000)⟩,
   ⟨areaIndex (0,1,4),true,(8619/50000)⟩, ⟨areaIndex (1,8,9),false,(238061/500000)⟩, ⟨areaIndex (1,7,9),false,(238061/500000)⟩,
   ⟨areaIndex (3,4,7),false,(238061/500000)⟩, ⟨areaIndex (1,7,8),false,(15517/62500)⟩, ⟨areaIndex (4,7,8),false,(15517/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 27, 47, 33, 10],⟨areaIndex (3,5,8),true,(139347/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 27, 48, 29, 8],⟨areaIndex (4,5,8),true,(108993/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 8, 61, 58, 66, 52, 17],⟨areaIndex (0,3,7),true,(163399/1000000)⟩⟩, .regular ⟨.polynomial 15,[71, 40, 68, 3, 70, 47, 20],⟨areaIndex (0,2,7),true,(102067/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 61, 54, 46, 58, 42, 22],⟨areaIndex (2,7,9),true,(12813/100000)⟩⟩, .regular ⟨.polynomial 17,[55, 36, 34, 58, 53, 38, 13],⟨areaIndex (3,4,8),true,(208219/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 36, 1, 69, 65, 47, 28],⟨areaIndex (4,5,7),true,(9559/100000)⟩⟩, .regular ⟨.polynomial 19,[63, 67, 9, 53, 13, 40, 31],⟨areaIndex (4,7,8),true,(5267/50000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 33, 58, 39, 62, 36, 17],⟨areaIndex (1,8,9),true,(208219/1000000)⟩⟩, .regular ⟨.polynomial 21,[33, 30, 65],⟨areaIndex (0,1,4),false,(395159/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 69, 5],⟨areaIndex (0,2,9),true,(323197/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 61, 51],⟨areaIndex (1,2,4),true,(294993/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(294993/1000000)⟩, ⟨areaIndex (0,2,9),true,(323197/1000000)⟩, ⟨areaIndex (0,1,4),false,(395159/500000)⟩,
   ⟨areaIndex (1,8,9),true,(208219/1000000)⟩, ⟨areaIndex (4,7,8),true,(5267/50000)⟩, ⟨areaIndex (4,5,7),true,(9559/100000)⟩,
   ⟨areaIndex (3,4,8),true,(208219/1000000)⟩, ⟨areaIndex (2,7,9),true,(12813/100000)⟩, ⟨areaIndex (0,2,7),true,(102067/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(163399/1000000)⟩, ⟨areaIndex (4,5,8),true,(108993/1000000)⟩, ⟨areaIndex (3,5,8),true,(139347/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[30, 62, 13],⟨areaIndex (1,3,7),false,(4133/8000)⟩⟩, .regular ⟨.polynomial 25,[31, 66, 7],⟨areaIndex (1,4,8),false,(546903/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 60, 41],⟨areaIndex (1,5,8),true,(156031/500000)⟩⟩, .regular ⟨.polynomial 27,[58, 54, 9],⟨areaIndex (2,3,4),true,(394219/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 53, 9],⟨areaIndex (2,4,5),true,(28159/100000)⟩⟩, .regular ⟨.polynomial 29,[16, 48, 43],⟨areaIndex (3,5,9),true,(325347/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 46, 44],⟨areaIndex (4,5,9),true,(294993/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 47, 44],⟨areaIndex (4,7,9),true,(14567/50000)⟩⟩,
   .support 32 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [52, 7] ⟨areaIndex (1,3,9),true,(69051/500000)⟩, .regular ⟨.polynomial 33,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (2,4,5),false,(605781/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(605781/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,3,9),true,(69051/500000)⟩, ⟨areaIndex (4,7,9),true,(14567/50000)⟩, ⟨areaIndex (4,5,9),true,(294993/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(325347/1000000)⟩, ⟨areaIndex (2,4,5),true,(28159/100000)⟩, ⟨areaIndex (2,3,4),true,(394219/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(156031/500000)⟩, ⟨areaIndex (1,4,8),false,(546903/1000000)⟩, ⟨areaIndex (1,3,7),false,(4133/8000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[48, 78, 21, 29, 13, 81, 66],⟨areaIndex (2,7,9),true,(165943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[48, 28, 84, 30, 86, 10, 51],⟨areaIndex (5,7,8),true,(29599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[48, 1, 85, 22, 91, 71, 8],⟨areaIndex (3,5,7),true,(51927/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[49, 2, 86, 23, 90, 10, 8],⟨areaIndex (4,5,7),true,(147979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[46, 29, 78, 82, 7, 76],⟨areaIndex (1,7,9),true,(243443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[47, 30, 79, 83, 44, 63],⟨areaIndex (4,7,9),false,(18637/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[17, 63, 76, 83, 98, 27],⟨areaIndex (0,3,8),true,(19293/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[18, 64, 77, 84, 86, 4],⟨areaIndex (3,5,8),true,(2029/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[47, 12, 3, 82, 50, 11],⟨areaIndex (1,3,7),false,(448639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[48, 13, 4, 83, 48],⟨areaIndex (1,7,9),false,(231891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, false⟩,[49, 14, 5, 84, 50, 47],⟨areaIndex (3,7,9),false,(606573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 8, 72, 79, 104, 103, 102],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (3,7,9),false,(606573/1000000)⟩, ⟨areaIndex (1,7,9),false,(231891/500000)⟩,
   ⟨areaIndex (1,3,7),false,(448639/1000000)⟩, ⟨areaIndex (3,5,8),true,(2029/12500)⟩, ⟨areaIndex (0,3,8),true,(19293/125000)⟩,
   ⟨areaIndex (4,7,9),false,(18637/40000)⟩, ⟨areaIndex (1,7,9),true,(243443/1000000)⟩, ⟨areaIndex (4,5,7),true,(147979/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(51927/250000)⟩, ⟨areaIndex (5,7,8),true,(29599/250000)⟩, ⟨areaIndex (2,7,9),true,(165943/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[48, 62, 67, 4, 33, 98, 95],⟨areaIndex (0,7,8),true,(100983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,4,5, false⟩,[2, 62, 68, 70, 72, 9, 18],⟨areaIndex (4,5,8),true,(132399/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 71],⟨areaIndex (0,1,3),true,(700833/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 72],⟨areaIndex (0,2,3),true,(700833/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[73, 32],⟨areaIndex (1,3,4),true,(70519/100000)⟩⟩, .regular ⟨.polynomial 37,[74, 15],⟨areaIndex (1,3,5),true,(359123/500000)⟩⟩,
   .regular ⟨.polynomial 38,[75, 16],⟨areaIndex (2,3,5),true,(359123/500000)⟩⟩, .regular ⟨.polynomial 39,[67, 7, 97],⟨areaIndex (0,3,7),false,(89371/200000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 103, 15],⟨areaIndex (0,1,9),true,(491067/1000000)⟩⟩, .regular ⟨.polynomial 41,[85, 82, 17],⟨areaIndex (2,4,5),true,(333979/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[83, 82, 20],⟨areaIndex (2,5,8),true,(76099/250000)⟩⟩, .regular ⟨.polynomial 43,[9, 75, 73],⟨areaIndex (4,5,9),true,(318399/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(318399/1000000)⟩, ⟨areaIndex (2,5,8),true,(76099/250000)⟩, ⟨areaIndex (2,4,5),true,(333979/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(491067/1000000)⟩, ⟨areaIndex (0,3,7),false,(89371/200000)⟩, ⟨areaIndex (2,3,5),true,(359123/500000)⟩,
   ⟨areaIndex (1,3,5),true,(359123/500000)⟩, ⟨areaIndex (1,3,4),true,(70519/100000)⟩, ⟨areaIndex (0,2,3),true,(700833/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(700833/1000000)⟩, ⟨areaIndex (4,5,8),true,(132399/1000000)⟩, ⟨areaIndex (0,7,8),true,(100983/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[9, 111, 115, 50, 38],⟨areaIndex (0,3,5),true,(97877/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 100, 116, 8, 66],⟨areaIndex (0,1,4),true,(21811/125000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 29, 107, 9, 65],⟨areaIndex (1,2,3),true,(125361/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 101, 105, 102, 69],⟨areaIndex (1,5,7),true,(1609/12500)⟩⟩,
   .regular ⟨.polynomial 46,[12, 105, 21, 1, 76],⟨areaIndex (2,3,8),true,(12/125)⟩⟩, .regular ⟨.polynomial 9,[14, 88, 4, 12, 70],⟨areaIndex (0,3,4),true,(68061/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 87, 51, 107, 21],⟨areaIndex (0,3,8),true,(179149/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 88, 108, 28, 22],⟨areaIndex (3,5,8),true,(23993/125000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 36, 106, 90, 71],⟨areaIndex (3,4,7),true,(126219/500000)⟩⟩, .regular ⟨.polynomial 49,[123, 92, 120, 14, 33],⟨areaIndex (0,3,5),true,(124543/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[111, 83, 49, 91, 68],⟨areaIndex (3,8,9),true,(112833/1000000)⟩⟩, .regular ⟨.polynomial 51,[113, 117, 92, 14, 112, 118, 79],⟨areaIndex (1,7,8),true,(102983/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(102983/1000000)⟩, ⟨areaIndex (3,8,9),true,(112833/1000000)⟩, ⟨areaIndex (0,3,5),true,(124543/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(126219/500000)⟩, ⟨areaIndex (3,5,8),true,(23993/125000)⟩, ⟨areaIndex (0,3,8),true,(179149/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(68061/500000)⟩, ⟨areaIndex (2,3,8),true,(12/125)⟩, ⟨areaIndex (1,5,7),true,(1609/12500)⟩,
   ⟨areaIndex (1,2,3),true,(125361/1000000)⟩, ⟨areaIndex (0,1,4),true,(21811/125000)⟩, ⟨areaIndex (0,3,5),true,(97877/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[93, 10, 23, 19, 5, 110, 46],⟨areaIndex (0,3,7),true,(38069/200000)⟩⟩, .regular ⟨.polynomial 17,[111, 2, 41, 114, 109, 94, 27],⟨areaIndex (3,4,8),true,(220211/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 25, 8, 2, 12, 95, 86],⟨areaIndex (4,7,8),true,(11523/100000)⟩⟩, .regular ⟨.polynomial 53,[21, 122, 5, 34, 130, 95, 87],⟨areaIndex (5,7,9),true,(17471/125000)⟩⟩,
   .regular ⟨.polynomial 54,[25, 90, 6, 55, 131, 5, 81],⟨areaIndex (0,8,9),true,(51529/500000)⟩⟩, .regular ⟨.polynomial 55,[89, 10, 118],⟨areaIndex (0,1,8),false,(60833/100000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 29, 6],⟨areaIndex (0,1,8),true,(35859/100000)⟩⟩, .regular ⟨.polynomial 57,[26, 84, 44],⟨areaIndex (1,4,5),false,(293343/500000)⟩⟩,
   .regular ⟨.polynomial 25,[86, 121, 6],⟨areaIndex (1,4,8),false,(534911/1000000)⟩⟩, .regular ⟨.polynomial 58,[122, 9, 102],⟨areaIndex (1,3,7),true,(288983/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[120, 10, 7],⟨areaIndex (1,4,8),true,(311213/1000000)⟩⟩, .regular ⟨.polynomial 26,[19, 11, 45],⟨areaIndex (1,5,8),true,(350099/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(350099/1000000)⟩, ⟨areaIndex (1,4,8),true,(311213/1000000)⟩, ⟨areaIndex (1,3,7),true,(288983/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(534911/1000000)⟩, ⟨areaIndex (1,4,5),false,(293343/500000)⟩, ⟨areaIndex (0,1,8),true,(35859/100000)⟩,
   ⟨areaIndex (0,1,8),false,(60833/100000)⟩, ⟨areaIndex (0,8,9),true,(51529/500000)⟩, ⟨areaIndex (5,7,9),true,(17471/125000)⟩,
   ⟨areaIndex (4,7,8),true,(11523/100000)⟩, ⟨areaIndex (3,4,8),true,(220211/1000000)⟩, ⟨areaIndex (0,3,7),true,(38069/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[19, 108, 105],⟨areaIndex (2,3,7),true,(141/500)⟩⟩, .regular ⟨.polynomial 61,[110, 48, 9],⟨areaIndex (2,5,9),true,(398711/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 15, 100],⟨areaIndex (3,5,9),true,(397777/1000000)⟩⟩, .regular ⟨.polynomial 62,[108, 16, 100],⟨areaIndex (3,7,9),true,(298833/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 104, 101],⟨areaIndex (4,7,9),true,(30123/100000)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [20, 33] ⟨areaIndex (0,3,4),true,(14217/100000)⟩,
   .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [30, 48] ⟨areaIndex (4,5,7),true,(21673/125000)⟩, .support 32 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [3, 46] ⟨areaIndex (1,3,9),true,(167779/1000000)⟩,
   .regular ⟨.polynomial 33,[37],⟨areaIndex (3,4,5),false,(140877/500000)⟩⟩, .regular ⟨.polynomial 34,[35],⟨areaIndex (2,3,4),false,(666021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[106, 135, 27, 15, 42, 31],⟨areaIndex (2,3,8),true,(24883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[17, 23, 46, 47, 5, 42, 21],⟨areaIndex (3,4,7),true,(255467/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(255467/1000000)⟩, ⟨areaIndex (2,3,8),true,(24883/250000)⟩, ⟨areaIndex (2,3,4),false,(666021/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(140877/500000)⟩, ⟨areaIndex (1,3,9),true,(167779/1000000)⟩, ⟨areaIndex (4,5,7),true,(21673/125000)⟩,
   ⟨areaIndex (0,3,4),true,(14217/100000)⟩, ⟨areaIndex (4,7,9),true,(30123/100000)⟩, ⟨areaIndex (3,7,9),true,(298833/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(397777/1000000)⟩, ⟨areaIndex (2,5,9),true,(398711/1000000)⟩, ⟨areaIndex (2,3,7),true,(141/500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[107, 55, 143, 48, 26, 42, 9],⟨areaIndex (3,5,7),true,(123019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[108, 56, 144, 49, 146, 13, 111],⟨areaIndex (5,7,8),true,(61403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[104, 2, 136, 16, 153, 28, 149],⟨areaIndex (0,5,7),true,(48229/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[105, 3, 137, 17, 36, 75],⟨areaIndex (1,2,7),true,(5713/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[106, 4, 138, 18, 46, 139],⟨areaIndex (1,5,7),true,(32627/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[107, 5, 139, 19, 9, 137],⟨areaIndex (1,7,9),true,(127433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[108, 6, 140, 20, 108],⟨areaIndex (3,4,7),false,(466139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[109, 7, 141, 21, 106, 125],⟨areaIndex (4,7,9),false,(227971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,5,9, false⟩,[110, 8, 142, 22, 106, 17, 44],⟨areaIndex (5,7,9),false,(90571/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[111, 31, 22, 146, 160, 35, 156],⟨areaIndex (0,5,8),true,(52287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[111, 9, 5, 24, 151, 136, 20],⟨areaIndex (2,7,9),true,(182611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[62, 128, 35, 148, 56, 34],⟨areaIndex (0,3,8),true,(36947/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(36947/200000)⟩, ⟨areaIndex (2,7,9),true,(182611/1000000)⟩, ⟨areaIndex (0,5,8),true,(52287/500000)⟩,
   ⟨areaIndex (5,7,9),false,(90571/250000)⟩, ⟨areaIndex (4,7,9),false,(227971/500000)⟩, ⟨areaIndex (3,4,7),false,(466139/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(127433/500000)⟩, ⟨areaIndex (1,5,7),true,(32627/250000)⟩, ⟨areaIndex (1,2,7),true,(5713/50000)⟩,
   ⟨areaIndex (0,5,7),true,(48229/500000)⟩, ⟨areaIndex (5,7,8),true,(61403/500000)⟩, ⟨areaIndex (3,5,7),true,(123019/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[63, 129, 36, 149, 54, 11],⟨areaIndex (3,5,8),true,(199889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[112, 20, 7, 147, 115, 17],⟨areaIndex (1,3,7),false,(87099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[113, 21, 8, 148, 113],⟨areaIndex (1,7,9),false,(113473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[77, 14, 136, 26, 168, 60, 166],⟨areaIndex (0,1,7),true,(38831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[78, 15, 137, 27, 78],⟨areaIndex (2,3,7),false,(283981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[79, 4, 54, 18, 19, 20],⟨areaIndex (3,4,8),false,(400331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 135, 138, 19, 56, 137, 23],⟨areaIndex (4,5,8),true,(29309/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[115, 129, 44, 6, 42, 16, 162],⟨areaIndex (0,7,8),true,(20903/200000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 137],⟨areaIndex (0,1,3),true,(140873/200000)⟩⟩, .regular ⟨.polynomial 36,[1, 138],⟨areaIndex (0,2,3),true,(140873/200000)⟩⟩,
   .regular ⟨.polynomial 0,[139, 43],⟨areaIndex (1,3,4),true,(17877/25000)⟩⟩, .regular ⟨.polynomial 37,[140, 21],⟨areaIndex (1,3,5),true,(22583/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(22583/31250)⟩, ⟨areaIndex (1,3,4),true,(17877/25000)⟩, ⟨areaIndex (0,2,3),true,(140873/200000)⟩,
   ⟨areaIndex (0,1,3),true,(140873/200000)⟩, ⟨areaIndex (0,7,8),true,(20903/200000)⟩, ⟨areaIndex (4,5,8),true,(29309/200000)⟩,
   ⟨areaIndex (3,4,8),false,(400331/1000000)⟩, ⟨areaIndex (2,3,7),false,(283981/500000)⟩, ⟨areaIndex (0,1,7),true,(38831/250000)⟩,
   ⟨areaIndex (1,7,9),false,(113473/250000)⟩, ⟨areaIndex (1,3,7),false,(87099/200000)⟩, ⟨areaIndex (3,5,8),true,(199889/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 1,[48, 133],⟨areaIndex (1,4,9),true,(702833/1000000)⟩⟩, .regular ⟨.polynomial 38,[142, 23],⟨areaIndex (2,3,5),true,(22583/31250)⟩⟩,
   .regular ⟨.polynomial 40,[10, 169, 20],⟨areaIndex (0,1,9),true,(50319/100000)⟩⟩, .regular ⟨.polynomial 65,[23, 161, 151],⟨areaIndex (1,2,4),true,(15013/50000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 22, 48],⟨areaIndex (1,5,9),true,(262571/500000)⟩⟩, .regular ⟨.polynomial 67,[30, 149, 146],⟨areaIndex (2,3,7),true,(71383/250000)⟩⟩,
   .regular ⟨.polynomial 41,[154, 151, 35],⟨areaIndex (2,4,5),true,(44923/125000)⟩⟩, .regular ⟨.polynomial 68,[152, 20, 51],⟨areaIndex (2,5,9),true,(415379/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[19, 57, 142],⟨areaIndex (3,5,9),true,(202861/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 145, 143],⟨areaIndex (4,5,9),true,(66509/200000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 169, 185, 11, 135],⟨areaIndex (0,1,4),true,(35193/200000)⟩⟩, .regular ⟨.polynomial 70,[68, 169, 7, 49, 137],⟨areaIndex (1,2,7),true,(58027/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(58027/500000)⟩, ⟨areaIndex (0,1,4),true,(35193/200000)⟩, ⟨areaIndex (4,5,9),true,(66509/200000)⟩,
   ⟨areaIndex (3,5,9),true,(202861/500000)⟩, ⟨areaIndex (2,5,9),true,(415379/1000000)⟩, ⟨areaIndex (2,4,5),true,(44923/125000)⟩,
   ⟨areaIndex (2,3,7),true,(71383/250000)⟩, ⟨areaIndex (1,5,9),true,(262571/500000)⟩, ⟨areaIndex (1,2,4),true,(15013/50000)⟩,
   ⟨areaIndex (0,1,9),true,(50319/100000)⟩, ⟨areaIndex (2,3,5),true,(22583/31250)⟩, ⟨areaIndex (1,4,9),true,(702833/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[8, 40, 177, 13, 135],⟨areaIndex (1,2,3),true,(13781/100000)⟩⟩, .regular ⟨.polynomial 46,[15, 174, 25, 0, 145],⟨areaIndex (2,3,8),true,(6457/62500)⟩⟩,
   .regular ⟨.polynomial 9,[17, 157, 64, 15, 139],⟨areaIndex (0,3,4),true,(78389/500000)⟩⟩, .regular ⟨.polynomial 47,[18, 156, 62, 176, 25],⟨areaIndex (0,3,8),true,(38213/200000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 7, 140, 43, 141],⟨areaIndex (3,4,9),true,(21073/200000)⟩⟩, .regular ⟨.polynomial 48,[17, 158, 178, 40, 27],⟨areaIndex (3,5,8),true,(12929/62500)⟩⟩,
   .regular ⟨.polynomial 10,[19, 49, 176, 1, 141],⟨areaIndex (3,4,7),true,(26553/100000)⟩⟩, .regular ⟨.polynomial 72,[194, 162, 190, 19, 59],⟨areaIndex (0,3,5),true,(25859/200000)⟩⟩,
   .regular ⟨.polynomial 73,[195, 10, 191, 15, 60],⟨areaIndex (0,5,9),true,(67979/500000)⟩⟩, .regular ⟨.polynomial 74,[59, 50, 179, 44, 38],⟨areaIndex (1,5,7),true,(4893/31250)⟩⟩,
   .regular ⟨.polynomial 75,[68, 155, 163, 158, 141],⟨areaIndex (3,8,9),true,(4693/40000)⟩⟩, .regular ⟨.polynomial 51,[61, 66, 164, 20, 184, 190, 151],⟨areaIndex (1,7,8),true,(2187/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2187/20000)⟩, ⟨areaIndex (3,8,9),true,(4693/40000)⟩, ⟨areaIndex (1,5,7),true,(4893/31250)⟩,
   ⟨areaIndex (0,5,9),true,(67979/500000)⟩, ⟨areaIndex (0,3,5),true,(25859/200000)⟩, ⟨areaIndex (3,4,7),true,(26553/100000)⟩,
   ⟨areaIndex (3,5,8),true,(12929/62500)⟩, ⟨areaIndex (3,4,9),true,(21073/200000)⟩, ⟨areaIndex (0,3,8),true,(38213/200000)⟩,
   ⟨areaIndex (0,3,4),true,(78389/500000)⟩, ⟨areaIndex (2,3,8),true,(6457/62500)⟩, ⟨areaIndex (1,2,3),true,(13781/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[165, 13, 28, 25, 8, 182, 63],⟨areaIndex (0,3,7),true,(203529/1000000)⟩⟩, .regular ⟨.polynomial 15,[28, 170, 5, 13, 200, 19, 150],⟨areaIndex (0,2,7),true,(108599/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[184, 3, 57, 187, 25, 167, 32],⟨areaIndex (1,7,9),true,(260507/1000000)⟩⟩, .regular ⟨.polynomial 17,[185, 4, 58, 188, 26, 168, 36],⟨areaIndex (3,4,8),true,(114883/500000)⟩⟩,
   .regular ⟨.polynomial 76,[22, 162, 169, 20, 14, 72, 148],⟨areaIndex (2,7,8),true,(12137/125000)⟩⟩, .regular ⟨.polynomial 19,[30, 33, 14, 5, 18, 170, 161],⟨areaIndex (4,7,8),true,(61469/500000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 197, 10, 3, 205, 62, 162],⟨areaIndex (5,7,9),true,(36537/250000)⟩⟩, .regular ⟨.polynomial 77,[190, 198, 202, 4, 206, 62, 46],⟨areaIndex (0,1,4),true,(45797/250000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 165, 190, 9, 70, 168, 49],⟨areaIndex (1,8,9),true,(223729/1000000)⟩⟩, .regular ⟨.polynomial 21,[165, 162, 34],⟨areaIndex (0,1,4),false,(384619/500000)⟩⟩,
   .regular ⟨.polynomial 55,[166, 18, 195],⟨areaIndex (0,1,8),false,(298207/500000)⟩⟩, .regular ⟨.polynomial 56,[43, 39, 11],⟨areaIndex (0,1,8),true,(369189/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(369189/1000000)⟩, ⟨areaIndex (0,1,8),false,(298207/500000)⟩, ⟨areaIndex (0,1,4),false,(384619/500000)⟩,
   ⟨areaIndex (1,8,9),true,(223729/1000000)⟩, ⟨areaIndex (0,1,4),true,(45797/250000)⟩, ⟨areaIndex (5,7,9),true,(36537/250000)⟩,
   ⟨areaIndex (4,7,8),true,(61469/500000)⟩, ⟨areaIndex (2,7,8),true,(12137/125000)⟩, ⟨areaIndex (3,4,8),true,(114883/500000)⟩,
   ⟨areaIndex (1,7,9),true,(260507/1000000)⟩, ⟨areaIndex (0,2,7),true,(108599/1000000)⟩, ⟨areaIndex (0,3,7),true,(203529/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[10, 203, 49],⟨areaIndex (0,2,9),true,(38421/100000)⟩⟩, .regular ⟨.polynomial 23,[25, 195, 185],⟨areaIndex (1,2,4),true,(151027/500000)⟩⟩,
   .regular ⟨.polynomial 57,[39, 163, 65],⟨areaIndex (1,4,5),false,(11051/20000)⟩⟩, .regular ⟨.polynomial 25,[165, 200, 11],⟨areaIndex (1,4,8),false,(131339/250000)⟩⟩,
   .regular ⟨.polynomial 58,[201, 16, 181],⟨areaIndex (1,3,7),true,(5907/20000)⟩⟩, .regular ⟨.polynomial 59,[199, 17, 11],⟨areaIndex (1,4,8),true,(40661/125000)⟩⟩,
   .regular ⟨.polynomial 78,[0, 165, 178],⟨areaIndex (1,8,9),false,(214917/500000)⟩⟩, .regular ⟨.polynomial 26,[21, 19, 65],⟨areaIndex (1,5,8),true,(97183/250000)⟩⟩,
   .regular ⟨.polynomial 60,[30, 15, 185],⟨areaIndex (2,3,7),true,(9169/31250)⟩⟩, .regular ⟨.polynomial 79,[190, 16, 67],⟨areaIndex (2,5,8),true,(156451/500000)⟩⟩,
   .regular ⟨.polynomial 61,[191, 59, 15],⟨areaIndex (2,5,9),true,(421759/1000000)⟩⟩, .regular ⟨.polynomial 80,[28, 79, 63],⟨areaIndex (3,4,9),true,(108421/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(108421/1000000)⟩, ⟨areaIndex (2,5,9),true,(421759/1000000)⟩, ⟨areaIndex (2,5,8),true,(156451/500000)⟩,
   ⟨areaIndex (2,3,7),true,(9169/31250)⟩, ⟨areaIndex (1,5,8),true,(97183/250000)⟩, ⟨areaIndex (1,8,9),false,(214917/500000)⟩,
   ⟨areaIndex (1,4,8),true,(40661/125000)⟩, ⟨areaIndex (1,3,7),true,(5907/20000)⟩, ⟨areaIndex (1,4,8),false,(131339/250000)⟩,
   ⟨areaIndex (1,4,5),false,(11051/20000)⟩, ⟨areaIndex (1,2,4),true,(151027/500000)⟩, ⟨areaIndex (0,2,9),true,(38421/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[30, 25, 182],⟨areaIndex (3,5,9),true,(417189/1000000)⟩⟩, .regular ⟨.polynomial 62,[190, 26, 182],⟨areaIndex (3,7,9),true,(12133/40000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 186, 183],⟨areaIndex (4,7,9),true,(154469/500000)⟩⟩, .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [41, 67] ⟨areaIndex (4,5,7),true,(46083/250000)⟩,
   .support 32 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [2, 62] ⟨areaIndex (1,3,9),true,(87099/500000)⟩, .regular ⟨.polynomial 33,[51],⟨areaIndex (3,4,5),false,(8667/31250)⟩⟩,
   .regular ⟨.polynomial 34,[47],⟨areaIndex (2,3,4),false,(80077/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[187, 14, 30, 63, 187],⟨areaIndex (0,1,7),false,(477/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[188, 15, 31, 64, 22, 185],⟨areaIndex (0,4,7),false,(19281/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[189, 16, 32, 65, 20, 222, 207],⟨areaIndex (2,7,9),true,(47671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[190, 219, 42, 22, 60, 45],⟨areaIndex (2,3,8),true,(104303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[24, 35, 63, 67, 44, 60, 31],⟨areaIndex (3,4,7),true,(136811/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(136811/500000)⟩, ⟨areaIndex (2,3,8),true,(104303/1000000)⟩, ⟨areaIndex (2,7,9),true,(47671/250000)⟩,
   ⟨areaIndex (0,4,7),false,(19281/40000)⟩, ⟨areaIndex (0,1,7),false,(477/1250)⟩, ⟨areaIndex (2,3,4),false,(80077/125000)⟩,
   ⟨areaIndex (3,4,5),false,(8667/31250)⟩, ⟨areaIndex (1,3,9),true,(87099/500000)⟩, ⟨areaIndex (4,5,7),true,(46083/250000)⟩,
   ⟨areaIndex (4,7,9),true,(154469/500000)⟩, ⟨areaIndex (3,7,9),true,(12133/40000)⟩, ⟨areaIndex (3,5,9),true,(417189/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[191, 33, 227, 68, 74, 16, 194],⟨areaIndex (5,7,8),true,(131043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[191, 3, 228, 35, 41, 59, 12],⟨areaIndex (3,5,7),true,(253859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[188, 2, 220, 21, 194, 47],⟨areaIndex (0,3,7),false,(422717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[189, 3, 221, 22, 50, 25],⟨areaIndex (1,2,7),true,(60149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[190, 4, 222, 23, 11, 63],⟨areaIndex (1,7,9),true,(16491/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[191, 5, 223, 24, 191],⟨areaIndex (3,4,7),false,(114943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[192, 6, 224, 25, 189, 18],⟨areaIndex (4,7,9),false,(111971/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,5,9, false⟩,[193, 7, 225, 26, 189, 18, 57],⟨areaIndex (5,7,9),false,(345813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[193, 6, 46, 27, 233, 218, 21],⟨areaIndex (2,7,9),true,(19149/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[79, 210, 45, 230, 201, 13],⟨areaIndex (0,1,8),false,(585917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[80, 211, 46, 231, 73, 45],⟨areaIndex (0,3,8),true,(4847/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[81, 212, 47, 232, 71, 9],⟨areaIndex (3,5,8),true,(104267/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(104267/500000)⟩, ⟨areaIndex (0,3,8),true,(4847/25000)⟩, ⟨areaIndex (0,1,8),false,(585917/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19149/100000)⟩, ⟨areaIndex (5,7,9),false,(345813/1000000)⟩, ⟨areaIndex (4,7,9),false,(111971/250000)⟩,
   ⟨areaIndex (3,4,7),false,(114943/250000)⟩, ⟨areaIndex (1,7,9),true,(16491/62500)⟩, ⟨areaIndex (1,2,7),true,(60149/500000)⟩,
   ⟨areaIndex (0,3,7),false,(422717/1000000)⟩, ⟨areaIndex (3,5,7),true,(253859/1000000)⟩, ⟨areaIndex (5,7,8),true,(131043/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,4,7, true⟩,[82, 213, 48, 233, 230, 6],⟨areaIndex (4,7,8),false,(30443/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[196, 22, 8, 231, 248, 244, 52],⟨areaIndex (0,5,7),true,(9771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[197, 23, 9, 232, 200, 21],⟨areaIndex (1,3,7),false,(427083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[198, 24, 10, 233, 198],⟨areaIndex (1,7,9),false,(55773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[199, 212, 43, 34, 251, 247, 55],⟨areaIndex (0,5,8),true,(27369/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[163, 15, 222, 32, 254, 80, 252],⟨areaIndex (0,1,7),true,(77843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[164, 16, 223, 33, 164],⟨areaIndex (2,3,7),false,(560141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[165, 17, 224, 34, 24, 25],⟨areaIndex (3,4,7),false,(91483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[166, 8, 34, 21, 25, 26],⟨areaIndex (3,4,8),false,(188919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 222, 52, 22, 74, 224, 29],⟨areaIndex (4,5,8),true,(77117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[202, 216, 59, 10, 57, 8, 249],⟨areaIndex (0,7,8),true,(3319/31250)⟩⟩, .regular ⟨.polynomial 35,[0, 224],⟨areaIndex (0,1,3),true,(353029/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(353029/500000)⟩, ⟨areaIndex (0,7,8),true,(3319/31250)⟩, ⟨areaIndex (4,5,8),true,(77117/500000)⟩,
   ⟨areaIndex (3,4,8),false,(188919/500000)⟩, ⟨areaIndex (3,4,7),false,(91483/200000)⟩, ⟨areaIndex (2,3,7),false,(560141/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(77843/500000)⟩, ⟨areaIndex (0,5,8),true,(27369/250000)⟩, ⟨areaIndex (1,7,9),false,(55773/125000)⟩,
   ⟨areaIndex (1,3,7),false,(427083/1000000)⟩, ⟨areaIndex (0,5,7),true,(9771/100000)⟩, ⟨areaIndex (4,7,8),false,(30443/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[1, 225],⟨areaIndex (0,2,3),true,(353029/500000)⟩⟩, .regular ⟨.polynomial 0,[226, 55],⟨areaIndex (1,3,4),true,(180697/250000)⟩⟩,
   .regular ⟨.polynomial 37,[227, 25],⟨areaIndex (1,3,5),true,(730893/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 220],⟨areaIndex (1,4,9),true,(1773/2500)⟩⟩,
   .regular ⟨.polynomial 38,[229, 27],⟨areaIndex (2,3,5),true,(730893/1000000)⟩⟩, .regular ⟨.polynomial 65,[25, 247, 237],⟨areaIndex (1,2,4),true,(153149/500000)⟩⟩,
   .regular ⟨.polynomial 81,[68, 66, 29],⟨areaIndex (1,5,8),true,(396969/1000000)⟩⟩, .regular ⟨.polynomial 66,[69, 26, 60],⟨areaIndex (1,5,9),true,(28329/50000)⟩⟩,
   .regular ⟨.polynomial 67,[33, 63, 233],⟨areaIndex (2,3,7),true,(294399/1000000)⟩⟩, .regular ⟨.polynomial 41,[241, 238, 41],⟨areaIndex (2,4,5),true,(92583/250000)⟩⟩,
   .regular ⟨.polynomial 68,[239, 25, 63],⟨areaIndex (2,5,9),true,(215319/500000)⟩⟩, .regular ⟨.polynomial 69,[23, 72, 229],⟨areaIndex (3,5,9),true,(418859/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(418859/1000000)⟩, ⟨areaIndex (2,5,9),true,(215319/500000)⟩, ⟨areaIndex (2,4,5),true,(92583/250000)⟩,
   ⟨areaIndex (2,3,7),true,(294399/1000000)⟩, ⟨areaIndex (1,5,9),true,(28329/50000)⟩, ⟨areaIndex (1,5,8),true,(396969/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(153149/500000)⟩, ⟨areaIndex (2,3,5),true,(730893/1000000)⟩, ⟨areaIndex (1,4,9),true,(1773/2500)⟩,
   ⟨areaIndex (1,3,5),true,(730893/1000000)⟩, ⟨areaIndex (1,3,4),true,(180697/250000)⟩, ⟨areaIndex (0,2,3),true,(353029/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[14, 232, 230],⟨areaIndex (4,5,9),true,(170117/500000)⟩⟩, .regular ⟨.polynomial 70,[84, 255, 7, 56, 223],⟨areaIndex (1,2,7),true,(7611/62500)⟩⟩,
   .regular ⟨.polynomial 45,[8, 45, 263, 12, 221],⟨areaIndex (1,2,3),true,(142167/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 260, 28, 0, 231],⟨areaIndex (2,3,8),true,(105881/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 243, 80, 14, 225],⟨areaIndex (0,3,4),true,(32279/200000)⟩⟩, .regular ⟨.polynomial 47,[17, 242, 76, 262, 26],⟨areaIndex (0,3,8),true,(49517/250000)⟩⟩,
   .regular ⟨.polynomial 71,[16, 6, 226, 48, 227],⟨areaIndex (3,4,9),true,(969/8000)⟩⟩, .regular ⟨.polynomial 48,[16, 244, 264, 41, 28],⟨areaIndex (3,5,8),true,(42887/200000)⟩⟩,
   .regular ⟨.polynomial 82,[72, 7, 275, 16, 231],⟨areaIndex (1,4,5),true,(38117/250000)⟩⟩, .regular ⟨.polynomial 10,[19, 54, 263, 2, 228],⟨areaIndex (3,4,7),true,(55313/200000)⟩⟩,
   .regular ⟨.polynomial 72,[281, 249, 277, 19, 67],⟨areaIndex (0,3,5),true,(138669/1000000)⟩⟩, .regular ⟨.polynomial 73,[282, 10, 278, 15, 68],⟨areaIndex (0,5,9),true,(76313/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(76313/500000)⟩, ⟨areaIndex (0,3,5),true,(138669/1000000)⟩, ⟨areaIndex (3,4,7),true,(55313/200000)⟩,
   ⟨areaIndex (1,4,5),true,(38117/250000)⟩, ⟨areaIndex (3,5,8),true,(42887/200000)⟩, ⟨areaIndex (3,4,9),true,(969/8000)⟩,
   ⟨areaIndex (0,3,8),true,(49517/250000)⟩, ⟨areaIndex (0,3,4),true,(32279/200000)⟩, ⟨areaIndex (2,3,8),true,(105881/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(142167/1000000)⟩, ⟨areaIndex (1,2,7),true,(7611/62500)⟩, ⟨areaIndex (4,5,9),true,(170117/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 74,[67, 56, 266, 46, 28],⟨areaIndex (1,5,7),true,(34127/200000)⟩⟩, .regular ⟨.polynomial 13,[67, 243, 18, 245, 66],⟨areaIndex (4,5,8),true,(156269/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[82, 243, 251, 246, 37],⟨areaIndex (3,8,9),true,(123251/1000000)⟩⟩, .regular ⟨.polynomial 83,[37, 58, 278, 24, 3, 70, 243],⟨areaIndex (5,7,9),true,(9233/62500)⟩⟩,
   .regular ⟨.polynomial 52,[253, 80, 29, 26, 10, 270, 72],⟨areaIndex (0,3,7),true,(53403/250000)⟩⟩, .regular ⟨.polynomial 15,[29, 258, 6, 15, 288, 20, 238],⟨areaIndex (0,2,7),true,(6969/62500)⟩⟩,
   .regular ⟨.polynomial 84,[24, 255, 262, 275, 272, 14, 33],⟨areaIndex (1,2,7),true,(124343/1000000)⟩⟩, .regular ⟨.polynomial 17,[273, 4, 64, 276, 27, 256, 34],⟨areaIndex (1,7,9),true,(140469/500000)⟩⟩,
   .regular ⟨.polynomial 17,[274, 5, 65, 277, 28, 257, 40],⟨areaIndex (3,4,8),true,(14869/62500)⟩⟩, .regular ⟨.polynomial 85,[33, 65, 10, 275, 292, 11, 242],⟨areaIndex (0,4,7),true,(171183/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[77, 252, 259, 26, 279, 6, 238],⟨areaIndex (1,7,8),true,(57251/500000)⟩⟩, .regular ⟨.polynomial 76,[26, 253, 260, 24, 19, 7, 239],⟨areaIndex (2,7,8),true,(50649/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50649/500000)⟩, ⟨areaIndex (1,7,8),true,(57251/500000)⟩, ⟨areaIndex (0,4,7),true,(171183/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(14869/62500)⟩, ⟨areaIndex (1,7,9),true,(140469/500000)⟩, ⟨areaIndex (1,2,7),true,(124343/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6969/62500)⟩, ⟨areaIndex (0,3,7),true,(53403/250000)⟩, ⟨areaIndex (5,7,9),true,(9233/62500)⟩,
   ⟨areaIndex (3,8,9),true,(123251/1000000)⟩, ⟨areaIndex (4,5,8),true,(156269/1000000)⟩, ⟨areaIndex (1,5,7),true,(34127/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[34, 37, 19, 1, 88, 261, 252],⟨areaIndex (4,7,8),true,(31881/250000)⟩⟩, .regular ⟨.polynomial 53,[34, 288, 14, 5, 296, 71, 253],⟨areaIndex (5,7,9),true,(38371/250000)⟩⟩,
   .regular ⟨.polynomial 77,[17, 289, 293, 6, 297, 71, 54],⟨areaIndex (0,1,4),true,(199639/1000000)⟩⟩, .regular ⟨.polynomial 54,[39, 257, 16, 90, 298, 12, 248],⟨areaIndex (0,8,9),true,(109699/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 257, 282, 13, 83, 260, 44],⟨areaIndex (1,8,9),true,(232063/1000000)⟩⟩, .regular ⟨.polynomial 56,[55, 42, 6],⟨areaIndex (0,1,7),false,(365207/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[48, 43, 7],⟨areaIndex (0,1,8),true,(94099/250000)⟩⟩, .regular ⟨.polynomial 87,[13, 9, 275],⟨areaIndex (0,2,4),true,(375687/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[71, 295, 61],⟨areaIndex (0,4,9),false,(836909/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 287, 277],⟨areaIndex (1,2,4),true,(310343/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[44, 255, 76],⟨areaIndex (1,4,5),false,(33777/62500)⟩⟩, .regular ⟨.polynomial 25,[257, 292, 14],⟨areaIndex (1,4,8),false,(258609/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(258609/500000)⟩, ⟨areaIndex (1,4,5),false,(33777/62500)⟩, ⟨areaIndex (1,2,4),true,(310343/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(836909/1000000)⟩, ⟨areaIndex (0,2,4),true,(375687/1000000)⟩, ⟨areaIndex (0,1,8),true,(94099/250000)⟩,
   ⟨areaIndex (0,1,7),false,(365207/1000000)⟩, ⟨areaIndex (1,8,9),true,(232063/1000000)⟩, ⟨areaIndex (0,8,9),true,(109699/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(199639/1000000)⟩, ⟨areaIndex (5,7,9),true,(38371/250000)⟩, ⟨areaIndex (4,7,8),true,(31881/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 58,[293, 13, 273],⟨areaIndex (1,3,7),true,(150251/500000)⟩⟩, .regular ⟨.polynomial 59,[291, 14, 12],⟨areaIndex (1,4,8),true,(167513/500000)⟩⟩,
   .regular ⟨.polynomial 78,[0, 257, 270],⟨areaIndex (1,8,9),false,(6564/15625)⟩⟩, .regular ⟨.polynomial 26,[26, 16, 74],⟨areaIndex (1,5,8),true,(20809/50000)⟩⟩,
   .regular ⟨.polynomial 89,[27, 20, 14],⟨areaIndex (1,5,9),true,(605057/1000000)⟩⟩, .regular ⟨.polynomial 60,[37, 17, 278],⟨areaIndex (2,3,7),true,(300179/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[283, 18, 77],⟨areaIndex (2,5,8),true,(325341/1000000)⟩⟩, .regular ⟨.polynomial 61,[284, 70, 17],⟨areaIndex (2,5,9),true,(218987/500000)⟩⟩,
   .regular ⟨.polynomial 80,[34, 90, 73],⟨areaIndex (3,4,9),true,(66003/500000)⟩⟩, .regular ⟨.polynomial 29,[37, 30, 275],⟨areaIndex (3,5,9),true,(215343/500000)⟩⟩,
   .regular ⟨.polynomial 62,[283, 31, 275],⟨areaIndex (3,7,9),true,(309251/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 279, 277],⟨areaIndex (4,5,9),true,(342269/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(342269/1000000)⟩, ⟨areaIndex (3,7,9),true,(309251/1000000)⟩, ⟨areaIndex (3,5,9),true,(215343/500000)⟩,
   ⟨areaIndex (3,4,9),true,(66003/500000)⟩, ⟨areaIndex (2,5,9),true,(218987/500000)⟩, ⟨areaIndex (2,5,8),true,(325341/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(300179/1000000)⟩, ⟨areaIndex (1,5,9),true,(605057/1000000)⟩, ⟨areaIndex (1,5,8),true,(20809/50000)⟩,
   ⟨areaIndex (1,8,9),false,(6564/15625)⟩, ⟨areaIndex (1,4,8),true,(167513/500000)⟩, ⟨areaIndex (1,3,7),true,(150251/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[23, 280, 277],⟨areaIndex (4,7,9),true,(78381/250000)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [39, 82] ⟨areaIndex (0,3,4),true,(40571/250000)⟩,
   .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [2, 79] ⟨areaIndex (4,5,7),true,(96209/500000)⟩, .support 32 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [4, 72] ⟨areaIndex (1,3,9),true,(11259/62500)⟩,
   .regular ⟨.polynomial 33,[59],⟨areaIndex (3,4,5),false,(269107/1000000)⟩⟩, .regular ⟨.polynomial 34,[55],⟨areaIndex (2,3,4),false,(157417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[282, 311, 48, 23, 65, 51],⟨areaIndex (2,3,8),true,(53279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[81, 32, 68, 73, 5, 65, 34],⟨areaIndex (3,4,7),true,(141989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[82, 33, 69, 74, 45, 65, 48],⟨areaIndex (3,5,7),true,(33269/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[284, 37, 320, 75, 76, 17, 287],⟨areaIndex (5,7,8),true,(136237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[280, 2, 312, 21, 286, 8],⟨areaIndex (0,3,7),false,(82893/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[281, 3, 313, 22, 56, 25],⟨areaIndex (1,2,7),true,(31387/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(31387/250000)⟩, ⟨areaIndex (0,3,7),false,(82893/200000)⟩, ⟨areaIndex (5,7,8),true,(136237/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(33269/125000)⟩, ⟨areaIndex (3,4,7),true,(141989/500000)⟩, ⟨areaIndex (2,3,8),true,(53279/500000)⟩,
   ⟨areaIndex (2,3,4),false,(157417/250000)⟩, ⟨areaIndex (3,4,5),false,(269107/1000000)⟩, ⟨areaIndex (1,3,9),true,(11259/62500)⟩,
   ⟨areaIndex (4,5,7),true,(96209/500000)⟩, ⟨areaIndex (0,3,4),true,(40571/250000)⟩, ⟨areaIndex (4,7,9),true,(78381/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[282, 4, 314, 23, 282],⟨areaIndex (3,4,7),false,(22731/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[283, 5, 315, 24, 26, 8],⟨areaIndex (4,5,7),false,(159599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[284, 6, 316, 25, 281, 17],⟨areaIndex (4,7,9),false,(220073/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,5,9, false⟩,[285, 7, 317, 26, 281, 17, 15],⟨areaIndex (5,7,9),false,(166591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[285, 7, 51, 27, 325, 310, 20],⟨areaIndex (2,7,9),true,(3963/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[286, 57, 25, 322, 326, 311, 21],⟨areaIndex (2,8,9),true,(62771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[87, 303, 43, 323, 294, 36],⟨areaIndex (0,1,8),false,(115309/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[88, 304, 44, 324, 79, 50],⟨areaIndex (0,3,8),true,(200263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[89, 305, 45, 325, 77, 11],⟨areaIndex (3,5,8),true,(27139/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,7, true⟩,[90, 306, 46, 326, 323, 8],⟨areaIndex (4,7,8),false,(29547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[289, 21, 50, 324, 341, 337, 58],⟨areaIndex (0,5,7),true,(49769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[290, 22, 51, 325, 293, 19],⟨areaIndex (1,3,7),false,(84369/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(84369/200000)⟩, ⟨areaIndex (0,5,7),true,(49769/500000)⟩, ⟨areaIndex (4,7,8),false,(29547/125000)⟩,
   ⟨areaIndex (3,5,8),true,(27139/125000)⟩, ⟨areaIndex (0,3,8),true,(200263/1000000)⟩, ⟨areaIndex (0,1,8),false,(115309/200000)⟩,
   ⟨areaIndex (2,8,9),true,(62771/500000)⟩, ⟨areaIndex (2,7,9),true,(3963/20000)⟩, ⟨areaIndex (5,7,9),false,(166591/500000)⟩,
   ⟨areaIndex (4,7,9),false,(220073/500000)⟩, ⟨areaIndex (4,5,7),false,(159599/500000)⟩, ⟨areaIndex (3,4,7),false,(22731/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[291, 23, 52, 326, 291],⟨areaIndex (1,7,9),false,(220799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[292, 305, 44, 35, 344, 340, 61],⟨areaIndex (0,5,8),true,(116553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[256, 17, 315, 32, 256],⟨areaIndex (2,3,7),false,(68481/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[257, 18, 316, 33, 21, 22],⟨areaIndex (3,4,7),false,(222887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[258, 7, 33, 21, 22, 23],⟨areaIndex (3,4,8),false,(180723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[2, 314, 53, 22, 45, 27, 55],⟨areaIndex (0,4,8),true,(200241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 315, 54, 23, 80, 317, 27],⟨areaIndex (4,5,8),true,(31883/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[295, 309, 64, 10, 62, 8, 342],⟨areaIndex (0,7,8),true,(5383/50000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 317],⟨areaIndex (0,1,3),true,(70751/100000)⟩⟩, .regular ⟨.polynomial 36,[1, 318],⟨areaIndex (0,2,3),true,(70751/100000)⟩⟩,
   .regular ⟨.polynomial 0,[319, 57],⟨areaIndex (1,3,4),true,(363687/500000)⟩⟩, .regular ⟨.polynomial 1,[60, 312],⟨areaIndex (1,4,9),true,(44647/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(44647/62500)⟩, ⟨areaIndex (1,3,4),true,(363687/500000)⟩, ⟨areaIndex (0,2,3),true,(70751/100000)⟩,
   ⟨areaIndex (0,1,3),true,(70751/100000)⟩, ⟨areaIndex (0,7,8),true,(5383/50000)⟩, ⟨areaIndex (4,5,8),true,(31883/200000)⟩,
   ⟨areaIndex (0,4,8),true,(200241/1000000)⟩, ⟨areaIndex (3,4,8),false,(180723/500000)⟩, ⟨areaIndex (3,4,7),false,(222887/500000)⟩,
   ⟨areaIndex (2,3,7),false,(68481/125000)⟩, ⟨areaIndex (0,5,8),true,(116553/1000000)⟩, ⟨areaIndex (1,7,9),false,(220799/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[321, 26],⟨areaIndex (2,3,5),true,(736087/1000000)⟩⟩, .regular ⟨.polynomial 90,[17, 57, 70],⟨areaIndex (0,3,9),true,(433213/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[8, 58, 318],⟨areaIndex (0,4,9),true,(20147/50000)⟩⟩, .regular ⟨.polynomial 65,[27, 341, 331],⟨areaIndex (1,2,4),true,(77887/250000)⟩⟩,
   .regular ⟨.polynomial 92,[51, 75, 31],⟨areaIndex (1,3,5),true,(737289/1000000)⟩⟩, .regular ⟨.polynomial 81,[76, 66, 31],⟨areaIndex (1,5,8),true,(210687/500000)⟩⟩,
   .regular ⟨.polynomial 67,[35, 66, 327],⟨areaIndex (2,3,7),true,(37607/125000)⟩⟩, .regular ⟨.polynomial 41,[335, 332, 40],⟨areaIndex (2,4,5),true,(189209/500000)⟩⟩,
   .regular ⟨.polynomial 93,[335, 26, 324],⟨areaIndex (2,4,9),true,(155771/500000)⟩⟩, .regular ⟨.polynomial 68,[334, 28, 67],⟨areaIndex (2,5,9),true,(222317/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 326, 324],⟨areaIndex (4,5,9),true,(69083/200000)⟩⟩, .regular ⟨.polynomial 70,[92, 349, 7, 58, 317],⟨areaIndex (1,2,7),true,(5039/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5039/40000)⟩, ⟨areaIndex (4,5,9),true,(69083/200000)⟩, ⟨areaIndex (2,5,9),true,(222317/500000)⟩,
   ⟨areaIndex (2,4,9),true,(155771/500000)⟩, ⟨areaIndex (2,4,5),true,(189209/500000)⟩, ⟨areaIndex (2,3,7),true,(37607/125000)⟩,
   ⟨areaIndex (1,5,8),true,(210687/500000)⟩, ⟨areaIndex (1,3,5),true,(737289/1000000)⟩, ⟨areaIndex (1,2,4),true,(77887/250000)⟩,
   ⟨areaIndex (0,4,9),true,(20147/50000)⟩, ⟨areaIndex (0,3,9),true,(433213/1000000)⟩, ⟨areaIndex (2,3,5),true,(736087/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[8, 44, 357, 13, 315],⟨areaIndex (1,2,3),true,(145933/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 354, 29, 0, 325],⟨areaIndex (2,3,8),true,(53961/500000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 337, 87, 15, 319],⟨areaIndex (0,3,4),true,(3381/20000)⟩⟩, .regular ⟨.polynomial 47,[18, 336, 82, 356, 27],⟨areaIndex (0,3,8),true,(20307/100000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 337, 357, 43, 28],⟨areaIndex (3,5,8),true,(110609/500000)⟩⟩, .regular ⟨.polynomial 82,[74, 6, 368, 17, 68],⟨areaIndex (1,4,5),true,(161777/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[373, 341, 369, 13, 67],⟨areaIndex (0,3,5),true,(142879/1000000)⟩⟩, .regular ⟨.polynomial 73,[374, 8, 370, 62, 68],⟨areaIndex (0,5,9),true,(163561/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[87, 358, 82, 67, 28],⟨areaIndex (0,1,7),true,(159961/1000000)⟩⟩, .regular ⟨.polynomial 74,[68, 54, 359, 48, 29],⟨areaIndex (1,5,7),true,(185237/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[68, 336, 16, 338, 67],⟨areaIndex (4,5,8),true,(3349/20000)⟩⟩, .regular ⟨.polynomial 75,[86, 336, 344, 339, 37],⟨areaIndex (3,8,9),true,(130191/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(130191/1000000)⟩, ⟨areaIndex (4,5,8),true,(3349/20000)⟩, ⟨areaIndex (1,5,7),true,(185237/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(159961/1000000)⟩, ⟨areaIndex (0,5,9),true,(163561/1000000)⟩, ⟨areaIndex (0,3,5),true,(142879/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(161777/1000000)⟩, ⟨areaIndex (3,5,8),true,(110609/500000)⟩, ⟨areaIndex (0,3,8),true,(20307/100000)⟩,
   ⟨areaIndex (0,3,4),true,(3381/20000)⟩, ⟨areaIndex (2,3,8),true,(53961/500000)⟩, ⟨areaIndex (1,2,3),true,(145933/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 95,[25, 371, 362, 22, 71, 21, 335],⟨areaIndex (3,4,7),true,(28549/100000)⟩⟩, .regular ⟨.polynomial 83,[38, 57, 372, 20, 5, 72, 337],⟨areaIndex (5,7,9),true,(154063/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[347, 83, 30, 27, 10, 364, 74],⟨areaIndex (0,3,7),true,(111907/500000)⟩⟩, .regular ⟨.polynomial 15,[30, 352, 8, 15, 382, 20, 332],⟨areaIndex (0,2,7),true,(56689/500000)⟩⟩,
   .regular ⟨.polynomial 84,[24, 349, 356, 369, 366, 14, 35],⟨areaIndex (1,2,7),true,(65929/500000)⟩⟩, .regular ⟨.polynomial 96,[25, 5, 20, 370, 374, 92, 332],⟨areaIndex (2,3,8),true,(108073/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[368, 6, 65, 371, 30, 351, 37],⟨areaIndex (1,7,9),true,(29797/100000)⟩⟩, .regular ⟨.polynomial 17,[369, 7, 66, 372, 31, 352, 42],⟨areaIndex (3,4,8),true,(243887/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[35, 65, 13, 370, 387, 7, 337],⟨areaIndex (0,4,7),true,(178497/1000000)⟩⟩, .regular ⟨.polynomial 86,[80, 347, 354, 76, 374, 7, 333],⟨areaIndex (1,7,8),true,(120169/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[27, 348, 355, 24, 4, 8, 334],⟨areaIndex (2,7,8),true,(104847/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 39, 20, 1, 92, 356, 347],⟨areaIndex (4,7,8),true,(66549/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(66549/500000)⟩, ⟨areaIndex (2,7,8),true,(104847/1000000)⟩, ⟨areaIndex (1,7,8),true,(120169/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(178497/1000000)⟩, ⟨areaIndex (3,4,8),true,(243887/1000000)⟩, ⟨areaIndex (1,7,9),true,(29797/100000)⟩,
   ⟨areaIndex (2,3,8),true,(108073/1000000)⟩, ⟨areaIndex (1,2,7),true,(65929/500000)⟩, ⟨areaIndex (0,2,7),true,(56689/500000)⟩,
   ⟨areaIndex (0,3,7),true,(111907/500000)⟩, ⟨areaIndex (5,7,9),true,(154063/1000000)⟩, ⟨areaIndex (3,4,7),true,(28549/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[31, 383, 17, 5, 391, 73, 348],⟨areaIndex (5,7,9),true,(158893/1000000)⟩⟩, .regular ⟨.polynomial 77,[19, 384, 388, 6, 392, 72, 57],⟨areaIndex (0,1,4),true,(1349/6250)⟩⟩,
   .regular ⟨.polynomial 54,[41, 352, 19, 93, 393, 14, 343],⟨areaIndex (0,8,9),true,(56327/500000)⟩⟩, .regular ⟨.polynomial 20,[40, 352, 377, 15, 86, 355, 47],⟨areaIndex (1,8,9),true,(120801/500000)⟩⟩,
   .regular ⟨.polynomial 56,[57, 44, 6],⟨areaIndex (0,1,7),false,(87179/250000)⟩⟩, .regular ⟨.polynomial 56,[20, 45, 7],⟨areaIndex (0,1,8),true,(38779/100000)⟩⟩,
   .regular ⟨.polynomial 87,[14, 9, 370],⟨areaIndex (0,2,4),true,(3079/8000)⟩⟩, .regular ⟨.polynomial 23,[14, 381, 371],⟨areaIndex (1,2,4),true,(158929/500000)⟩⟩,
   .regular ⟨.polynomial 57,[45, 349, 75],⟨areaIndex (1,4,5),false,(527609/1000000)⟩⟩, .regular ⟨.polynomial 25,[351, 386, 13],⟨areaIndex (1,4,8),false,(102247/200000)⟩⟩,
   .regular ⟨.polynomial 97,[93, 24, 73],⟨areaIndex (1,3,5),true,(751891/1000000)⟩⟩, .regular ⟨.polynomial 58,[388, 13, 368],⟨areaIndex (1,3,7),true,(306169/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(306169/1000000)⟩, ⟨areaIndex (1,3,5),true,(751891/1000000)⟩, ⟨areaIndex (1,4,8),false,(102247/200000)⟩,
   ⟨areaIndex (1,4,5),false,(527609/1000000)⟩, ⟨areaIndex (1,2,4),true,(158929/500000)⟩, ⟨areaIndex (0,2,4),true,(3079/8000)⟩,
   ⟨areaIndex (0,1,8),true,(38779/100000)⟩, ⟨areaIndex (0,1,7),false,(87179/250000)⟩, ⟨areaIndex (1,8,9),true,(120801/500000)⟩,
   ⟨areaIndex (0,8,9),true,(56327/500000)⟩, ⟨areaIndex (0,1,4),true,(1349/6250)⟩, ⟨areaIndex (5,7,9),true,(158893/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 59,[386, 14, 12],⟨areaIndex (1,4,8),true,(346267/1000000)⟩⟩, .regular ⟨.polynomial 78,[0, 352, 365],⟨areaIndex (1,8,9),false,(81771/200000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 16, 76],⟨areaIndex (1,5,8),true,(441643/1000000)⟩⟩, .regular ⟨.polynomial 89,[29, 20, 14],⟨areaIndex (1,5,9),true,(6421/10000)⟩⟩,
   .regular ⟨.polynomial 60,[22, 17, 373],⟨areaIndex (2,3,7),true,(956/3125)⟩⟩, .regular ⟨.polynomial 79,[378, 18, 79],⟨areaIndex (2,5,8),true,(83521/250000)⟩⟩,
   .regular ⟨.polynomial 61,[379, 73, 17],⟨areaIndex (2,5,9),true,(450043/1000000)⟩⟩, .regular ⟨.polynomial 80,[30, 92, 76],⟨areaIndex (3,4,9),true,(30919/200000)⟩⟩,
   .regular ⟨.polynomial 29,[39, 32, 370],⟨areaIndex (3,5,9),true,(444409/1000000)⟩⟩, .regular ⟨.polynomial 62,[378, 33, 370],⟨areaIndex (3,7,9),true,(316191/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 374, 372],⟨areaIndex (4,5,9),true,(7069/20000)⟩⟩, .regular ⟨.polynomial 31,[23, 375, 372],⟨areaIndex (4,7,9),true,(159549/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(159549/500000)⟩, ⟨areaIndex (4,5,9),true,(7069/20000)⟩, ⟨areaIndex (3,7,9),true,(316191/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(444409/1000000)⟩, ⟨areaIndex (3,4,9),true,(30919/200000)⟩, ⟨areaIndex (2,5,9),true,(450043/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(83521/250000)⟩, ⟨areaIndex (2,3,7),true,(956/3125)⟩, ⟨areaIndex (1,5,9),true,(6421/10000)⟩,
   ⟨areaIndex (1,5,8),true,(441643/1000000)⟩, ⟨areaIndex (1,8,9),false,(81771/200000)⟩, ⟨areaIndex (1,4,8),true,(346267/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [35, 85] ⟨areaIndex (0,3,4),true,(5307/31250)⟩, .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [2, 82] ⟨areaIndex (4,5,7),true,(100689/500000)⟩,
   .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [84, 83] ⟨areaIndex (4,5,9),false,(560243/1000000)⟩, .support 32 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [5, 75] ⟨areaIndex (1,3,9),true,(92903/500000)⟩,
   .regular ⟨.polynomial 33,[63],⟨areaIndex (3,4,5),false,(263913/1000000)⟩⟩, .regular ⟨.polynomial 34,[57],⟨areaIndex (2,3,4),false,(310791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[378, 18, 39, 45, 421, 371],⟨areaIndex (1,5,7),false,(360113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[379, 408, 51, 25, 69, 54],⟨areaIndex (2,3,8),true,(108387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[85, 34, 72, 47, 7, 69, 36],⟨areaIndex (3,4,7),true,(58897/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[86, 35, 73, 48, 50, 22, 52],⟨areaIndex (3,5,7),true,(4349/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[381, 39, 417, 49, 80, 19, 384],⟨areaIndex (5,7,8),true,(142167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[377, 2, 409, 23, 26, 6],⟨areaIndex (4,5,7),false,(308229/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(308229/1000000)⟩, ⟨areaIndex (5,7,8),true,(142167/1000000)⟩, ⟨areaIndex (3,5,7),true,(4349/15625)⟩,
   ⟨areaIndex (3,4,7),true,(58897/200000)⟩, ⟨areaIndex (2,3,8),true,(108387/1000000)⟩, ⟨areaIndex (1,5,7),false,(360113/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(310791/500000)⟩, ⟨areaIndex (3,4,5),false,(263913/1000000)⟩, ⟨areaIndex (1,3,9),true,(92903/500000)⟩,
   ⟨areaIndex (4,5,9),false,(560243/1000000)⟩, ⟨areaIndex (4,5,7),true,(100689/500000)⟩, ⟨areaIndex (0,3,4),true,(5307/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[378, 3, 410, 24, 375, 16],⟨areaIndex (4,7,9),false,(216001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,5,9, false⟩,[379, 4, 411, 25, 375, 16, 14],⟨areaIndex (5,7,9),false,(3191/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,3, false⟩,[379, 4, 52, 26, 386, 55],⟨areaIndex (0,3,7),false,(99309/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[380, 5, 53, 27, 420, 405, 20],⟨areaIndex (2,7,9),true,(203881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[381, 59, 25, 417, 421, 406, 21],⟨areaIndex (2,8,9),true,(3167/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[89, 398, 43, 418, 389, 36],⟨areaIndex (0,1,8),false,(35571/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[90, 399, 44, 419, 81, 51],⟨areaIndex (0,3,8),true,(205319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,1,5, false⟩,[91, 400, 45, 420, 384, 12],⟨areaIndex (1,5,8),false,(315287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[92, 401, 46, 421, 33, 10],⟨areaIndex (3,5,8),true,(227123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,7, true⟩,[93, 402, 47, 422, 419, 89],⟨areaIndex (4,7,8),false,(228721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[385, 22, 51, 420, 437, 433, 62],⟨areaIndex (0,5,7),true,(100737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[386, 23, 52, 421, 389, 19],⟨areaIndex (1,3,7),false,(8313/20000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(8313/20000)⟩, ⟨areaIndex (0,5,7),true,(100737/1000000)⟩, ⟨areaIndex (4,7,8),false,(228721/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(227123/1000000)⟩, ⟨areaIndex (1,5,8),false,(315287/500000)⟩, ⟨areaIndex (0,3,8),true,(205319/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(35571/62500)⟩, ⟨areaIndex (2,8,9),true,(3167/25000)⟩, ⟨areaIndex (2,7,9),true,(203881/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(99309/250000)⟩, ⟨areaIndex (5,7,9),false,(3191/10000)⟩, ⟨areaIndex (4,7,9),false,(216001/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[387, 24, 53, 422, 387],⟨areaIndex (1,4,7),false,(115527/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[388, 25, 54, 423, 388],⟨areaIndex (1,7,9),false,(54503/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[389, 402, 46, 37, 441, 437, 66],⟨areaIndex (0,5,8),true,(7613/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[353, 17, 412, 34, 353],⟨areaIndex (2,3,7),false,(33479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[354, 18, 413, 35, 22, 23],⟨areaIndex (3,4,7),false,(437211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[355, 8, 35, 21, 23, 24],⟨areaIndex (3,4,8),false,(5467/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[2, 411, 55, 22, 47, 29, 57],⟨areaIndex (0,4,8),true,(41783/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[391, 405, 67, 10, 64, 8, 438],⟨areaIndex (0,7,8),true,(109063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, false⟩,[19, 405, 408, 56, 430, 6],⟨areaIndex (1,7,8),false,(14267/62500)⟩⟩, .regular ⟨.polynomial 35,[1, 414],⟨areaIndex (0,1,3),true,(708913/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 415],⟨areaIndex (0,2,3),true,(708913/1000000)⟩⟩, .regular ⟨.polynomial 0,[416, 59],⟨areaIndex (1,3,4),true,(183237/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(183237/250000)⟩, ⟨areaIndex (0,2,3),true,(708913/1000000)⟩, ⟨areaIndex (0,1,3),true,(708913/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(14267/62500)⟩, ⟨areaIndex (0,7,8),true,(109063/1000000)⟩, ⟨areaIndex (0,4,8),true,(41783/200000)⟩,
   ⟨areaIndex (3,4,8),false,(5467/15625)⟩, ⟨areaIndex (3,4,7),false,(437211/1000000)⟩, ⟨areaIndex (2,3,7),false,(33479/62500)⟩,
   ⟨areaIndex (0,5,8),true,(7613/62500)⟩, ⟨areaIndex (1,7,9),false,(54503/125000)⟩, ⟨areaIndex (1,4,7),false,(115527/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 1,[62, 409],⟨areaIndex (1,4,9),true,(720019/1000000)⟩⟩, .regular ⟨.polynomial 38,[418, 26],⟨areaIndex (2,3,5),true,(742017/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[19, 59, 74],⟨areaIndex (0,3,9),true,(112041/250000)⟩⟩, .regular ⟨.polynomial 91,[8, 60, 415],⟨areaIndex (0,4,9),true,(414569/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[52, 78, 30],⟨areaIndex (1,3,5),true,(384871/500000)⟩⟩, .regular ⟨.polynomial 81,[79, 67, 30],⟨areaIndex (1,5,8),true,(447573/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[34, 67, 423],⟨areaIndex (2,3,7),true,(153117/500000)⟩⟩, .regular ⟨.polynomial 41,[431, 428, 41],⟨areaIndex (2,4,5),true,(193689/500000)⟩⟩,
   .regular ⟨.polynomial 93,[431, 27, 420],⟨areaIndex (2,4,9),true,(7817/25000)⟩⟩, .regular ⟨.polynomial 68,[430, 29, 68],⟨areaIndex (2,5,9),true,(227887/500000)⟩⟩,
   .regular ⟨.polynomial 45,[62, 42, 451, 10, 409],⟨areaIndex (1,2,3),true,(75003/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 448, 28, 0, 419],⟨areaIndex (2,3,8),true,(54929/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(54929/500000)⟩, ⟨areaIndex (1,2,3),true,(75003/500000)⟩, ⟨areaIndex (2,5,9),true,(227887/500000)⟩,
   ⟨areaIndex (2,4,9),true,(7817/25000)⟩, ⟨areaIndex (2,4,5),true,(193689/500000)⟩, ⟨areaIndex (2,3,7),true,(153117/500000)⟩,
   ⟨areaIndex (1,5,8),true,(447573/1000000)⟩, ⟨areaIndex (1,3,5),true,(384871/500000)⟩, ⟨areaIndex (0,4,9),true,(414569/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(112041/250000)⟩, ⟨areaIndex (2,3,5),true,(742017/1000000)⟩, ⟨areaIndex (1,4,9),true,(720019/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 9,[14, 431, 89, 12, 413],⟨areaIndex (0,3,4),true,(21637/125000)⟩⟩, .regular ⟨.polynomial 47,[15, 430, 82, 450, 25],⟨areaIndex (0,3,8),true,(208693/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[14, 48, 25, 45, 21],⟨areaIndex (1,4,5),true,(99061/500000)⟩⟩, .regular ⟨.polynomial 72,[466, 434, 462, 10, 66],⟨areaIndex (0,3,5),true,(19009/125000)⟩⟩,
   .regular ⟨.polynomial 73,[467, 53, 463, 60, 67],⟨areaIndex (0,5,9),true,(87741/500000)⟩⟩, .regular ⟨.polynomial 94,[86, 451, 80, 65, 24],⟨areaIndex (0,1,7),true,(34521/200000)⟩⟩,
   .regular ⟨.polynomial 99,[86, 435, 22, 11, 39],⟨areaIndex (2,7,8),true,(110621/1000000)⟩⟩, .regular ⟨.polynomial 74,[67, 53, 453, 45, 26],⟨areaIndex (1,5,7),true,(8009/40000)⟩⟩,
   .regular ⟨.polynomial 100,[457, 80, 67, 437, 26],⟨areaIndex (1,7,8),true,(63707/500000)⟩⟩, .regular ⟨.polynomial 12,[458, 46, 15, 438, 24],⟨areaIndex (3,5,8),true,(48053/200000)⟩⟩,
   .regular ⟨.polynomial 13,[69, 432, 16, 434, 68],⟨areaIndex (4,5,8),true,(18057/100000)⟩⟩, .regular ⟨.polynomial 75,[87, 432, 440, 435, 37],⟨areaIndex (3,8,9),true,(136981/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(136981/1000000)⟩, ⟨areaIndex (4,5,8),true,(18057/100000)⟩, ⟨areaIndex (3,5,8),true,(48053/200000)⟩,
   ⟨areaIndex (1,7,8),true,(63707/500000)⟩, ⟨areaIndex (1,5,7),true,(8009/40000)⟩, ⟨areaIndex (2,7,8),true,(110621/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(34521/200000)⟩, ⟨areaIndex (0,5,9),true,(87741/500000)⟩, ⟨areaIndex (0,3,5),true,(19009/125000)⟩,
   ⟨areaIndex (1,4,5),true,(99061/500000)⟩, ⟨areaIndex (0,3,8),true,(208693/1000000)⟩, ⟨areaIndex (0,3,4),true,(21637/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 101,[15, 434, 14, 436, 57],⟨areaIndex (2,8,9),true,(63781/500000)⟩⟩, .regular ⟨.polynomial 102,[20, 29, 5, 11, 73, 34, 43],⟨areaIndex (3,5,7),true,(286451/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[26, 469, 460, 23, 74, 22, 433],⟨areaIndex (3,4,7),true,(147577/500000)⟩⟩, .regular ⟨.polynomial 52,[444, 85, 31, 27, 13, 461, 77],⟨areaIndex (0,3,7),true,(233589/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 449, 12, 95, 479, 21, 429],⟨areaIndex (0,2,7),true,(1161/10000)⟩⟩, .regular ⟨.polynomial 103,[439, 29, 73, 93, 75, 60, 45],⟨areaIndex (3,4,9),true,(92663/500000)⟩⟩,
   .regular ⟨.polynomial 84,[82, 447, 454, 467, 464, 18, 36],⟨areaIndex (1,2,7),true,(27681/200000)⟩⟩, .regular ⟨.polynomial 96,[83, 7, 22, 468, 472, 95, 430],⟨areaIndex (2,3,8),true,(112367/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[466, 8, 68, 469, 31, 449, 38],⟨areaIndex (1,7,9),true,(156303/500000)⟩⟩, .regular ⟨.polynomial 17,[467, 9, 69, 470, 32, 450, 43],⟨areaIndex (3,4,8),true,(250851/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[36, 68, 18, 468, 485, 7, 435],⟨areaIndex (0,4,7),true,(11687/62500)⟩⟩, .regular ⟨.polynomial 19,[35, 39, 22, 14, 93, 452, 443],⟨areaIndex (4,7,8),true,(27727/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(27727/200000)⟩, ⟨areaIndex (0,4,7),true,(11687/62500)⟩, ⟨areaIndex (3,4,8),true,(250851/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(156303/500000)⟩, ⟨areaIndex (2,3,8),true,(112367/1000000)⟩, ⟨areaIndex (1,2,7),true,(27681/200000)⟩,
   ⟨areaIndex (3,4,9),true,(92663/500000)⟩, ⟨areaIndex (0,2,7),true,(1161/10000)⟩, ⟨areaIndex (0,3,7),true,(233589/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(147577/500000)⟩, ⟨areaIndex (3,5,7),true,(286451/1000000)⟩, ⟨areaIndex (2,8,9),true,(63781/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 53,[31, 479, 20, 3, 487, 74, 444],⟨areaIndex (5,7,9),true,(42173/250000)⟩⟩, .regular ⟨.polynomial 77,[22, 480, 484, 4, 488, 73, 59],⟨areaIndex (0,1,4),true,(30231/125000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 448, 22, 94, 489, 14, 439],⟨areaIndex (0,8,9),true,(58531/500000)⟩⟩, .regular ⟨.polynomial 20,[39, 448, 473, 15, 87, 451, 46],⟨areaIndex (1,8,9),true,(25017/100000)⟩⟩,
   .regular ⟨.polynomial 104,[22, 12, 88],⟨areaIndex (0,1,3),true,(712363/1000000)⟩⟩, .regular ⟨.polynomial 56,[59, 45, 20],⟨areaIndex (0,1,7),false,(332659/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[13, 7, 466],⟨areaIndex (0,2,4),true,(99023/250000)⟩⟩, .regular ⟨.polynomial 23,[12, 477, 467],⟨areaIndex (1,2,4),true,(64881/200000)⟩⟩,
   .regular ⟨.polynomial 57,[44, 445, 75],⟨areaIndex (1,4,5),false,(516841/1000000)⟩⟩, .regular ⟨.polynomial 25,[447, 482, 11],⟨areaIndex (1,4,8),false,(504271/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[94, 26, 20],⟨areaIndex (1,3,5),true,(158569/200000)⟩⟩, .regular ⟨.polynomial 58,[484, 26, 464],⟨areaIndex (1,3,7),true,(156707/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(156707/500000)⟩, ⟨areaIndex (1,3,5),true,(158569/200000)⟩, ⟨areaIndex (1,4,8),false,(504271/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(516841/1000000)⟩, ⟨areaIndex (1,2,4),true,(64881/200000)⟩, ⟨areaIndex (0,2,4),true,(99023/250000)⟩,
   ⟨areaIndex (0,1,7),false,(332659/1000000)⟩, ⟨areaIndex (0,1,3),true,(712363/1000000)⟩, ⟨areaIndex (1,8,9),true,(25017/100000)⟩,
   ⟨areaIndex (0,8,9),true,(58531/500000)⟩, ⟨areaIndex (0,1,4),true,(30231/125000)⟩, ⟨areaIndex (5,7,9),true,(42173/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 105,[60, 15, 86],⟨areaIndex (1,3,9),true,(213147/1000000)⟩⟩, .regular ⟨.polynomial 59,[483, 28, 13],⟨areaIndex (1,4,8),true,(359049/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[0, 449, 462],⟨areaIndex (1,8,9),false,(396073/1000000)⟩⟩, .regular ⟨.polynomial 26,[31, 30, 76],⟨areaIndex (1,5,8),true,(234903/500000)⟩⟩,
   .regular ⟨.polynomial 89,[32, 19, 15],⟨areaIndex (1,5,9),true,(681523/1000000)⟩⟩, .regular ⟨.polynomial 60,[21, 34, 470],⟨areaIndex (2,3,7),true,(78997/250000)⟩⟩,
   .regular ⟨.polynomial 106,[477, 29, 466],⟨areaIndex (2,4,9),true,(156781/500000)⟩⟩, .regular ⟨.polynomial 79,[476, 36, 80],⟨areaIndex (2,5,8),true,(86447/250000)⟩⟩,
   .regular ⟨.polynomial 61,[477, 76, 19],⟨areaIndex (2,5,9),true,(465573/1000000)⟩⟩, .regular ⟨.polynomial 62,[474, 33, 466],⟨areaIndex (3,7,9),true,(322981/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 470, 468],⟨areaIndex (4,5,9),true,(36657/100000)⟩⟩, .regular ⟨.polynomial 31,[23, 471, 468],⟨areaIndex (4,7,9),true,(64927/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(64927/200000)⟩, ⟨areaIndex (4,5,9),true,(36657/100000)⟩, ⟨areaIndex (3,7,9),true,(322981/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(465573/1000000)⟩, ⟨areaIndex (2,5,8),true,(86447/250000)⟩, ⟨areaIndex (2,4,9),true,(156781/500000)⟩,
   ⟨areaIndex (2,3,7),true,(78997/250000)⟩, ⟨areaIndex (1,5,9),true,(681523/1000000)⟩, ⟨areaIndex (1,5,8),true,(234903/500000)⟩,
   ⟨areaIndex (1,8,9),false,(396073/1000000)⟩, ⟨areaIndex (1,4,8),true,(359049/1000000)⟩, ⟨areaIndex (1,3,9),true,(213147/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [33, 81] ⟨areaIndex (0,3,4),true,(2821/15625)⟩, .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [2, 84] ⟨areaIndex (4,5,7),true,(211771/1000000)⟩,
   .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [86, 85] ⟨areaIndex (4,5,9),false,(16673/31250)⟩, .regular ⟨.polynomial 33,[61],⟨areaIndex (3,4,5),false,(257983/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[56],⟨areaIndex (2,3,4),false,(306311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[473, 17, 37, 47, 516, 466],⟨areaIndex (1,5,7),false,(34029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[84, 45, 70, 48, 5, 66, 32],⟨areaIndex (3,4,7),true,(307723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[85, 46, 71, 49, 51, 20, 45],⟨areaIndex (3,5,7),true,(301609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[475, 35, 511, 50, 77, 16, 478],⟨areaIndex (5,7,8),true,(14791/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[471, 2, 503, 21, 24, 5],⟨areaIndex (4,5,7),false,(37183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[472, 3, 504, 22, 469, 40],⟨areaIndex (4,7,9),false,(421387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,1, false⟩,[472, 3, 51, 23, 30, 522],⟨areaIndex (0,1,7),true,(174241/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(174241/1000000)⟩, ⟨areaIndex (4,7,9),false,(421387/1000000)⟩, ⟨areaIndex (4,5,7),false,(37183/125000)⟩,
   ⟨areaIndex (5,7,8),true,(14791/100000)⟩, ⟨areaIndex (3,5,7),true,(301609/1000000)⟩, ⟨areaIndex (3,4,7),true,(307723/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(34029/100000)⟩, ⟨areaIndex (2,3,4),false,(306311/500000)⟩, ⟨areaIndex (3,4,5),false,(257983/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(16673/31250)⟩, ⟨areaIndex (4,5,7),true,(211771/1000000)⟩, ⟨areaIndex (0,3,4),true,(2821/15625)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,0,3, false⟩,[473, 4, 52, 24, 480, 56],⟨areaIndex (0,3,7),false,(373407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,5, true⟩,[474, 5, 53, 25, 474],⟨areaIndex (3,5,7),false,(472237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[86, 491, 53, 511, 482, 32],⟨areaIndex (0,1,8),false,(560903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[87, 492, 54, 512, 34, 47],⟨areaIndex (0,3,8),true,(52913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,1,5, false⟩,[88, 493, 55, 513, 477, 10],⟨areaIndex (1,5,8),false,(620843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[89, 494, 56, 514, 30, 9],⟨areaIndex (3,5,8),true,(244879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[477, 18, 45, 512, 529, 525, 61],⟨areaIndex (0,5,7),true,(25511/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[478, 19, 46, 513, 481, 30],⟨areaIndex (1,3,7),false,(81423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[479, 20, 47, 514, 479],⟨areaIndex (1,4,7),false,(210881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[480, 21, 48, 515, 480],⟨areaIndex (1,7,9),false,(430487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[481, 494, 42, 32, 533, 529, 65],⟨areaIndex (0,5,8),true,(63959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[445, 15, 504, 29, 445],⟨areaIndex (2,3,7),false,(512391/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(512391/1000000)⟩, ⟨areaIndex (0,5,8),true,(63959/500000)⟩, ⟨areaIndex (1,7,9),false,(430487/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(210881/1000000)⟩, ⟨areaIndex (1,3,7),false,(81423/200000)⟩, ⟨areaIndex (0,5,7),true,(25511/250000)⟩,
   ⟨areaIndex (3,5,8),true,(244879/1000000)⟩, ⟨areaIndex (1,5,8),false,(620843/1000000)⟩, ⟨areaIndex (0,3,8),true,(52913/250000)⟩,
   ⟨areaIndex (0,1,8),false,(560903/1000000)⟩, ⟨areaIndex (3,5,7),false,(472237/1000000)⟩, ⟨areaIndex (0,3,7),false,(373407/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[446, 16, 505, 30, 19, 20],⟨areaIndex (3,4,7),false,(85251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[447, 7, 29, 53, 20, 21],⟨areaIndex (3,4,8),false,(335129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[2, 503, 67, 54, 43, 25, 51],⟨areaIndex (0,4,8),true,(5527/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 497, 499, 64, 52, 8, 530],⟨areaIndex (0,7,8),true,(1387/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, false⟩,[25, 498, 500, 65, 33, 31],⟨areaIndex (2,8,9),true,(13581/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, false⟩,[18, 498, 501, 53, 523, 7],⟨areaIndex (1,7,8),false,(109973/500000)⟩⟩,
   .regular ⟨.polynomial 0,[507, 54],⟨areaIndex (1,3,4),true,(147697/200000)⟩⟩, .regular ⟨.polynomial 38,[508, 22],⟨areaIndex (2,3,5),true,(9347/12500)⟩⟩,
   .regular ⟨.polynomial 39,[20, 64, 44],⟨areaIndex (0,1,3),true,(180311/250000)⟩⟩, .regular ⟨.polynomial 107,[21, 5, 72],⟨areaIndex (0,1,8),true,(82523/200000)⟩⟩,
   .regular ⟨.polynomial 90,[18, 55, 70],⟨areaIndex (0,3,9),true,(93139/200000)⟩⟩, .regular ⟨.polynomial 91,[8, 56, 507],⟨areaIndex (0,4,9),true,(215571/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(215571/500000)⟩, ⟨areaIndex (0,3,9),true,(93139/200000)⟩, ⟨areaIndex (0,1,8),true,(82523/200000)⟩,
   ⟨areaIndex (0,1,3),true,(180311/250000)⟩, ⟨areaIndex (2,3,5),true,(9347/12500)⟩, ⟨areaIndex (1,3,4),true,(147697/200000)⟩,
   ⟨areaIndex (1,7,8),false,(109973/500000)⟩, ⟨areaIndex (2,8,9),true,(13581/100000)⟩, ⟨areaIndex (0,7,8),true,(1387/12500)⟩,
   ⟨areaIndex (0,4,8),true,(5527/25000)⟩, ⟨areaIndex (3,4,8),false,(335129/1000000)⟩, ⟨areaIndex (3,4,7),false,(85251/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 92,[48, 76, 28],⟨areaIndex (1,3,5),true,(50953/62500)⟩⟩, .regular ⟨.polynomial 3,[531, 64, 37],⟨areaIndex (1,4,9),true,(730241/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[78, 77, 29],⟨areaIndex (1,5,8),true,(475549/1000000)⟩⟩, .regular ⟨.polynomial 41,[523, 520, 37],⟨areaIndex (2,4,5),true,(397771/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[523, 11, 512],⟨areaIndex (2,4,9),true,(32181/100000)⟩⟩, .regular ⟨.polynomial 9,[8, 520, 85, 10, 502],⟨areaIndex (0,3,4),true,(45487/250000)⟩⟩,
   .regular ⟨.polynomial 98,[11, 40, 21, 38, 17],⟨areaIndex (1,4,5),true,(11963/50000)⟩⟩, .regular ⟨.polynomial 72,[554, 522, 550, 6, 58],⟨areaIndex (0,3,5),true,(163429/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[555, 45, 551, 51, 59],⟨areaIndex (0,5,9),true,(188593/1000000)⟩⟩, .regular ⟨.polynomial 94,[77, 539, 70, 57, 20],⟨areaIndex (0,1,7),true,(94227/500000)⟩⟩,
   .regular ⟨.polynomial 99,[77, 523, 18, 52, 33],⟨areaIndex (2,7,8),true,(122813/1000000)⟩⟩, .regular ⟨.polynomial 74,[59, 45, 541, 39, 22],⟨areaIndex (1,5,7),true,(110757/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(110757/500000)⟩, ⟨areaIndex (2,7,8),true,(122813/1000000)⟩, ⟨areaIndex (0,1,7),true,(94227/500000)⟩,
   ⟨areaIndex (0,5,9),true,(188593/1000000)⟩, ⟨areaIndex (0,3,5),true,(163429/1000000)⟩, ⟨areaIndex (1,4,5),true,(11963/50000)⟩,
   ⟨areaIndex (0,3,4),true,(45487/250000)⟩, ⟨areaIndex (2,4,9),true,(32181/100000)⟩, ⟨areaIndex (2,4,5),true,(397771/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(475549/1000000)⟩, ⟨areaIndex (1,4,9),true,(730241/1000000)⟩, ⟨areaIndex (1,3,5),true,(50953/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 108,[60, 39, 0, 525, 34],⟨areaIndex (1,7,8),true,(35447/250000)⟩⟩, .regular ⟨.polynomial 109,[15, 526, 21, 546, 19],⟨areaIndex (0,3,8),true,(221383/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[547, 41, 11, 527, 20],⟨areaIndex (3,5,8),true,(263617/1000000)⟩⟩, .regular ⟨.polynomial 50,[548, 520, 71, 528, 21],⟨areaIndex (3,8,9),true,(72551/500000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 522, 13, 524, 61],⟨areaIndex (4,5,8),true,(195967/1000000)⟩⟩, .regular ⟨.polynomial 102,[16, 25, 5, 3, 65, 30, 38],⟨areaIndex (3,5,7),true,(320181/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 557, 548, 19, 66, 18, 521],⟨areaIndex (3,4,7),true,(19253/62500)⟩⟩, .regular ⟨.polynomial 52,[532, 77, 27, 24, 5, 549, 69],⟨areaIndex (0,3,7),true,(247927/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[526, 25, 63, 82, 65, 52, 39],⟨areaIndex (3,4,9),true,(6919/31250)⟩⟩, .regular ⟨.polynomial 110,[14, 1, 564, 69, 568, 2, 43],⟨areaIndex (0,1,4),true,(31/125)⟩⟩,
   .regular ⟨.polynomial 96,[74, 6, 17, 555, 559, 84, 517],⟨areaIndex (2,3,8),true,(23659/200000)⟩⟩, .regular ⟨.polynomial 17,[553, 7, 59, 556, 21, 536, 33],⟨areaIndex (1,7,9),true,(332999/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(332999/1000000)⟩, ⟨areaIndex (2,3,8),true,(23659/200000)⟩, ⟨areaIndex (0,1,4),true,(31/125)⟩,
   ⟨areaIndex (3,4,9),true,(6919/31250)⟩, ⟨areaIndex (0,3,7),true,(247927/1000000)⟩, ⟨areaIndex (3,4,7),true,(19253/62500)⟩,
   ⟨areaIndex (3,5,7),true,(320181/1000000)⟩, ⟨areaIndex (4,5,8),true,(195967/1000000)⟩, ⟨areaIndex (3,8,9),true,(72551/500000)⟩,
   ⟨areaIndex (3,5,8),true,(263617/1000000)⟩, ⟨areaIndex (0,3,8),true,(221383/1000000)⟩, ⟨areaIndex (1,7,8),true,(35447/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 17,[554, 8, 60, 557, 22, 537, 38],⟨areaIndex (3,4,8),true,(64809/250000)⟩⟩, .regular ⟨.polynomial 85,[28, 59, 17, 555, 572, 6, 522],⟨areaIndex (0,4,7),true,(99701/500000)⟩⟩,
   .regular ⟨.polynomial 111,[31, 53, 556, 11, 74, 9, 45],⟨areaIndex (3,4,7),true,(157177/500000)⟩⟩, .regular ⟨.polynomial 19,[32, 35, 21, 14, 5, 540, 531],⟨areaIndex (4,7,8),true,(1857/12500)⟩⟩,
   .regular ⟨.polynomial 53,[27, 567, 20, 4, 575, 66, 532],⟨areaIndex (5,7,9),true,(91017/500000)⟩⟩, .regular ⟨.polynomial 20,[34, 534, 559, 13, 77, 537, 40],⟨areaIndex (1,8,9),true,(6529/25000)⟩⟩,
   .regular ⟨.polynomial 104,[20, 10, 78],⟨areaIndex (0,1,3),true,(149959/200000)⟩⟩, .regular ⟨.polynomial 57,[36, 528, 63],⟨areaIndex (1,4,5),false,(252687/500000)⟩⟩,
   .regular ⟨.polynomial 97,[80, 20, 14],⟨areaIndex (1,3,5),true,(855109/1000000)⟩⟩, .regular ⟨.polynomial 58,[566, 20, 546],⟨areaIndex (1,3,7),true,(81947/250000)⟩⟩,
   .regular ⟨.polynomial 59,[564, 21, 6],⟨areaIndex (1,4,8),true,(95837/250000)⟩⟩, .regular ⟨.polynomial 112,[565, 11, 71],⟨areaIndex (1,4,9),true,(375317/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(375317/500000)⟩, ⟨areaIndex (1,4,8),true,(95837/250000)⟩, ⟨areaIndex (1,3,7),true,(81947/250000)⟩,
   ⟨areaIndex (1,3,5),true,(855109/1000000)⟩, ⟨areaIndex (1,4,5),false,(252687/500000)⟩, ⟨areaIndex (0,1,3),true,(149959/200000)⟩,
   ⟨areaIndex (1,8,9),true,(6529/25000)⟩, ⟨areaIndex (5,7,9),true,(91017/500000)⟩, ⟨areaIndex (4,7,8),true,(1857/12500)⟩,
   ⟨areaIndex (3,4,7),true,(157177/500000)⟩, ⟨areaIndex (0,4,7),true,(99701/500000)⟩, ⟨areaIndex (3,4,8),true,(64809/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 78,[1, 531, 544],⟨areaIndex (1,8,9),false,(185887/500000)⟩⟩, .regular ⟨.polynomial 26,[25, 24, 64],⟨areaIndex (1,5,8),true,(127803/250000)⟩⟩,
   .regular ⟨.polynomial 89,[26, 14, 9],⟨areaIndex (1,5,9),true,(736547/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 28, 552],⟨areaIndex (2,3,7),true,(83527/250000)⟩⟩,
   .regular ⟨.polynomial 79,[557, 29, 67],⟨areaIndex (2,5,8),true,(363723/1000000)⟩⟩, .regular ⟨.polynomial 30,[24, 549, 547],⟨areaIndex (4,5,9),true,(381967/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 550, 547],⟨areaIndex (4,7,9),true,(2091/6250)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [16, 66] ⟨areaIndex (0,3,4),true,(199611/1000000)⟩,
   .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [2, 69] ⟨areaIndex (4,5,7),true,(224629/1000000)⟩, .support 64 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [71, 70] ⟨areaIndex (4,5,9),false,(505817/1000000)⟩,
   .regular ⟨.polynomial 33,[50],⟨areaIndex (3,4,5),false,(3153/12500)⟩⟩, .regular ⟨.polynomial 34,[43],⟨areaIndex (2,3,4),false,(602229/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(602229/1000000)⟩, ⟨areaIndex (3,4,5),false,(3153/12500)⟩, ⟨areaIndex (4,5,9),false,(505817/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(224629/1000000)⟩, ⟨areaIndex (0,3,4),true,(199611/1000000)⟩, ⟨areaIndex (4,7,9),true,(2091/6250)⟩,
   ⟨areaIndex (4,5,9),true,(381967/1000000)⟩, ⟨areaIndex (2,5,8),true,(363723/1000000)⟩, ⟨areaIndex (2,3,7),true,(83527/250000)⟩,
   ⟨areaIndex (1,5,9),true,(736547/1000000)⟩, ⟨areaIndex (1,5,8),true,(127803/250000)⟩, ⟨areaIndex (1,8,9),false,(185887/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[552, 14, 28, 38, 552],⟨areaIndex (0,1,7),false,(76191/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[553, 15, 29, 39, 596, 546],⟨areaIndex (1,5,7),false,(306623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[71, 37, 58, 40, 6, 55, 25],⟨areaIndex (3,4,7),true,(163123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[72, 38, 59, 41, 43, 18, 36],⟨areaIndex (3,5,7),true,(333921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[555, 28, 591, 42, 65, 14, 558],⟨areaIndex (5,7,8),true,(77989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[551, 2, 583, 19, 548, 32],⟨areaIndex (4,7,9),false,(25191/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,8,9, false⟩,[552, 3, 584, 20, 17, 38, 562],⟨areaIndex (7,8,9),false,(33867/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,1, false⟩,[552, 3, 43, 21, 24, 602],⟨areaIndex (0,1,7),true,(19939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,3, false⟩,[553, 4, 44, 22, 560, 48],⟨areaIndex (0,3,7),false,(335563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,5, true⟩,[554, 5, 45, 23, 554],⟨areaIndex (3,5,7),false,(218287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[555, 6, 46, 24, 26, 11],⟨areaIndex (4,5,7),false,(28047/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[75, 572, 46, 592, 563, 10],⟨areaIndex (0,1,8),false,(547831/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(547831/1000000)⟩, ⟨areaIndex (4,5,7),false,(28047/100000)⟩, ⟨areaIndex (3,5,7),false,(218287/500000)⟩,
   ⟨areaIndex (0,3,7),false,(335563/1000000)⟩, ⟨areaIndex (0,1,7),true,(19939/100000)⟩, ⟨areaIndex (7,8,9),false,(33867/250000)⟩,
   ⟨areaIndex (4,7,9),false,(25191/62500)⟩, ⟨areaIndex (5,7,8),true,(77989/500000)⟩, ⟨areaIndex (3,5,7),true,(333921/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(163123/500000)⟩, ⟨areaIndex (1,5,7),false,(306623/1000000)⟩, ⟨areaIndex (0,1,7),false,(76191/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,0,7, true⟩,[76, 573, 47, 593, 4, 3],⟨areaIndex (0,7,8),false,(68353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,1,5, false⟩,[77, 574, 48, 594, 558, 11],⟨areaIndex (1,5,8),false,(1211/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[78, 575, 49, 595, 29, 10],⟨areaIndex (3,5,8),true,(135809/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[558, 20, 39, 593, 610, 606, 54],⟨areaIndex (0,5,7),true,(51741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[559, 21, 40, 594, 559],⟨areaIndex (1,4,7),false,(180563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[560, 22, 41, 595, 560],⟨areaIndex (1,7,9),false,(210281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[561, 574, 36, 31, 613, 609, 57],⟨areaIndex (0,5,8),true,(136207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[562, 575, 37, 32, 60, 25],⟨areaIndex (4,5,8),true,(198883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,7, true⟩,[20, 43, 587, 45, 585, 10, 9],⟨areaIndex (5,7,8),false,(3559/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[527, 17, 586, 29, 21, 22],⟨areaIndex (3,4,7),false,(82311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[528, 7, 29, 47, 22, 23],⟨areaIndex (3,4,8),false,(157539/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 577, 579, 3, 45, 7, 610],⟨areaIndex (0,7,8),true,(11449/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(11449/100000)⟩, ⟨areaIndex (3,4,8),false,(157539/500000)⟩, ⟨areaIndex (3,4,7),false,(82311/200000)⟩,
   ⟨areaIndex (5,7,8),false,(3559/20000)⟩, ⟨areaIndex (4,5,8),true,(198883/1000000)⟩, ⟨areaIndex (0,5,8),true,(136207/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(210281/500000)⟩, ⟨areaIndex (1,4,7),false,(180563/1000000)⟩, ⟨areaIndex (0,5,7),true,(51741/500000)⟩,
   ⟨areaIndex (3,5,8),true,(135809/500000)⟩, ⟨areaIndex (1,5,8),false,(1211/2000)⟩, ⟨areaIndex (0,7,8),false,(68353/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,9, false⟩,[26, 578, 580, 4, 36, 33],⟨areaIndex (1,8,9),true,(136717/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,7,9, false⟩,[27, 579, 581, 5, 30, 44],⟨areaIndex (7,8,9),true,(94981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, false⟩,[20, 0, 582, 46, 604, 8],⟨areaIndex (1,7,8),false,(202501/1000000)⟩⟩, .regular ⟨.polynomial 0,[588, 47],⟨areaIndex (1,3,4),true,(74841/100000)⟩⟩,
   .regular ⟨.polynomial 107,[20, 4, 63],⟨areaIndex (0,1,8),true,(113917/250000)⟩⟩, .regular ⟨.polynomial 107,[17, 5, 64],⟨areaIndex (0,1,7),false,(291553/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[44, 66, 26],⟨areaIndex (1,3,5),true,(883223/1000000)⟩⟩, .regular ⟨.polynomial 3,[609, 55, 36],⟨areaIndex (1,4,9),true,(760559/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[68, 67, 27],⟨areaIndex (1,5,8),true,(6491/12500)⟩⟩, .regular ⟨.polynomial 113,[594, 65, 7],⟨areaIndex (3,7,9),true,(333083/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 590, 588],⟨areaIndex (4,5,9),true,(384883/1000000)⟩⟩, .regular ⟨.polynomial 98,[7, 38, 18, 36, 13],⟨areaIndex (1,4,5),true,(14891/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(14891/50000)⟩, ⟨areaIndex (4,5,9),true,(384883/1000000)⟩, ⟨areaIndex (3,7,9),true,(333083/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(6491/12500)⟩, ⟨areaIndex (1,4,9),true,(760559/1000000)⟩, ⟨areaIndex (1,3,5),true,(883223/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(291553/1000000)⟩, ⟨areaIndex (0,1,8),true,(113917/250000)⟩, ⟨areaIndex (1,3,4),true,(74841/100000)⟩,
   ⟨areaIndex (1,7,8),false,(202501/1000000)⟩, ⟨areaIndex (7,8,9),true,(94981/1000000)⟩, ⟨areaIndex (1,8,9),true,(136717/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 114,[0, 592, 49, 1, 579],⟨areaIndex (4,5,8),true,(103311/500000)⟩⟩, .regular ⟨.polynomial 72,[632, 600, 628, 6, 53],⟨areaIndex (0,3,5),true,(89823/500000)⟩⟩,
   .regular ⟨.polynomial 73,[633, 3, 629, 47, 54],⟨areaIndex (0,5,9),true,(206367/1000000)⟩⟩, .regular ⟨.polynomial 94,[67, 617, 61, 53, 17],⟨areaIndex (0,1,7),true,(5371/25000)⟩⟩,
   .regular ⟨.polynomial 115,[0, 601, 16, 54, 13],⟨areaIndex (0,3,7),true,(283991/1000000)⟩⟩, .regular ⟨.polynomial 115,[1, 602, 17, 55, 32],⟨areaIndex (1,7,8),true,(171379/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[12, 21, 26, 0, 18],⟨areaIndex (1,5,7),false,(59651/200000)⟩⟩, .regular ⟨.polynomial 117,[2, 46, 27, 40, 33],⟨areaIndex (0,4,7),true,(223451/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[0, 605, 20, 41, 35],⟨areaIndex (4,7,8),true,(173239/1000000)⟩⟩, .regular ⟨.polynomial 119,[29, 11, 632, 41, 36],⟨areaIndex (5,7,9),true,(97631/500000)⟩⟩,
   .regular ⟨.polynomial 120,[30, 1, 22, 49, 25],⟨areaIndex (0,4,7),true,(15329/62500)⟩⟩, .regular ⟨.polynomial 74,[61, 50, 625, 43, 25],⟨areaIndex (1,5,7),true,(50873/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(50873/200000)⟩, ⟨areaIndex (0,4,7),true,(15329/62500)⟩, ⟨areaIndex (5,7,9),true,(97631/500000)⟩,
   ⟨areaIndex (4,7,8),true,(173239/1000000)⟩, ⟨areaIndex (0,4,7),true,(223451/1000000)⟩, ⟨areaIndex (1,5,7),false,(59651/200000)⟩,
   ⟨areaIndex (1,7,8),true,(171379/1000000)⟩, ⟨areaIndex (0,3,7),true,(283991/1000000)⟩, ⟨areaIndex (0,1,7),true,(5371/25000)⟩,
   ⟨areaIndex (0,5,9),true,(206367/1000000)⟩, ⟨areaIndex (0,3,5),true,(89823/500000)⟩, ⟨areaIndex (4,5,8),true,(103311/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 121,[626, 43, 6, 51, 5],⟨areaIndex (4,7,8),true,(177709/1000000)⟩⟩, .regular ⟨.polynomial 109,[20, 610, 25, 630, 22],⟨areaIndex (0,3,8),true,(261849/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[31, 8, 26, 17, 29],⟨areaIndex (0,1,8),true,(465273/1000000)⟩⟩, .regular ⟨.polynomial 123,[0, 605, 32, 26, 37],⟨areaIndex (0,8,9),true,(132971/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[28, 27, 0, 10, 40],⟨areaIndex (7,8,9),true,(98741/1000000)⟩⟩, .regular ⟨.polynomial 125,[34, 4, 29, 16, 32],⟨areaIndex (0,4,8),true,(268959/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[35, 1, 30, 608, 33],⟨areaIndex (0,8,9),true,(135413/1000000)⟩⟩, .regular ⟨.polynomial 50,[636, 2, 30, 616, 28],⟨areaIndex (3,8,9),true,(170923/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[7, 610, 612, 51, 49],⟨areaIndex (4,5,8),true,(229079/1000000)⟩⟩, .regular ⟨.polynomial 128,[25, 611, 66, 613, 59],⟨areaIndex (1,8,9),true,(275259/1000000)⟩⟩,
   .regular ⟨.polynomial 129,[5, 20, 612, 17, 12, 8, 37],⟨areaIndex (0,3,9),true,(8366/15625)⟩⟩, .regular ⟨.polynomial 130,[6, 650, 613, 12, 13, 5, 38],⟨areaIndex (0,4,9),true,(118727/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(118727/250000)⟩, ⟨areaIndex (0,3,9),true,(8366/15625)⟩, ⟨areaIndex (1,8,9),true,(275259/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(229079/1000000)⟩, ⟨areaIndex (3,8,9),true,(170923/1000000)⟩, ⟨areaIndex (0,8,9),true,(135413/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(268959/1000000)⟩, ⟨areaIndex (7,8,9),true,(98741/1000000)⟩, ⟨areaIndex (0,8,9),true,(132971/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(465273/1000000)⟩, ⟨areaIndex (0,3,8),true,(261849/1000000)⟩, ⟨areaIndex (4,7,8),true,(177709/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 131,[3, 647, 614, 13, 616, 44, 47],⟨areaIndex (4,5,9),true,(393089/1000000)⟩⟩, .regular ⟨.polynomial 132,[33, 37, 639, 11, 75, 7, 49],⟨areaIndex (3,4,7),true,(90447/250000)⟩⟩,
   .regular ⟨.polynomial 95,[34, 649, 640, 3, 76, 2, 40],⟨areaIndex (0,1,9),true,(668357/1000000)⟩⟩, .regular ⟨.polynomial 133,[624, 658, 39, 32, 13, 15, 49],⟨areaIndex (0,3,7),true,(291287/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[28, 0, 655, 78, 659, 2, 54],⟨areaIndex (0,1,4),true,(345603/1000000)⟩⟩, .regular ⟨.polynomial 134,[7, 1, 10, 79, 2, 626, 53],⟨areaIndex (3,7,9),true,(340841/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[657, 0, 5, 2, 27, 4, 56],⟨areaIndex (0,4,9),true,(101179/200000)⟩⟩, .regular ⟨.polynomial 136,[2, 628, 645, 17, 20, 648, 44],⟨areaIndex (0,1,7),true,(251691/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[3, 629, 646, 18, 21, 649, 38],⟨areaIndex (3,4,8),true,(34/125)⟩⟩, .regular ⟨.polynomial 137,[22, 13, 656, 0, 2, 630, 63],⟨areaIndex (0,3,8),true,(283497/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[622, 0, 651],⟨areaIndex (0,1,8),false,(251991/500000)⟩⟩, .regular ⟨.polynomial 56,[0, 47, 29],⟨areaIndex (0,1,7),false,(218113/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(218113/1000000)⟩, ⟨areaIndex (0,1,8),false,(251991/500000)⟩, ⟨areaIndex (0,3,8),true,(283497/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(34/125)⟩, ⟨areaIndex (0,1,7),true,(251691/1000000)⟩, ⟨areaIndex (0,4,9),true,(101179/200000)⟩,
   ⟨areaIndex (3,7,9),true,(340841/1000000)⟩, ⟨areaIndex (0,1,4),true,(345603/1000000)⟩, ⟨areaIndex (0,3,7),true,(291287/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(668357/1000000)⟩, ⟨areaIndex (3,4,7),true,(90447/250000)⟩, ⟨areaIndex (4,5,9),true,(393089/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,1,7)) (low := (251691/1000000))
    (high := (218113/1000000)) hb51
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmmpmStage0
