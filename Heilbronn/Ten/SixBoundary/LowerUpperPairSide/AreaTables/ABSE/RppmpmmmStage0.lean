module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmmmStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (1,3,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164010139/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(413825327/500000000)⟩, ⟨areaIndex (1,5,9),false,(233978313841/250000000000)⟩, ⟨areaIndex (1,4,9),false,(424061/500000)⟩,
   ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (1,3,4),false,(424061/500000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(301919718937/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(401097050117/500000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(75939/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (413825327/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424061/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 1 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 0 4 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 4 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 2 3 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 0 3 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 0 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 7 0 1 3 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 9 0 1 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 0 2 3 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 9 1 3 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 1 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 0 1 3 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 0 1 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 8 9 0 2 3 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 8 9 2 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,1,3,4)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,1,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,1,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,2,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,4,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,1,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,9) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,2,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,4,8) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,3,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,4,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,5,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (3,4,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,5,9) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (3,7,9) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨0,3,5,7,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 4 2 3 5 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 7 2 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 8 0 1 3 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,3,7,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((1),[(0,4,8),(0,4,7)]), ((1023/1000),[(0,4,8)]), ((1023/1000),[(4,7,8)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 8) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation76 : Relation := .fan (1,3,4) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 4 0 3 7 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 4 1 3 7 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 7 8 1 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,3,4,5)

def clause81 : Clause := [(relation81.index facts false).getD []]

def terms82 : SignedPoly := [((1),[(0,4,7),(0,4,8)]), ((1023/1000),[(0,4,7)]), ((1023/1000),[(0,7,8)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation83 : Relation := .fan (2,5,8) 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 4 7 0 1 3 5

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 4 8 1 2 3 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 4 8 2 3 5 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,1,3,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,3,4,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (3,7,8,9)

def clause91 : Clause := [(relation91.index facts false).getD []]

def terms92 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms93 : SignedPoly := [((-1),[(1,2,4),(1,4,8)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,8)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation94 : Relation := .fan (1,3,5) 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 1 3 0 5 7 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 3 7 0 1 4 5

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 3 8 1 2 4 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 5 8 1 3 4 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (1,3,5,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (1,5,7,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (2,3,5,9)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (2,5,7,9)

def clause105 : Clause := [(relation105.index facts true).getD []]

def terms106 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause106 : Clause := [(terms106.index facts).getD []]

theorem clause106_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause106).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms106 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms106,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation107 : Relation := .fan (0,2,3) 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .fan (1,3,7) 8

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .fan (2,3,5) 8

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 0 3 2 4 8 9

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 0 4 5 7 8 9

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 0 7 2 3 4 5

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .six 0 7 2 3 4 9

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 0 8 1 3 4 7

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 0 9 1 3 4 7

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .six 0 9 1 3 7 8

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .six 0 9 2 3 5 7

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .six 1 3 0 2 7 9

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .six 1 3 4 5 7 9

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 3 7 2 4 8 9

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .six 3 8 0 1 4 7

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .six 3 8 1 4 7 9

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .six 5 9 1 3 4 7

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .six 5 9 1 3 7 8

def clause137 : Clause := [(relation137.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   clause92_holds S hs,
   clause93_holds S hs,
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   clause106_holds S hs,
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 17],⟨areaIndex (4,7,8),false,(15517/62500)⟩⟩, .regular ⟨.polynomial 1,[8, 33, 21],⟨areaIndex (1,3,7),false,(331061/500000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 38, 34],⟨areaIndex (3,4,7),false,(238061/500000)⟩⟩, .regular ⟨.polynomial 2,[56, 44, 53, 50, 13],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[60, 37, 59, 42, 10],⟨areaIndex (0,1,4),true,(8619/50000)⟩⟩, .regular ⟨.polynomial 4,[61, 37, 0, 41, 12],⟨areaIndex (0,1,7),true,(66403/500000)⟩⟩,
   .regular ⟨.polynomial 5,[46, 40, 45, 44, 11],⟨areaIndex (1,2,3),true,(106693/1000000)⟩⟩, .regular ⟨.polynomial 6,[63, 28, 55, 45, 13],⟨areaIndex (0,3,4),true,(130933/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 44, 4, 46, 21],⟨areaIndex (3,4,7),true,(144261/1000000)⟩⟩, .regular ⟨.polynomial 8,[57, 45, 5, 46, 22],⟨areaIndex (3,5,7),true,(132241/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 27, 6, 45, 8],⟨areaIndex (0,3,8),true,(115791/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 30, 49, 39, 14],⟨areaIndex (1,3,9),true,(28487/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(28487/250000)⟩, ⟨areaIndex (0,3,8),true,(115791/1000000)⟩, ⟨areaIndex (3,5,7),true,(132241/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(144261/1000000)⟩, ⟨areaIndex (0,3,4),true,(130933/1000000)⟩, ⟨areaIndex (1,2,3),true,(106693/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(66403/500000)⟩, ⟨areaIndex (0,1,4),true,(8619/50000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(238061/500000)⟩, ⟨areaIndex (1,3,7),false,(331061/500000)⟩, ⟨areaIndex (4,7,8),false,(15517/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50, 29, 47, 3, 10],⟨areaIndex (3,4,8),true,(5887/50000)⟩⟩, .regular ⟨.polynomial 12,[50, 30, 48, 3, 11],⟨areaIndex (3,5,8),true,(116051/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 32, 38, 35, 16],⟨areaIndex (4,5,9),true,(107507/1000000)⟩⟩, .regular ⟨.polynomial 14,[51, 41, 47, 45, 12],⟨areaIndex (1,2,7),true,(108993/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[54, 61, 37, 10, 49, 12, 22],⟨areaIndex (0,4,7),true,(98081/1000000)⟩⟩, .regular ⟨.polynomial 16,[55, 61, 38, 71, 50, 6, 23],⟨areaIndex (0,4,8),true,(109623/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[64, 6, 3, 74, 61, 56, 24],⟨areaIndex (0,4,9),true,(75947/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 7, 60, 57, 0, 55, 32],⟨areaIndex (4,7,9),true,(134127/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 15, 67, 60, 69, 58, 31],⟨areaIndex (1,4,9),true,(19981/62500)⟩⟩, .regular ⟨.polynomial 20,[37, 16, 62, 59, 68, 53, 26],⟨areaIndex (0,3,7),true,(163399/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[50, 16, 69, 6, 71, 58, 33],⟨areaIndex (1,7,9),true,(134107/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 48, 71, 7, 78, 53, 29],⟨areaIndex (0,2,7),true,(102067/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(102067/1000000)⟩, ⟨areaIndex (1,7,9),true,(134107/1000000)⟩, ⟨areaIndex (0,3,7),true,(163399/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(19981/62500)⟩, ⟨areaIndex (4,7,9),true,(134127/1000000)⟩, ⟨areaIndex (0,4,9),true,(75947/500000)⟩,
   ⟨areaIndex (0,4,8),true,(109623/1000000)⟩, ⟨areaIndex (0,4,7),true,(98081/1000000)⟩, ⟨areaIndex (1,2,7),true,(108993/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(107507/1000000)⟩, ⟨areaIndex (3,5,8),true,(116051/1000000)⟩, ⟨areaIndex (3,4,8),true,(5887/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[60, 73, 2, 63, 18, 52, 37],⟨areaIndex (2,7,9),true,(59847/500000)⟩⟩, .regular ⟨.polynomial 24,[78, 39, 53, 7, 74, 12, 33],⟨areaIndex (2,4,8),true,(138037/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 40, 43, 5, 61, 6, 27],⟨areaIndex (1,7,8),true,(49101/500000)⟩⟩, .regular ⟨.polynomial 26,[65, 69, 19, 0, 22, 44, 40],⟨areaIndex (4,7,8),true,(53057/500000)⟩⟩,
   .regular ⟨.polynomial 27,[66, 69, 20, 5, 23, 44, 41],⟨areaIndex (4,7,9),true,(36967/250000)⟩⟩, .regular ⟨.polynomial 28,[66, 70, 77, 6, 84, 45, 42],⟨areaIndex (5,7,9),true,(116937/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[83, 44, 22, 52, 82, 45, 33],⟨areaIndex (0,8,9),true,(31011/250000)⟩⟩, .regular ⟨.polynomial 30,[52, 53, 58, 46, 62, 45, 34],⟨areaIndex (5,8,9),true,(59891/500000)⟩⟩,
   .regular ⟨.polynomial 31,[45, 41, 70],⟨areaIndex (0,1,4),false,(395159/500000)⟩⟩, .regular ⟨.polynomial 32,[46, 27, 11],⟨areaIndex (1,3,7),false,(292137/500000)⟩⟩,
   .regular ⟨.polynomial 33,[28, 76, 7],⟨areaIndex (0,1,8),true,(40501/125000)⟩⟩, .regular ⟨.polynomial 34,[29, 76, 12],⟨areaIndex (0,1,9),true,(359913/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(359913/1000000)⟩, ⟨areaIndex (0,1,8),true,(40501/125000)⟩, ⟨areaIndex (1,3,7),false,(292137/500000)⟩,
   ⟨areaIndex (0,1,4),false,(395159/500000)⟩, ⟨areaIndex (5,8,9),true,(59891/500000)⟩, ⟨areaIndex (0,8,9),true,(31011/250000)⟩,
   ⟨areaIndex (5,7,9),true,(116937/1000000)⟩, ⟨areaIndex (4,7,9),true,(36967/250000)⟩, ⟨areaIndex (4,7,8),true,(53057/500000)⟩,
   ⟨areaIndex (1,7,8),true,(49101/500000)⟩, ⟨areaIndex (2,4,8),true,(138037/1000000)⟩, ⟨areaIndex (2,7,9),true,(59847/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[12, 19, 62],⟨areaIndex (0,2,4),true,(73287/250000)⟩⟩, .regular ⟨.polynomial 36,[13, 79, 60],⟨areaIndex (0,2,8),true,(288067/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 79, 13],⟨areaIndex (0,2,9),true,(314761/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 71, 65],⟨areaIndex (1,2,4),true,(294993/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[75, 13, 57],⟨areaIndex (1,3,7),true,(142101/500000)⟩⟩, .regular ⟨.polynomial 40,[73, 14, 13],⟨areaIndex (1,4,8),true,(74329/250000)⟩⟩,
   .regular ⟨.polynomial 41,[74, 19, 13],⟨areaIndex (1,4,9),true,(14999/40000)⟩⟩, .regular ⟨.polynomial 42,[72, 17, 30],⟨areaIndex (2,3,4),true,(348777/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 59, 58],⟨areaIndex (3,4,9),true,(15187/50000)⟩⟩, .regular ⟨.polynomial 44,[31, 60, 13],⟨areaIndex (3,5,9),true,(328833/1000000)⟩⟩,
   .support 45 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [62, 12] ⟨areaIndex (1,3,9),true,(29913/250000)⟩, .regular ⟨.polynomial 46,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(29913/250000)⟩, ⟨areaIndex (3,5,9),true,(328833/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(15187/50000)⟩, ⟨areaIndex (2,3,4),true,(348777/1000000)⟩, ⟨areaIndex (1,4,9),true,(14999/40000)⟩,
   ⟨areaIndex (1,4,8),true,(74329/250000)⟩, ⟨areaIndex (1,3,7),true,(142101/500000)⟩, ⟨areaIndex (1,2,4),true,(294993/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(314761/1000000)⟩, ⟨areaIndex (0,2,8),true,(288067/1000000)⟩, ⟨areaIndex (0,2,4),true,(73287/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[4],⟨areaIndex (2,4,5),false,(651223/1000000)⟩⟩, .regular ⟨.polynomial 47,[76],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,9, false⟩,[63, 9, 28, 44, 14, 3],⟨areaIndex (1,7,9),true,(6711/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[64, 10, 29, 45, 12, 90, 79],⟨areaIndex (2,7,9),true,(8229/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[65, 87, 41, 17, 13, 91, 80],⟨areaIndex (2,8,9),true,(116423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[65, 2, 94, 47, 45, 91, 8],⟨areaIndex (3,4,7),true,(224819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[65, 84, 32, 30, 100, 81, 75],⟨areaIndex (4,5,7),true,(31699/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[66, 84, 44, 17, 101, 82, 76],⟨areaIndex (4,5,8),true,(116949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[66, 4, 97, 32, 104, 87, 10],⟨areaIndex (3,5,7),true,(208221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[64, 3, 89, 16, 24, 66],⟨areaIndex (0,4,7),false,(252519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[65, 4, 90, 17, 51, 18],⟨areaIndex (1,2,7),true,(2211/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[66, 5, 91, 18, 66],⟨areaIndex (1,3,7),false,(530303/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(530303/1000000)⟩, ⟨areaIndex (1,2,7),true,(2211/20000)⟩, ⟨areaIndex (0,4,7),false,(252519/500000)⟩,
   ⟨areaIndex (3,5,7),true,(208221/1000000)⟩, ⟨areaIndex (4,5,8),true,(116949/1000000)⟩, ⟨areaIndex (4,5,7),true,(31699/250000)⟩,
   ⟨areaIndex (3,4,7),true,(224819/1000000)⟩, ⟨areaIndex (2,8,9),true,(116423/1000000)⟩, ⟨areaIndex (2,7,9),true,(8229/50000)⟩,
   ⟨areaIndex (1,7,9),true,(6711/50000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(651223/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[67, 6, 92, 19, 97, 93],⟨areaIndex (1,5,7),true,(126993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[68, 7, 93, 20, 14, 18],⟨areaIndex (1,7,9),true,(34693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[69, 8, 94, 21, 69],⟨areaIndex (3,4,7),false,(11773/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 80, 36, 98, 119, 41],⟨areaIndex (0,3,8),true,(150363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[4, 81, 37, 99, 102, 10],⟨areaIndex (3,4,8),true,(80567/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[5, 82, 38, 100, 102, 8],⟨areaIndex (3,5,8),true,(158223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[70, 36, 4, 5, 24, 10, 80],⟨areaIndex (4,7,8),true,(122079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 10, 92, 97, 124, 123, 122],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[20, 11, 93, 98, 20],⟨areaIndex (2,3,7),false,(605779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 86, 92, 98, 96, 90, 14],⟨areaIndex (4,5,8),true,(126743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[21, 15, 95, 96, 17, 84, 38],⟨areaIndex (7,8,9),true,(20277/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[72, 85, 86, 6, 124, 34, 32],⟨areaIndex (0,2,8),true,(175941/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(175941/500000)⟩, ⟨areaIndex (7,8,9),true,(20277/200000)⟩, ⟨areaIndex (4,5,8),true,(126743/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(605779/1000000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (4,7,8),true,(122079/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(158223/1000000)⟩, ⟨areaIndex (3,4,8),true,(80567/500000)⟩, ⟨areaIndex (0,3,8),true,(150363/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(11773/25000)⟩, ⟨areaIndex (1,7,9),true,(34693/250000)⟩, ⟨areaIndex (1,5,7),true,(126993/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[73, 86, 87, 7, 102, 98, 20],⟨areaIndex (2,7,8),true,(8409/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[74, 87, 88, 8, 16, 18, 43],⟨areaIndex (5,7,8),true,(13049/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[74, 42, 89, 8, 52, 119, 115],⟨areaIndex (0,7,8),true,(51641/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 92],⟨areaIndex (0,1,3),true,(175783/250000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 93],⟨areaIndex (0,2,3),true,(175783/250000)⟩⟩, .regular ⟨.polynomial 0,[94, 10],⟨areaIndex (1,3,4),true,(721929/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[95, 4],⟨areaIndex (1,3,5),true,(36517/50000)⟩⟩, .regular ⟨.polynomial 51,[96, 5],⟨areaIndex (2,3,5),true,(36517/50000)⟩⟩,
   .regular ⟨.polynomial 52,[93, 12, 39],⟨areaIndex (0,3,7),false,(441653/1000000)⟩⟩, .regular ⟨.polynomial 53,[57, 122, 29],⟨areaIndex (0,2,9),true,(359647/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 51, 97],⟨areaIndex (0,3,9),true,(367407/1000000)⟩⟩, .regular ⟨.polynomial 55,[24, 115, 109],⟨areaIndex (1,2,4),true,(5931/20000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(5931/20000)⟩, ⟨areaIndex (0,3,9),true,(367407/1000000)⟩, ⟨areaIndex (0,2,9),true,(359647/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(441653/1000000)⟩, ⟨areaIndex (2,3,5),true,(36517/50000)⟩, ⟨areaIndex (1,3,5),true,(36517/50000)⟩,
   ⟨areaIndex (1,3,4),true,(721929/1000000)⟩, ⟨areaIndex (0,2,3),true,(175783/250000)⟩, ⟨areaIndex (0,1,3),true,(175783/250000)⟩,
   ⟨areaIndex (0,7,8),true,(51641/500000)⟩, ⟨areaIndex (5,7,8),true,(13049/100000)⟩, ⟨areaIndex (2,7,8),true,(8409/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[116, 57, 17],⟨areaIndex (1,4,8),true,(313281/1000000)⟩⟩, .regular ⟨.polynomial 57,[114, 59, 20],⟨areaIndex (2,3,4),true,(392171/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[115, 13, 103],⟨areaIndex (2,3,7),true,(10017/31250)⟩⟩, .regular ⟨.polynomial 59,[113, 112, 32],⟨areaIndex (2,4,5),true,(78199/250000)⟩⟩,
   .regular ⟨.polynomial 60,[113, 36, 58],⟨areaIndex (2,5,9),true,(374517/1000000)⟩⟩, .regular ⟨.polynomial 61,[24, 104, 103],⟨areaIndex (3,4,9),true,(173567/500000)⟩⟩,
   .regular ⟨.polynomial 62,[24, 105, 58],⟨areaIndex (3,5,9),true,(74201/200000)⟩⟩, .regular ⟨.polynomial 63,[108, 106, 20],⟨areaIndex (3,7,9),true,(57477/200000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 138, 147, 84, 59],⟨areaIndex (0,3,5),true,(98147/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 134, 10, 138, 12],⟨areaIndex (0,5,9),true,(6127/62500)⟩⟩,
   .regular ⟨.polynomial 3,[18, 127, 149, 16, 100],⟨areaIndex (0,1,4),true,(176421/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 48, 134, 17, 100],⟨areaIndex (1,2,3),true,(120999/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(120999/1000000)⟩, ⟨areaIndex (0,1,4),true,(176421/1000000)⟩, ⟨areaIndex (0,5,9),true,(6127/62500)⟩,
   ⟨areaIndex (0,3,5),true,(98147/1000000)⟩, ⟨areaIndex (3,7,9),true,(57477/200000)⟩, ⟨areaIndex (3,5,9),true,(74201/200000)⟩,
   ⟨areaIndex (3,4,9),true,(173567/500000)⟩, ⟨areaIndex (2,5,9),true,(374517/1000000)⟩, ⟨areaIndex (2,4,5),true,(78199/250000)⟩,
   ⟨areaIndex (2,3,7),true,(10017/31250)⟩, ⟨areaIndex (2,3,4),true,(392171/1000000)⟩, ⟨areaIndex (1,4,8),true,(313281/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[17, 128, 55, 129, 103],⟨areaIndex (1,5,7),true,(65489/500000)⟩⟩, .regular ⟨.polynomial 67,[11, 8, 125, 9, 49],⟨areaIndex (2,4,9),true,(194007/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 133, 34, 2, 111],⟨areaIndex (2,3,8),true,(94931/1000000)⟩⟩, .regular ⟨.polynomial 6,[23, 120, 6, 21, 105],⟨areaIndex (0,3,4),true,(69099/500000)⟩⟩,
   .regular ⟨.polynomial 9,[24, 117, 78, 135, 40],⟨areaIndex (0,3,8),true,(37991/250000)⟩⟩, .regular ⟨.polynomial 10,[5, 11, 23, 129, 51],⟨areaIndex (1,3,9),true,(9461/62500)⟩⟩,
   .regular ⟨.polynomial 11,[24, 119, 137, 48, 42],⟨areaIndex (3,4,8),true,(10377/62500)⟩⟩, .regular ⟨.polynomial 12,[24, 120, 138, 46, 43],⟨areaIndex (3,5,8),true,(41149/250000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 14, 6, 125, 54],⟨areaIndex (4,5,9),true,(175623/1000000)⟩⟩, .regular ⟨.polynomial 70,[156, 126, 151, 25, 56],⟨areaIndex (0,3,5),true,(117579/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 132, 138, 19, 43],⟨areaIndex (1,2,7),true,(29857/250000)⟩⟩, .regular ⟨.polynomial 15,[29, 152, 128, 39, 140, 85, 113],⟨areaIndex (0,4,7),true,(107859/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(107859/1000000)⟩, ⟨areaIndex (1,2,7),true,(29857/250000)⟩, ⟨areaIndex (0,3,5),true,(117579/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(175623/1000000)⟩, ⟨areaIndex (3,5,8),true,(41149/250000)⟩, ⟨areaIndex (3,4,8),true,(10377/62500)⟩,
   ⟨areaIndex (1,3,9),true,(9461/62500)⟩, ⟨areaIndex (0,3,8),true,(37991/250000)⟩, ⟨areaIndex (0,3,4),true,(69099/500000)⟩,
   ⟨areaIndex (2,3,8),true,(94931/1000000)⟩, ⟨areaIndex (2,4,9),true,(194007/1000000)⟩, ⟨areaIndex (1,5,7),true,(65489/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[154, 6, 3, 32, 14, 30, 114],⟨areaIndex (0,4,9),true,(211321/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 7, 150, 31, 0, 68, 122],⟨areaIndex (4,7,9),true,(163007/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 15, 151, 32, 27, 142, 115],⟨areaIndex (0,3,7),true,(17923/100000)⟩⟩, .regular ⟨.polynomial 71,[20, 27, 22, 33, 139, 144, 63],⟨areaIndex (1,4,9),true,(434973/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 5, 23, 71, 140, 15, 64],⟨areaIndex (1,7,9),true,(179633/1000000)⟩⟩, .regular ⟨.polynomial 22,[37, 138, 7, 6, 168, 26, 119],⟨areaIndex (0,2,7),true,(110809/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[38, 44, 8, 29, 169, 11, 120],⟨areaIndex (0,4,8),true,(143419/1000000)⟩⟩, .regular ⟨.polynomial 24,[38, 129, 143, 0, 33, 12, 123],⟨areaIndex (2,4,8),true,(88813/500000)⟩⟩,
   .regular ⟨.polynomial 25,[75, 130, 133, 4, 151, 6, 117],⟨areaIndex (1,7,8),true,(118217/1000000)⟩⟩, .regular ⟨.polynomial 28,[38, 158, 11, 4, 172, 25, 130],⟨areaIndex (5,7,9),true,(32871/250000)⟩⟩,
   .regular ⟨.polynomial 30,[139, 65, 30, 133, 38, 132, 68],⟨areaIndex (5,8,9),true,(2337/15625)⟩⟩, .regular ⟨.polynomial 33,[51, 44, 2],⟨areaIndex (0,1,8),true,(376123/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(376123/1000000)⟩, ⟨areaIndex (5,8,9),true,(2337/15625)⟩, ⟨areaIndex (5,7,9),true,(32871/250000)⟩,
   ⟨areaIndex (1,7,8),true,(118217/1000000)⟩, ⟨areaIndex (2,4,8),true,(88813/500000)⟩, ⟨areaIndex (0,4,8),true,(143419/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(110809/1000000)⟩, ⟨areaIndex (1,7,9),true,(179633/1000000)⟩, ⟨areaIndex (1,4,9),true,(434973/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(17923/100000)⟩, ⟨areaIndex (4,7,9),true,(163007/1000000)⟩, ⟨areaIndex (0,4,9),true,(211321/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[6, 161, 68],⟨areaIndex (0,2,9),true,(368389/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 153, 147],⟨areaIndex (1,2,4),true,(76357/250000)⟩⟩,
   .regular ⟨.polynomial 39,[157, 5, 139],⟨areaIndex (1,3,7),true,(304217/1000000)⟩⟩, .regular ⟨.polynomial 40,[155, 6, 56],⟨areaIndex (1,4,8),true,(20831/62500)⟩⟩,
   .regular ⟨.polynomial 42,[25, 8, 21],⟨areaIndex (2,3,4),true,(438589/1000000)⟩⟩, .regular ⟨.polynomial 74,[26, 52, 142],⟨areaIndex (2,3,7),true,(12899/40000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 141, 140],⟨areaIndex (3,4,9),true,(11001/31250)⟩⟩, .regular ⟨.polynomial 44,[23, 142, 8],⟨areaIndex (3,5,9),true,(101791/250000)⟩⟩,
   .support 75 ⟨areaIndex (0,4,8), areaIndex (0,4,7), areaIndex (4,7,8), (1023/1000)⟩ [127, 70] ⟨areaIndex (0,4,8),false,(9807/20000)⟩, .regular ⟨.polynomial 46,[49],⟨areaIndex (3,4,5),false,(13483/50000)⟩⟩,
   .regular ⟨.polynomial 47,[5],⟨areaIndex (2,4,5),false,(561411/1000000)⟩⟩, .regular ⟨.polynomial 47,[43],⟨areaIndex (2,3,4),false,(171801/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(171801/250000)⟩, ⟨areaIndex (2,4,5),false,(561411/1000000)⟩, ⟨areaIndex (3,4,5),false,(13483/50000)⟩,
   ⟨areaIndex (0,4,8),false,(9807/20000)⟩, ⟨areaIndex (3,5,9),true,(101791/250000)⟩, ⟨areaIndex (3,4,9),true,(11001/31250)⟩,
   ⟨areaIndex (2,3,7),true,(12899/40000)⟩, ⟨areaIndex (2,3,4),true,(438589/1000000)⟩, ⟨areaIndex (1,4,8),true,(20831/62500)⟩,
   ⟨areaIndex (1,3,7),true,(304217/1000000)⟩, ⟨areaIndex (1,2,4),true,(76357/250000)⟩, ⟨areaIndex (0,2,9),true,(368389/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[145, 9, 21, 64, 11, 171, 160],⟨areaIndex (2,7,9),true,(3763/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[146, 168, 32, 13, 56, 37],⟨areaIndex (2,3,8),true,(95151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[147, 169, 33, 14, 13, 173, 162],⟨areaIndex (2,8,9),true,(122087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[147, 22, 176, 67, 35, 57, 8],⟨areaIndex (3,4,7),true,(247087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[147, 10, 25, 22, 182, 48, 157],⟨areaIndex (4,5,7),true,(68403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[148, 3, 36, 65, 183, 49, 158],⟨areaIndex (4,5,8),true,(130141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[148, 5, 179, 24, 32, 58, 10],⟨areaIndex (3,5,7),true,(245929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[146, 3, 171, 16, 152, 39],⟨areaIndex (0,3,7),false,(418537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[147, 4, 172, 17, 195, 34, 186],⟨areaIndex (0,5,7),true,(19139/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[148, 5, 173, 18, 45, 19],⟨areaIndex (1,2,7),true,(122823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[149, 6, 174, 19, 149],⟨areaIndex (1,3,7),false,(101607/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[150, 7, 175, 20, 64, 176],⟨areaIndex (1,5,7),true,(67281/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(67281/500000)⟩, ⟨areaIndex (1,3,7),false,(101607/200000)⟩, ⟨areaIndex (1,2,7),true,(122823/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19139/200000)⟩, ⟨areaIndex (0,3,7),false,(418537/1000000)⟩, ⟨areaIndex (3,5,7),true,(245929/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(130141/1000000)⟩, ⟨areaIndex (4,5,7),true,(68403/500000)⟩, ⟨areaIndex (3,4,7),true,(247087/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(122087/1000000)⟩, ⟨areaIndex (2,3,8),true,(95151/1000000)⟩, ⟨areaIndex (2,7,9),true,(3763/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[151, 8, 176, 21, 151],⟨areaIndex (3,4,7),false,(90181/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[2, 162, 28, 180, 69, 34],⟨areaIndex (0,3,8),true,(161523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,7, true⟩,[3, 163, 29, 181, 78, 6],⟨areaIndex (0,7,8),false,(236999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[4, 164, 30, 182, 69, 11],⟨areaIndex (3,4,8),true,(88693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[5, 165, 31, 183, 69, 9],⟨areaIndex (3,5,8),true,(89357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[153, 31, 36, 5, 25, 11, 163],⟨areaIndex (4,7,8),true,(133887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[102, 11, 175, 24, 207, 74, 205],⟨areaIndex (0,1,7),true,(3889/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[103, 12, 176, 25, 103],⟨areaIndex (2,3,7),false,(568071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 169, 79, 18, 64, 173, 15],⟨areaIndex (4,5,8),true,(426/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[22, 16, 178, 179, 18, 167, 34],⟨areaIndex (7,8,9),true,(54729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[155, 168, 169, 6, 28, 180, 21],⟨areaIndex (2,7,8),true,(148071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[156, 169, 170, 7, 16, 18, 37],⟨areaIndex (5,7,8),true,(147533/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(147533/1000000)⟩, ⟨areaIndex (2,7,8),true,(148071/1000000)⟩, ⟨areaIndex (7,8,9),true,(54729/500000)⟩,
   ⟨areaIndex (4,5,8),true,(426/3125)⟩, ⟨areaIndex (2,3,7),false,(568071/1000000)⟩, ⟨areaIndex (0,1,7),true,(3889/25000)⟩,
   ⟨areaIndex (4,7,8),true,(133887/1000000)⟩, ⟨areaIndex (3,5,8),true,(89357/500000)⟩, ⟨areaIndex (3,4,8),true,(88693/500000)⟩,
   ⟨areaIndex (0,7,8),false,(236999/1000000)⟩, ⟨areaIndex (0,3,8),true,(161523/1000000)⟩, ⟨areaIndex (3,4,7),false,(90181/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[156, 37, 171, 7, 45, 15, 197],⟨areaIndex (0,7,8),true,(109033/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 174],⟨areaIndex (0,1,3),true,(708883/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 175],⟨areaIndex (0,2,3),true,(708883/1000000)⟩⟩, .regular ⟨.polynomial 0,[176, 9],⟨areaIndex (1,3,4),true,(733737/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[177, 4],⟨areaIndex (1,3,5),true,(747383/1000000)⟩⟩, .regular ⟨.polynomial 51,[178, 5],⟨areaIndex (2,3,5),true,(747383/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[48, 203, 29],⟨areaIndex (0,2,9),true,(391959/1000000)⟩⟩, .regular ⟨.polynomial 55,[21, 195, 189],⟨areaIndex (1,2,4),true,(308823/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[171, 199, 16],⟨areaIndex (1,4,8),false,(72217/125000)⟩⟩, .regular ⟨.polynomial 56,[197, 48, 15],⟨areaIndex (1,4,8),true,(21569/62500)⟩⟩,
   .regular ⟨.polynomial 58,[32, 11, 183],⟨areaIndex (2,3,7),true,(168111/500000)⟩⟩, .regular ⟨.polynomial 59,[193, 192, 30],⟨areaIndex (2,4,5),true,(161403/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(161403/500000)⟩, ⟨areaIndex (2,3,7),true,(168111/500000)⟩, ⟨areaIndex (1,4,8),true,(21569/62500)⟩,
   ⟨areaIndex (1,4,8),false,(72217/125000)⟩, ⟨areaIndex (1,2,4),true,(308823/1000000)⟩, ⟨areaIndex (0,2,9),true,(391959/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(747383/1000000)⟩, ⟨areaIndex (1,3,5),true,(747383/1000000)⟩, ⟨areaIndex (1,3,4),true,(733737/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(708883/1000000)⟩, ⟨areaIndex (0,1,3),true,(708883/1000000)⟩, ⟨areaIndex (0,7,8),true,(109033/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 60,[193, 35, 50],⟨areaIndex (2,5,9),true,(206317/500000)⟩⟩, .regular ⟨.polynomial 61,[21, 184, 183],⟨areaIndex (3,4,9),true,(181693/500000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 185, 51],⟨areaIndex (3,5,9),true,(210641/500000)⟩⟩, .regular ⟨.polynomial 63,[188, 186, 17],⟨areaIndex (3,7,9),true,(147729/500000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 205, 227, 12, 178],⟨areaIndex (0,1,4),true,(178421/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 71, 212, 13, 178],⟨areaIndex (1,2,3),true,(135577/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 209, 28, 0, 187],⟨areaIndex (2,3,8),true,(49873/500000)⟩⟩, .regular ⟨.polynomial 6,[17, 196, 69, 15, 181],⟨areaIndex (0,3,4),true,(77189/500000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 193, 65, 211, 33],⟨areaIndex (0,3,8),true,(10161/62500)⟩⟩, .regular ⟨.polynomial 10,[3, 7, 17, 205, 45],⟨areaIndex (1,3,9),true,(42747/250000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 195, 213, 42, 35],⟨areaIndex (3,4,8),true,(179547/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 196, 214, 40, 36],⟨areaIndex (3,5,8),true,(181833/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(181833/1000000)⟩, ⟨areaIndex (3,4,8),true,(179547/1000000)⟩, ⟨areaIndex (1,3,9),true,(42747/250000)⟩,
   ⟨areaIndex (0,3,8),true,(10161/62500)⟩, ⟨areaIndex (0,3,4),true,(77189/500000)⟩, ⟨areaIndex (2,3,8),true,(49873/500000)⟩,
   ⟨areaIndex (1,2,3),true,(135577/1000000)⟩, ⟨areaIndex (0,1,4),true,(178421/1000000)⟩, ⟨areaIndex (3,7,9),true,(147729/500000)⟩,
   ⟨areaIndex (3,5,9),true,(210641/500000)⟩, ⟨areaIndex (3,4,9),true,(181693/500000)⟩, ⟨areaIndex (2,5,9),true,(206317/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 70,[231, 201, 226, 18, 49],⟨areaIndex (0,3,5),true,(34803/250000)⟩⟩, .regular ⟨.polynomial 14,[58, 207, 213, 14, 36],⟨areaIndex (1,2,7),true,(132091/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[59, 45, 214, 43, 37],⟨areaIndex (1,5,7),true,(143023/1000000)⟩⟩, .regular ⟨.polynomial 78,[200, 10, 26, 23, 6, 215, 18],⟨areaIndex (0,3,7),true,(38673/200000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 2, 15, 61, 212, 1, 136],⟨areaIndex (1,7,9),true,(10721/50000)⟩⟩, .regular ⟨.polynomial 79,[62, 69, 202, 21, 220, 211, 53],⟨areaIndex (1,7,8),true,(33253/250000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 211, 5, 4, 241, 19, 192],⟨areaIndex (0,2,7),true,(117239/1000000)⟩⟩, .regular ⟨.polynomial 73,[29, 34, 6, 21, 242, 8, 193],⟨areaIndex (0,4,8),true,(163687/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 202, 216, 0, 25, 9, 196],⟨areaIndex (2,4,8),true,(194411/1000000)⟩⟩, .regular ⟨.polynomial 80,[29, 33, 210, 3, 222, 206, 195],⟨areaIndex (4,7,8),true,(5467/40000)⟩⟩,
   .regular ⟨.polynomial 28,[29, 231, 9, 5, 245, 18, 203],⟨areaIndex (5,7,9),true,(144051/1000000)⟩⟩, .regular ⟨.polynomial 30,[212, 56, 23, 206, 29, 205, 59],⟨areaIndex (5,8,9),true,(161351/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(161351/1000000)⟩, ⟨areaIndex (5,7,9),true,(144051/1000000)⟩, ⟨areaIndex (4,7,8),true,(5467/40000)⟩,
   ⟨areaIndex (2,4,8),true,(194411/1000000)⟩, ⟨areaIndex (0,4,8),true,(163687/1000000)⟩, ⟨areaIndex (0,2,7),true,(117239/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(33253/250000)⟩, ⟨areaIndex (1,7,9),true,(10721/50000)⟩, ⟨areaIndex (0,3,7),true,(38673/200000)⟩,
   ⟨areaIndex (1,5,7),true,(143023/1000000)⟩, ⟨areaIndex (1,2,7),true,(132091/1000000)⟩, ⟨areaIndex (0,3,5),true,(34803/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[41, 35, 6],⟨areaIndex (0,1,8),true,(79521/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 234, 60],⟨areaIndex (0,2,9),true,(398389/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 226, 220],⟨areaIndex (1,2,4),true,(318091/1000000)⟩⟩, .regular ⟨.polynomial 81,[35, 201, 65],⟨areaIndex (1,4,5),false,(521799/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[231, 10, 213],⟨areaIndex (1,3,7),true,(79753/250000)⟩⟩, .regular ⟨.polynomial 40,[229, 11, 7],⟨areaIndex (1,4,8),true,(362687/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 9, 19],⟨areaIndex (2,3,4),true,(59213/125000)⟩⟩, .regular ⟨.polynomial 74,[24, 44, 216],⟨areaIndex (2,3,7),true,(340817/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 215, 214],⟨areaIndex (3,4,9),true,(365547/1000000)⟩⟩, .regular ⟨.polynomial 44,[21, 216, 9],⟨areaIndex (3,5,9),true,(54523/125000)⟩⟩,
   .support 82 ⟨areaIndex (0,4,7), areaIndex (0,4,8), areaIndex (0,7,8), (1023/1000)⟩ [55, 73] ⟨areaIndex (0,4,7),false,(455177/1000000)⟩, .support 75 ⟨areaIndex (0,4,8), areaIndex (0,4,7), areaIndex (4,7,8), (1023/1000)⟩ [202, 0] ⟨areaIndex (0,4,8),false,(111823/250000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(111823/250000)⟩, ⟨areaIndex (0,4,7),false,(455177/1000000)⟩, ⟨areaIndex (3,5,9),true,(54523/125000)⟩,
   ⟨areaIndex (3,4,9),true,(365547/1000000)⟩, ⟨areaIndex (2,3,7),true,(340817/1000000)⟩, ⟨areaIndex (2,3,4),true,(59213/125000)⟩,
   ⟨areaIndex (1,4,8),true,(362687/1000000)⟩, ⟨areaIndex (1,3,7),true,(79753/250000)⟩, ⟨areaIndex (1,4,5),false,(521799/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(318091/1000000)⟩, ⟨areaIndex (0,2,9),true,(398389/1000000)⟩, ⟨areaIndex (0,1,8),true,(79521/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[42],⟨areaIndex (3,4,5),false,(252617/1000000)⟩⟩, .regular ⟨.polynomial 47,[6],⟨areaIndex (2,4,5),false,(65787/125000)⟩⟩,
   .regular ⟨.polynomial 47,[38],⟨areaIndex (2,3,4),false,(338597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[220, 10, 23, 56, 13, 246, 235],⟨areaIndex (2,7,9),true,(203647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[221, 243, 31, 15, 49, 34],⟨areaIndex (2,3,8),true,(24977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[222, 244, 32, 16, 15, 248, 237],⟨areaIndex (2,8,9),true,(15657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[222, 25, 251, 59, 34, 50, 9],⟨areaIndex (3,4,7),true,(262493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[222, 11, 27, 24, 257, 43, 232],⟨areaIndex (4,5,7),true,(142413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[222, 4, 253, 25, 31, 50, 10],⟨areaIndex (3,5,7),true,(135439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[220, 2, 245, 16, 226, 37],⟨areaIndex (0,3,7),false,(394681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[221, 3, 246, 17, 269, 33, 260],⟨areaIndex (0,5,7),true,(98067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[222, 4, 247, 18, 41, 20],⟨areaIndex (1,2,7),true,(134513/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(134513/1000000)⟩, ⟨areaIndex (0,5,7),true,(98067/1000000)⟩, ⟨areaIndex (0,3,7),false,(394681/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(135439/500000)⟩, ⟨areaIndex (4,5,7),true,(142413/1000000)⟩, ⟨areaIndex (3,4,7),true,(262493/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(15657/125000)⟩, ⟨areaIndex (2,3,8),true,(24977/250000)⟩, ⟨areaIndex (2,7,9),true,(203647/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(338597/500000)⟩, ⟨areaIndex (2,4,5),false,(65787/125000)⟩, ⟨areaIndex (3,4,5),false,(252617/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[223, 5, 248, 19, 223],⟨areaIndex (1,3,7),false,(492629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[224, 6, 249, 20, 224],⟨areaIndex (3,4,7),false,(43611/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[1, 235, 32, 253, 60, 34],⟨areaIndex (0,3,8),true,(170329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,7, true⟩,[2, 236, 33, 254, 68, 5],⟨areaIndex (0,7,8),false,(27037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[3, 237, 34, 255, 25, 13, 246],⟨areaIndex (2,4,8),false,(171951/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[4, 238, 35, 256, 61, 10],⟨areaIndex (3,4,8),true,(188071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[5, 239, 36, 257, 61, 9],⟨areaIndex (3,5,8),true,(19223/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[227, 32, 38, 40, 25, 70, 237],⟨areaIndex (4,7,8),true,(144433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[176, 11, 249, 24, 281, 66, 279],⟨areaIndex (0,1,7),true,(3123/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[177, 12, 250, 25, 177],⟨areaIndex (2,3,7),false,(271561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 243, 71, 17, 58, 247, 14],⟨areaIndex (4,5,8),true,(141439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[21, 15, 252, 253, 17, 241, 35],⟨areaIndex (7,8,9),true,(56903/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(56903/500000)⟩, ⟨areaIndex (4,5,8),true,(141439/1000000)⟩, ⟨areaIndex (2,3,7),false,(271561/500000)⟩,
   ⟨areaIndex (0,1,7),true,(3123/20000)⟩, ⟨areaIndex (4,7,8),true,(144433/1000000)⟩, ⟨areaIndex (3,5,8),true,(19223/100000)⟩,
   ⟨areaIndex (3,4,8),true,(188071/1000000)⟩, ⟨areaIndex (2,4,8),false,(171951/500000)⟩, ⟨areaIndex (0,7,8),false,(27037/125000)⟩,
   ⟨areaIndex (0,3,8),true,(170329/1000000)⟩, ⟨areaIndex (3,4,7),false,(43611/100000)⟩, ⟨areaIndex (1,3,7),false,(492629/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[229, 242, 243, 6, 28, 254, 20],⟨areaIndex (2,7,8),true,(156193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[230, 243, 244, 7, 16, 17, 38],⟨areaIndex (5,7,8),true,(160071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[230, 38, 245, 7, 46, 15, 271],⟨areaIndex (0,7,8),true,(56661/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 248],⟨areaIndex (0,1,3),true,(178293/250000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 249],⟨areaIndex (0,2,3),true,(178293/250000)⟩⟩, .regular ⟨.polynomial 0,[250, 9],⟨areaIndex (1,3,4),true,(744283/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[251, 4],⟨areaIndex (1,3,5),true,(759921/1000000)⟩⟩, .regular ⟨.polynomial 51,[252, 5],⟨areaIndex (2,3,5),true,(759921/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[49, 277, 28],⟨areaIndex (0,2,9),true,(206943/500000)⟩⟩, .regular ⟨.polynomial 55,[21, 269, 263],⟨areaIndex (1,2,4),true,(320513/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[245, 273, 16],⟨areaIndex (1,4,8),false,(567051/1000000)⟩⟩, .regular ⟨.polynomial 56,[271, 53, 15],⟨areaIndex (1,4,8),true,(74089/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(74089/200000)⟩, ⟨areaIndex (1,4,8),false,(567051/1000000)⟩, ⟨areaIndex (1,2,4),true,(320513/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(206943/500000)⟩, ⟨areaIndex (2,3,5),true,(759921/1000000)⟩, ⟨areaIndex (1,3,5),true,(759921/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(744283/1000000)⟩, ⟨areaIndex (0,2,3),true,(178293/250000)⟩, ⟨areaIndex (0,1,3),true,(178293/250000)⟩,
   ⟨areaIndex (0,7,8),true,(56661/500000)⟩, ⟨areaIndex (5,7,8),true,(160071/1000000)⟩, ⟨areaIndex (2,7,8),true,(156193/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 58,[31, 11, 257],⟨areaIndex (2,3,7),true,(349101/1000000)⟩⟩, .regular ⟨.polynomial 59,[267, 266, 29],⟨areaIndex (2,4,5),true,(328413/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[267, 13, 12],⟨areaIndex (2,5,8),true,(25579/62500)⟩⟩, .regular ⟨.polynomial 60,[268, 35, 52],⟨areaIndex (2,5,9),true,(220349/500000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 259, 52],⟨areaIndex (3,5,9),true,(446581/1000000)⟩⟩, .regular ⟨.polynomial 63,[262, 260, 17],⟨areaIndex (3,7,9),true,(149903/500000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 279, 301, 12, 252],⟨areaIndex (0,1,4),true,(45019/250000)⟩⟩, .regular ⟨.polynomial 5,[9, 69, 286, 13, 252],⟨areaIndex (1,2,3),true,(146231/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 283, 29, 0, 261],⟨areaIndex (2,3,8),true,(1619/15625)⟩⟩, .regular ⟨.polynomial 6,[17, 270, 68, 15, 255],⟨areaIndex (0,3,4),true,(43093/250000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 267, 66, 285, 33],⟨areaIndex (0,3,8),true,(85569/500000)⟩⟩, .regular ⟨.polynomial 11,[17, 268, 286, 40, 34],⟨areaIndex (3,4,8),true,(95031/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(95031/500000)⟩, ⟨areaIndex (0,3,8),true,(85569/500000)⟩, ⟨areaIndex (0,3,4),true,(43093/250000)⟩,
   ⟨areaIndex (2,3,8),true,(1619/15625)⟩, ⟨areaIndex (1,2,3),true,(146231/1000000)⟩, ⟨areaIndex (0,1,4),true,(45019/250000)⟩,
   ⟨areaIndex (3,7,9),true,(149903/500000)⟩, ⟨areaIndex (3,5,9),true,(446581/1000000)⟩, ⟨areaIndex (2,5,9),true,(220349/500000)⟩,
   ⟨areaIndex (2,5,8),true,(25579/62500)⟩, ⟨areaIndex (2,4,5),true,(328413/1000000)⟩, ⟨areaIndex (2,3,7),true,(349101/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 84,[307, 273, 298, 17, 56],⟨areaIndex (0,3,5),true,(30403/200000)⟩⟩, .regular ⟨.polynomial 14,[56, 279, 285, 12, 35],⟨areaIndex (1,2,7),true,(71237/500000)⟩⟩,
   .regular ⟨.polynomial 77,[57, 42, 286, 41, 36],⟨areaIndex (1,5,7),true,(80969/500000)⟩⟩, .regular ⟨.polynomial 85,[6, 269, 45, 3, 34],⟨areaIndex (3,8,9),true,(24311/250000)⟩⟩,
   .regular ⟨.polynomial 78,[273, 9, 25, 22, 5, 288, 17],⟨areaIndex (0,3,7),true,(103171/500000)⟩⟩, .regular ⟨.polynomial 72,[12, 3, 13, 60, 285, 2, 209],⟨areaIndex (1,7,9),true,(241757/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[61, 69, 275, 20, 293, 284, 51],⟨areaIndex (1,7,8),true,(148371/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 284, 6, 5, 314, 18, 265],⟨areaIndex (0,2,7),true,(4887/40000)⟩⟩,
   .regular ⟨.polynomial 86,[28, 48, 7, 292, 315, 49, 266],⟨areaIndex (0,4,7),true,(142121/1000000)⟩⟩, .regular ⟨.polynomial 73,[29, 34, 8, 21, 316, 9, 267],⟨areaIndex (0,4,8),true,(44341/250000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 276, 290, 0, 25, 10, 41],⟨areaIndex (0,3,9),true,(469563/1000000)⟩⟩, .regular ⟨.polynomial 24,[30, 277, 291, 1, 26, 11, 271],⟨areaIndex (2,4,8),true,(20719/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(20719/100000)⟩, ⟨areaIndex (0,3,9),true,(469563/1000000)⟩, ⟨areaIndex (0,4,8),true,(44341/250000)⟩,
   ⟨areaIndex (0,4,7),true,(142121/1000000)⟩, ⟨areaIndex (0,2,7),true,(4887/40000)⟩, ⟨areaIndex (1,7,8),true,(148371/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(241757/1000000)⟩, ⟨areaIndex (0,3,7),true,(103171/500000)⟩, ⟨areaIndex (3,8,9),true,(24311/250000)⟩,
   ⟨areaIndex (1,5,7),true,(80969/500000)⟩, ⟨areaIndex (1,2,7),true,(71237/500000)⟩, ⟨areaIndex (0,3,5),true,(30403/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 87,[16, 278, 292, 24, 303, 12, 43],⟨areaIndex (1,3,9),true,(2389/12500)⟩⟩, .regular ⟨.polynomial 88,[29, 279, 21, 13, 293, 38, 44],⟨areaIndex (3,5,9),true,(121827/250000)⟩⟩,
   .regular ⟨.polynomial 80,[32, 36, 287, 7, 299, 283, 272],⟨areaIndex (4,7,8),true,(9323/62500)⟩⟩, .regular ⟨.polynomial 28,[32, 308, 14, 9, 322, 21, 280],⟨areaIndex (5,7,9),true,(19209/125000)⟩⟩,
   .regular ⟨.polynomial 30,[289, 58, 26, 12, 32, 282, 61],⟨areaIndex (5,8,9),true,(84361/500000)⟩⟩, .regular ⟨.polynomial 89,[282, 18, 304],⟨areaIndex (0,1,8),false,(616341/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 39, 11],⟨areaIndex (0,1,8),true,(417843/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 10, 297],⟨areaIndex (0,2,4),true,(22331/62500)⟩⟩,
   .regular ⟨.polynomial 37,[12, 313, 64],⟨areaIndex (0,2,9),true,(209411/500000)⟩⟩, .regular ⟨.polynomial 38,[19, 305, 299],⟨areaIndex (1,2,4),true,(164237/500000)⟩⟩,
   .regular ⟨.polynomial 81,[40, 280, 69],⟨areaIndex (1,4,5),false,(49421/100000)⟩⟩, .regular ⟨.polynomial 90,[282, 310, 23],⟨areaIndex (1,4,8),false,(28253/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(28253/50000)⟩, ⟨areaIndex (1,4,5),false,(49421/100000)⟩, ⟨areaIndex (1,2,4),true,(164237/500000)⟩,
   ⟨areaIndex (0,2,9),true,(209411/500000)⟩, ⟨areaIndex (0,2,4),true,(22331/62500)⟩, ⟨areaIndex (0,1,8),true,(417843/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(616341/1000000)⟩, ⟨areaIndex (5,8,9),true,(84361/500000)⟩, ⟨areaIndex (5,7,9),true,(19209/125000)⟩,
   ⟨areaIndex (4,7,8),true,(9323/62500)⟩, ⟨areaIndex (3,5,9),true,(121827/250000)⟩, ⟨areaIndex (1,3,9),true,(2389/12500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[311, 17, 293],⟨areaIndex (1,3,7),true,(334371/1000000)⟩⟩, .regular ⟨.polynomial 40,[309, 18, 10],⟨areaIndex (1,4,8),true,(390539/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[29, 49, 295],⟨areaIndex (2,3,7),true,(352809/1000000)⟩⟩, .regular ⟨.polynomial 91,[296, 23, 51],⟨areaIndex (3,7,9),true,(6081/20000)⟩⟩,
   .support 92 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 4] ⟨areaIndex (0,1,4),true,(46761/250000)⟩, .support 82 ⟨areaIndex (0,4,7), areaIndex (0,4,8), areaIndex (0,7,8), (1023/1000)⟩ [61, 77] ⟨areaIndex (0,4,7),false,(192173/500000)⟩,
   .support 75 ⟨areaIndex (0,4,8), areaIndex (0,4,7), areaIndex (4,7,8), (1023/1000)⟩ [281, 0] ⟨areaIndex (0,4,8),false,(99421/250000)⟩, .support 93 ⟨areaIndex (1,2,4), areaIndex (1,4,8), areaIndex (1,2,8), (1023/1000)⟩ [9, 7] ⟨areaIndex (1,2,8),true,(147039/1000000)⟩,
   .regular ⟨.polynomial 46,[48],⟨areaIndex (3,4,5),false,(240079/1000000)⟩⟩, .regular ⟨.polynomial 47,[43],⟨areaIndex (2,3,4),false,(671587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[299, 9, 29, 61, 299],⟨areaIndex (0,1,7),false,(169883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[300, 10, 30, 62, 342, 293],⟨areaIndex (1,5,7),false,(345119/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(345119/1000000)⟩, ⟨areaIndex (0,1,7),false,(169883/500000)⟩, ⟨areaIndex (2,3,4),false,(671587/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(240079/1000000)⟩, ⟨areaIndex (1,2,8),true,(147039/1000000)⟩, ⟨areaIndex (0,4,8),false,(99421/250000)⟩,
   ⟨areaIndex (0,4,7),false,(192173/500000)⟩, ⟨areaIndex (0,1,4),true,(46761/250000)⟩, ⟨areaIndex (3,7,9),true,(6081/20000)⟩,
   ⟨areaIndex (2,3,7),true,(352809/1000000)⟩, ⟨areaIndex (1,4,8),true,(390539/1000000)⟩, ⟨areaIndex (1,3,7),true,(334371/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[301, 11, 31, 63, 15, 327, 316],⟨areaIndex (2,7,9),true,(108367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[302, 324, 38, 18, 56, 41],⟨areaIndex (2,3,8),true,(103751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[303, 325, 39, 19, 17, 329, 318],⟨areaIndex (2,8,9),true,(63707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[21, 32, 60, 66, 41, 57, 39],⟨areaIndex (3,4,7),true,(141003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[303, 13, 35, 32, 338, 50, 313],⟨areaIndex (4,5,7),true,(29403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[303, 4, 334, 33, 40, 57, 27],⟨areaIndex (3,5,7),true,(36563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[301, 2, 326, 17, 307, 44],⟨areaIndex (0,3,7),false,(184423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[302, 3, 327, 18, 350, 42, 341],⟨areaIndex (0,5,7),true,(99471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[303, 4, 328, 19, 48, 22],⟨areaIndex (1,2,7),true,(29107/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[304, 5, 329, 20, 304],⟨areaIndex (1,3,7),false,(118279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[305, 6, 330, 21, 305],⟨areaIndex (3,4,7),false,(420751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[306, 7, 331, 22, 305, 320],⟨areaIndex (3,5,7),false,(18097/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(18097/40000)⟩, ⟨areaIndex (3,4,7),false,(420751/1000000)⟩, ⟨areaIndex (1,3,7),false,(118279/250000)⟩,
   ⟨areaIndex (1,2,7),true,(29107/200000)⟩, ⟨areaIndex (0,5,7),true,(99471/1000000)⟩, ⟨areaIndex (0,3,7),false,(184423/500000)⟩,
   ⟨areaIndex (3,5,7),true,(36563/125000)⟩, ⟨areaIndex (4,5,7),true,(29403/200000)⟩, ⟨areaIndex (3,4,7),true,(141003/500000)⟩,
   ⟨areaIndex (2,8,9),true,(63707/500000)⟩, ⟨areaIndex (2,3,8),true,(103751/1000000)⟩, ⟨areaIndex (2,7,9),true,(108367/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[307, 48, 22, 335, 355, 47, 346],⟨areaIndex (0,5,8),true,(60087/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[3, 318, 42, 336, 314, 14],⟨areaIndex (0,1,8),false,(150279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,7, true⟩,[4, 319, 43, 337, 77, 7],⟨areaIndex (0,7,8),false,(38629/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,1,5, false⟩,[5, 320, 44, 338, 309, 15],⟨areaIndex (1,5,8),false,(66613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[6, 321, 45, 339, 30, 18, 330],⟨areaIndex (2,4,8),false,(40589/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[7, 322, 46, 340, 71, 13],⟨areaIndex (3,4,8),true,(25217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[8, 323, 47, 341, 71, 12],⟨areaIndex (3,5,8),true,(103437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,9, true⟩,[9, 324, 48, 342, 42, 27],⟨areaIndex (3,8,9),true,(19467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,7, true⟩,[10, 325, 49, 343, 340, 9],⟨areaIndex (4,7,8),false,(237057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[313, 41, 51, 54, 31, 82, 323],⟨areaIndex (4,7,8),true,(77183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[262, 16, 335, 31, 262],⟨areaIndex (2,3,7),false,(65187/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[263, 4, 68, 21, 25, 26],⟨areaIndex (3,4,8),false,(319189/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(319189/1000000)⟩, ⟨areaIndex (2,3,7),false,(65187/125000)⟩, ⟨areaIndex (4,7,8),true,(77183/500000)⟩,
   ⟨areaIndex (4,7,8),false,(237057/1000000)⟩, ⟨areaIndex (3,8,9),true,(19467/200000)⟩, ⟨areaIndex (3,5,8),true,(103437/500000)⟩,
   ⟨areaIndex (3,4,8),true,(25217/125000)⟩, ⟨areaIndex (2,4,8),false,(40589/125000)⟩, ⟨areaIndex (1,5,8),false,(66613/100000)⟩,
   ⟨areaIndex (0,7,8),false,(38629/200000)⟩, ⟨areaIndex (0,1,8),false,(150279/250000)⟩, ⟨areaIndex (0,5,8),true,(60087/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 329, 83, 22, 70, 333, 19],⟨areaIndex (4,5,8),true,(2277/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[314, 327, 5, 7, 80, 41, 40],⟨areaIndex (0,2,8),true,(42287/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[315, 328, 6, 8, 35, 340, 25],⟨areaIndex (2,7,8),true,(163783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[316, 329, 7, 9, 21, 22, 47],⟨areaIndex (5,7,8),true,(84223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[316, 47, 8, 9, 59, 20, 357],⟨areaIndex (0,7,8),true,(117087/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 334],⟨areaIndex (0,1,3),true,(716937/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 335],⟨areaIndex (0,2,3),true,(716937/1000000)⟩⟩, .regular ⟨.polynomial 0,[336, 9],⟨areaIndex (1,3,4),true,(94277/125000)⟩⟩,
   .regular ⟨.polynomial 51,[337, 4],⟨areaIndex (2,3,5),true,(96037/125000)⟩⟩, .regular ⟨.polynomial 53,[61, 362, 32],⟨areaIndex (0,2,9),true,(431909/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[25, 354, 348],⟨areaIndex (1,2,4),true,(66307/200000)⟩⟩, .regular ⟨.polynomial 76,[330, 358, 17],⟨areaIndex (1,4,8),false,(276693/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(276693/500000)⟩, ⟨areaIndex (1,2,4),true,(66307/200000)⟩, ⟨areaIndex (0,2,9),true,(431909/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(96037/125000)⟩, ⟨areaIndex (1,3,4),true,(94277/125000)⟩, ⟨areaIndex (0,2,3),true,(716937/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(716937/1000000)⟩, ⟨areaIndex (0,7,8),true,(117087/1000000)⟩, ⟨areaIndex (5,7,8),true,(84223/500000)⟩,
   ⟨areaIndex (2,7,8),true,(163783/1000000)⟩, ⟨areaIndex (0,2,8),true,(42287/100000)⟩, ⟨areaIndex (4,5,8),true,(2277/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 94,[47, 69, 30],⟨areaIndex (1,3,5),true,(788813/1000000)⟩⟩, .regular ⟨.polynomial 56,[357, 66, 15],⟨areaIndex (1,4,8),true,(395737/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 11, 343],⟨areaIndex (2,3,7),true,(180267/500000)⟩⟩, .regular ⟨.polynomial 59,[353, 352, 34],⟨areaIndex (2,4,5),true,(66603/200000)⟩⟩,
   .regular ⟨.polynomial 83,[353, 13, 12],⟨areaIndex (2,5,8),true,(425229/1000000)⟩⟩, .regular ⟨.polynomial 60,[354, 40, 61],⟨areaIndex (2,5,9),true,(231703/500000)⟩⟩,
   .regular ⟨.polynomial 61,[24, 22, 344],⟨areaIndex (3,4,9),true,(392071/1000000)⟩⟩, .regular ⟨.polynomial 65,[78, 372, 68, 35, 36],⟨areaIndex (0,5,9),true,(164961/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 67, 371, 12, 337],⟨areaIndex (1,2,3),true,(39353/250000)⟩⟩, .regular ⟨.polynomial 9,[15, 350, 76, 368, 35],⟨areaIndex (0,3,8),true,(11343/62500)⟩⟩,
   .regular ⟨.polynomial 10,[1, 3, 14, 362, 48],⟨areaIndex (1,3,9),true,(196339/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 352, 370, 43, 37],⟨areaIndex (3,4,8),true,(203689/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(203689/1000000)⟩, ⟨areaIndex (1,3,9),true,(196339/1000000)⟩, ⟨areaIndex (0,3,8),true,(11343/62500)⟩,
   ⟨areaIndex (1,2,3),true,(39353/250000)⟩, ⟨areaIndex (0,5,9),true,(164961/1000000)⟩, ⟨areaIndex (3,4,9),true,(392071/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(231703/500000)⟩, ⟨areaIndex (2,5,8),true,(425229/1000000)⟩, ⟨areaIndex (2,4,5),true,(66603/200000)⟩,
   ⟨areaIndex (2,3,7),true,(180267/500000)⟩, ⟨areaIndex (1,4,8),true,(395737/1000000)⟩, ⟨areaIndex (1,3,5),true,(788813/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[11, 353, 371, 42, 38],⟨areaIndex (3,5,8),true,(212553/1000000)⟩⟩, .regular ⟨.polynomial 95,[56, 24, 383, 11, 54],⟨areaIndex (1,4,5),true,(32217/200000)⟩⟩,
   .regular ⟨.polynomial 84,[393, 359, 384, 13, 63],⟨areaIndex (0,3,5),true,(82969/500000)⟩⟩, .regular ⟨.polynomial 96,[82, 371, 78, 62, 40],⟨areaIndex (0,1,7),true,(19819/125000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 366, 372, 13, 41],⟨areaIndex (1,2,7),true,(153597/1000000)⟩⟩, .regular ⟨.polynomial 77,[64, 48, 373, 47, 42],⟨areaIndex (1,5,7),true,(90743/500000)⟩⟩,
   .regular ⟨.polynomial 97,[28, 377, 8, 58, 40],⟨areaIndex (2,3,8),true,(13727/125000)⟩⟩, .regular ⟨.polynomial 85,[0, 357, 52, 7, 38],⟨areaIndex (3,8,9),true,(111377/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[48, 9, 385, 19, 12, 67, 357],⟨areaIndex (5,7,9),true,(10509/62500)⟩⟩, .regular ⟨.polynomial 78,[362, 64, 28, 25, 11, 377, 21],⟨areaIndex (0,3,7),true,(221513/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[80, 5, 16, 69, 374, 4, 298],⟨areaIndex (1,7,9),true,(271969/1000000)⟩⟩, .regular ⟨.polynomial 79,[70, 83, 364, 24, 382, 373, 61],⟨areaIndex (1,7,8),true,(20243/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(20243/125000)⟩, ⟨areaIndex (1,7,9),true,(271969/1000000)⟩, ⟨areaIndex (0,3,7),true,(221513/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(10509/62500)⟩, ⟨areaIndex (3,8,9),true,(111377/1000000)⟩, ⟨areaIndex (2,3,8),true,(13727/125000)⟩,
   ⟨areaIndex (1,5,7),true,(90743/500000)⟩, ⟨areaIndex (1,2,7),true,(153597/1000000)⟩, ⟨areaIndex (0,1,7),true,(19819/125000)⟩,
   ⟨areaIndex (0,3,5),true,(82969/500000)⟩, ⟨areaIndex (1,4,5),true,(32217/200000)⟩, ⟨areaIndex (3,5,8),true,(212553/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[30, 373, 9, 7, 403, 21, 354],⟨areaIndex (0,2,7),true,(127493/1000000)⟩⟩, .regular ⟨.polynomial 99,[11, 3, 395, 72, 404, 57, 49],⟨areaIndex (0,1,4),true,(205571/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[27, 367, 376, 385, 382, 7, 38],⟨areaIndex (1,2,7),true,(15569/100000)⟩⟩, .regular ⟨.polynomial 86,[33, 58, 12, 383, 406, 59, 357],⟨areaIndex (0,4,7),true,(74583/500000)⟩⟩,
   .regular ⟨.polynomial 73,[34, 39, 13, 26, 407, 16, 358],⟨areaIndex (0,4,8),true,(191797/1000000)⟩⟩, .regular ⟨.polynomial 24,[34, 367, 381, 0, 31, 17, 361],⟨areaIndex (2,4,8),true,(55327/250000)⟩⟩,
   .regular ⟨.polynomial 87,[21, 368, 382, 28, 393, 18, 49],⟨areaIndex (1,3,9),true,(54191/250000)⟩⟩, .regular ⟨.polynomial 88,[34, 369, 25, 19, 383, 42, 50],⟨areaIndex (3,5,9),true,(552473/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[36, 40, 388, 19, 79, 43, 52],⟨areaIndex (3,4,7),true,(58709/200000)⟩⟩, .regular ⟨.polynomial 80,[37, 41, 378, 9, 19, 374, 363],⟨areaIndex (4,7,8),true,(19917/125000)⟩⟩,
   .regular ⟨.polynomial 30,[379, 67, 30, 14, 37, 372, 72],⟨areaIndex (5,8,9),true,(179263/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 7, 385],⟨areaIndex (0,2,4),true,(369659/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(369659/1000000)⟩, ⟨areaIndex (5,8,9),true,(179263/1000000)⟩, ⟨areaIndex (4,7,8),true,(19917/125000)⟩,
   ⟨areaIndex (3,4,7),true,(58709/200000)⟩, ⟨areaIndex (3,5,9),true,(552473/1000000)⟩, ⟨areaIndex (1,3,9),true,(54191/250000)⟩,
   ⟨areaIndex (2,4,8),true,(55327/250000)⟩, ⟨areaIndex (0,4,8),true,(191797/1000000)⟩, ⟨areaIndex (0,4,7),true,(74583/500000)⟩,
   ⟨areaIndex (1,2,7),true,(15569/100000)⟩, ⟨areaIndex (0,1,4),true,(205571/1000000)⟩, ⟨areaIndex (0,2,7),true,(127493/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 37,[11, 401, 71],⟨areaIndex (0,2,9),true,(437227/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 393, 387],⟨areaIndex (1,2,4),true,(34169/100000)⟩⟩,
   .regular ⟨.polynomial 81,[42, 368, 77],⟨areaIndex (1,4,5),false,(471739/1000000)⟩⟩, .regular ⟨.polynomial 90,[370, 398, 27],⟨areaIndex (1,4,8),false,(551433/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[87, 22, 70],⟨areaIndex (1,3,5),true,(808361/1000000)⟩⟩, .regular ⟨.polynomial 39,[400, 17, 382],⟨areaIndex (1,3,7),true,(43493/125000)⟩⟩,
   .regular ⟨.polynomial 40,[398, 18, 8],⟨areaIndex (1,4,8),true,(10357/25000)⟩⟩, .regular ⟨.polynomial 103,[25, 19, 51],⟨areaIndex (1,5,8),true,(127969/250000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 14, 32],⟨areaIndex (2,3,4),true,(534813/1000000)⟩⟩, .regular ⟨.polynomial 104,[321, 39, 13],⟨areaIndex (2,3,9),true,(108879/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[27, 55, 387],⟨areaIndex (2,3,7),true,(366599/1000000)⟩⟩, .regular ⟨.polynomial 105,[396, 82, 26],⟨areaIndex (2,5,9),true,(238939/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(238939/500000)⟩, ⟨areaIndex (2,3,7),true,(366599/1000000)⟩, ⟨areaIndex (2,3,9),true,(108879/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(534813/1000000)⟩, ⟨areaIndex (1,5,8),true,(127969/250000)⟩, ⟨areaIndex (1,4,8),true,(10357/25000)⟩,
   ⟨areaIndex (1,3,7),true,(43493/125000)⟩, ⟨areaIndex (1,3,5),true,(808361/1000000)⟩, ⟨areaIndex (1,4,8),false,(551433/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(471739/1000000)⟩, ⟨areaIndex (1,2,4),true,(34169/100000)⟩, ⟨areaIndex (0,2,9),true,(437227/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 106 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [15, 77] ⟨areaIndex (0,3,4),true,(93853/500000)⟩, .support 82 ⟨areaIndex (0,4,7), areaIndex (0,4,8), areaIndex (0,7,8), (1023/1000)⟩ [70, 90] ⟨areaIndex (0,4,7),false,(15799/50000)⟩,
   .support 75 ⟨areaIndex (0,4,8), areaIndex (0,4,7), areaIndex (4,7,8), (1023/1000)⟩ [65, 0] ⟨areaIndex (0,4,8),false,(343003/1000000)⟩, .support 93 ⟨areaIndex (1,2,4), areaIndex (1,4,8), areaIndex (1,2,8), (1023/1000)⟩ [13, 11] ⟨areaIndex (1,2,8),true,(157507/1000000)⟩,
   .regular ⟨.polynomial 46,[55],⟨areaIndex (3,4,5),false,(28963/125000)⟩⟩, .regular ⟨.polynomial 47,[8],⟨areaIndex (2,4,5),false,(465187/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[50],⟨areaIndex (2,3,4),false,(133397/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[392, 13, 33, 39, 392],⟨areaIndex (0,1,7),false,(155511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[393, 14, 34, 40, 435, 386],⟨areaIndex (1,5,7),false,(311501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[394, 15, 35, 41, 20, 420, 11],⟨areaIndex (2,7,9),true,(231889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[80, 34, 65, 42, 9, 62, 46],⟨areaIndex (3,4,7),true,(75567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[395, 36, 424, 43, 82, 15, 24],⟨areaIndex (5,7,8),true,(177263/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(177263/1000000)⟩, ⟨areaIndex (3,4,7),true,(75567/250000)⟩, ⟨areaIndex (2,7,9),true,(231889/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(311501/1000000)⟩, ⟨areaIndex (0,1,7),false,(155511/500000)⟩, ⟨areaIndex (2,3,4),false,(133397/200000)⟩,
   ⟨areaIndex (2,4,5),false,(465187/1000000)⟩, ⟨areaIndex (3,4,5),false,(28963/125000)⟩, ⟨areaIndex (1,2,8),true,(157507/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(343003/1000000)⟩, ⟨areaIndex (0,4,7),false,(15799/50000)⟩, ⟨areaIndex (0,3,4),true,(93853/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[395, 13, 38, 35, 430, 56, 405],⟨areaIndex (4,5,7),true,(3803/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[395, 3, 426, 36, 46, 64, 29],⟨areaIndex (3,5,7),true,(158833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[393, 3, 418, 20, 399, 13],⟨areaIndex (0,3,7),false,(172853/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[394, 4, 419, 21, 442, 48, 433],⟨areaIndex (0,5,7),true,(100997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[395, 5, 420, 22, 55, 26],⟨areaIndex (1,2,7),true,(157439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[396, 6, 421, 23, 396],⟨areaIndex (1,3,7),false,(226427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[397, 7, 422, 24, 397],⟨areaIndex (3,4,7),false,(203589/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[398, 8, 423, 25, 397, 412],⟨areaIndex (3,5,7),false,(10879/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,1, false⟩,[398, 6, 50, 26, 74, 447],⟨areaIndex (0,1,7),true,(103/625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[399, 56, 25, 428, 432, 23, 21],⟨areaIndex (2,8,9),true,(137551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,1, true⟩,[4, 411, 46, 429, 407, 14],⟨areaIndex (0,1,8),false,(291357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[5, 412, 47, 430, 77, 49],⟨areaIndex (0,3,8),true,(48181/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(48181/250000)⟩, ⟨areaIndex (0,1,8),false,(291357/500000)⟩, ⟨areaIndex (2,8,9),true,(137551/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(103/625)⟩, ⟨areaIndex (3,5,7),false,(10879/25000)⟩, ⟨areaIndex (3,4,7),false,(203589/500000)⟩,
   ⟨areaIndex (1,3,7),false,(226427/500000)⟩, ⟨areaIndex (1,2,7),true,(157439/1000000)⟩, ⟨areaIndex (0,5,7),true,(100997/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(172853/500000)⟩, ⟨areaIndex (3,5,7),true,(158833/500000)⟩, ⟨areaIndex (4,5,7),true,(3803/25000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,1,5, false⟩,[6, 413, 48, 431, 402, 15],⟨areaIndex (1,5,8),false,(16123/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[7, 414, 49, 432, 35, 18, 423],⟨areaIndex (2,4,8),false,(151883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,4, false⟩,[8, 415, 50, 433, 78, 15],⟨areaIndex (3,4,8),true,(216963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[9, 416, 51, 434, 34, 13],⟨areaIndex (3,5,8),true,(46249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,7, true⟩,[10, 417, 52, 435, 432, 9],⟨areaIndex (4,7,8),false,(5521/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,5,7, true⟩,[11, 418, 53, 436, 59, 9],⟨areaIndex (5,7,8),false,(219157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[5, 18, 54, 60, 82, 423, 3],⟨areaIndex (3,4,7),true,(154813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[407, 58, 56, 61, 36, 90, 417],⟨areaIndex (4,7,8),true,(83021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[356, 18, 429, 33, 356],⟨areaIndex (2,3,7),false,(248167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[357, 5, 76, 62, 26, 28],⟨areaIndex (3,4,8),false,(301581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 423, 91, 63, 46, 33, 54],⟨areaIndex (0,4,8),true,(101599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 424, 92, 64, 79, 428, 22],⟨areaIndex (4,5,8),true,(151053/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(151053/1000000)⟩, ⟨areaIndex (0,4,8),true,(101599/500000)⟩, ⟨areaIndex (3,4,8),false,(301581/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(248167/500000)⟩, ⟨areaIndex (4,7,8),true,(83021/500000)⟩, ⟨areaIndex (3,4,7),true,(154813/500000)⟩,
   ⟨areaIndex (5,7,8),false,(219157/1000000)⟩, ⟨areaIndex (4,7,8),false,(5521/25000)⟩, ⟨areaIndex (3,5,8),true,(46249/200000)⟩,
   ⟨areaIndex (3,4,8),true,(216963/1000000)⟩, ⟨areaIndex (2,4,8),false,(151883/500000)⟩, ⟨areaIndex (1,5,8),false,(16123/25000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[30, 23, 433, 434, 14, 422, 49],⟨areaIndex (7,8,9),true,(62407/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[410, 423, 65, 10, 90, 49, 48],⟨areaIndex (0,2,8),true,(437319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[411, 424, 66, 11, 89, 82, 38],⟨areaIndex (2,5,8),true,(436633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[412, 425, 67, 12, 40, 437, 29],⟨areaIndex (2,7,8),true,(43271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[413, 426, 68, 13, 26, 27, 67],⟨areaIndex (5,7,8),true,(179313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[413, 54, 69, 13, 67, 25, 454],⟨areaIndex (0,7,8),true,(122179/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[431, 10],⟨areaIndex (1,3,4),true,(191473/250000)⟩⟩, .regular ⟨.polynomial 51,[432, 2],⟨areaIndex (2,3,5),true,(779163/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 70, 50],⟨areaIndex (0,1,3),true,(734257/1000000)⟩⟩, .regular ⟨.polynomial 107,[7, 21, 74],⟨areaIndex (0,2,3),true,(739859/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 450, 444],⟨areaIndex (1,2,4),true,(343439/1000000)⟩⟩, .regular ⟨.polynomial 1,[426, 451, 16],⟨areaIndex (1,3,7),false,(55687/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(55687/125000)⟩, ⟨areaIndex (1,2,4),true,(343439/1000000)⟩, ⟨areaIndex (0,2,3),true,(739859/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(734257/1000000)⟩, ⟨areaIndex (2,3,5),true,(779163/1000000)⟩, ⟨areaIndex (1,3,4),true,(191473/250000)⟩,
   ⟨areaIndex (0,7,8),true,(122179/1000000)⟩, ⟨areaIndex (5,7,8),true,(179313/1000000)⟩, ⟨areaIndex (2,7,8),true,(43271/250000)⟩,
   ⟨areaIndex (2,5,8),true,(436633/1000000)⟩, ⟨areaIndex (0,2,8),true,(437319/1000000)⟩, ⟨areaIndex (7,8,9),true,(62407/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 76,[427, 455, 21],⟨areaIndex (1,4,8),false,(538159/1000000)⟩⟩, .regular ⟨.polynomial 94,[55, 79, 35],⟨areaIndex (1,3,5),true,(105887/125000)⟩⟩,
   .regular ⟨.polynomial 108,[2, 457, 439],⟨areaIndex (1,7,8),false,(32437/125000)⟩⟩, .regular ⟨.polynomial 56,[455, 75, 19],⟨areaIndex (1,4,8),true,(210493/500000)⟩⟩,
   .regular ⟨.polynomial 57,[81, 70, 25],⟨areaIndex (2,3,4),true,(548087/1000000)⟩⟩, .regular ⟨.polynomial 109,[377, 82, 14],⟨areaIndex (3,5,8),false,(360551/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[83, 14, 443],⟨areaIndex (2,3,7),true,(3759/10000)⟩⟩, .regular ⟨.polynomial 59,[453, 452, 42],⟨areaIndex (2,4,5),true,(8453/25000)⟩⟩,
   .regular ⟨.polynomial 83,[453, 16, 15],⟨areaIndex (2,5,8),true,(445397/1000000)⟩⟩, .regular ⟨.polynomial 60,[454, 47, 84],⟨areaIndex (2,5,9),true,(493033/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[31, 86, 444],⟨areaIndex (3,4,9),true,(21067/50000)⟩⟩, .regular ⟨.polynomial 63,[448, 87, 22],⟨areaIndex (3,7,9),true,(329191/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(329191/1000000)⟩, ⟨areaIndex (3,4,9),true,(21067/50000)⟩, ⟨areaIndex (2,5,9),true,(493033/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(445397/1000000)⟩, ⟨areaIndex (2,4,5),true,(8453/25000)⟩, ⟨areaIndex (2,3,7),true,(3759/10000)⟩,
   ⟨areaIndex (3,5,8),false,(360551/1000000)⟩, ⟨areaIndex (2,3,4),true,(548087/1000000)⟩, ⟨areaIndex (1,4,8),true,(210493/500000)⟩,
   ⟨areaIndex (1,7,8),false,(32437/125000)⟩, ⟨areaIndex (1,3,5),true,(105887/125000)⟩, ⟨areaIndex (1,4,8),false,(538159/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 5,[13, 77, 471, 17, 437],⟨areaIndex (1,2,3),true,(171759/1000000)⟩⟩, .regular ⟨.polynomial 67,[8, 3, 63, 5, 385],⟨areaIndex (2,4,9),true,(338521/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 455, 95, 19, 440],⟨areaIndex (0,3,4),true,(7927/40000)⟩⟩, .regular ⟨.polynomial 9,[18, 452, 89, 470, 15],⟨areaIndex (0,3,8),true,(99761/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 5, 21, 66, 57],⟨areaIndex (1,3,9),true,(116763/500000)⟩⟩, .regular ⟨.polynomial 11,[22, 454, 472, 34, 17],⟨areaIndex (3,4,8),true,(5613/25000)⟩⟩,
   .regular ⟨.polynomial 95,[88, 30, 484, 14, 63],⟨areaIndex (1,4,5),true,(102337/500000)⟩⟩, .regular ⟨.polynomial 110,[11, 453, 5, 31, 41],⟨areaIndex (4,5,9),true,(271853/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[495, 461, 486, 18, 77],⟨areaIndex (0,3,5),true,(185333/1000000)⟩⟩, .regular ⟨.polynomial 111,[0, 96, 53, 85, 49],⟨areaIndex (0,5,9),true,(49959/250000)⟩⟩,
   .regular ⟨.polynomial 96,[96, 474, 90, 76, 51],⟨areaIndex (0,1,7),true,(8903/50000)⟩⟩, .regular ⟨.polynomial 112,[0, 460, 29, 77, 20],⟨areaIndex (0,3,7),true,(227637/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(227637/1000000)⟩, ⟨areaIndex (0,1,7),true,(8903/50000)⟩, ⟨areaIndex (0,5,9),true,(49959/250000)⟩,
   ⟨areaIndex (0,3,5),true,(185333/1000000)⟩, ⟨areaIndex (4,5,9),true,(271853/1000000)⟩, ⟨areaIndex (1,4,5),true,(102337/500000)⟩,
   ⟨areaIndex (3,4,8),true,(5613/25000)⟩, ⟨areaIndex (1,3,9),true,(116763/500000)⟩, ⟨areaIndex (0,3,8),true,(99761/500000)⟩,
   ⟨areaIndex (0,3,4),true,(7927/40000)⟩, ⟨areaIndex (2,4,9),true,(338521/1000000)⟩, ⟨areaIndex (1,2,3),true,(171759/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 113,[0, 469, 56, 17, 52],⟨areaIndex (0,2,7),true,(33973/250000)⟩⟩, .regular ⟨.polynomial 114,[1, 60, 57, 42, 53],⟨areaIndex (0,4,7),true,(151437/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[0, 463, 32, 43, 45],⟨areaIndex (0,3,7),true,(3673/15625)⟩⟩, .regular ⟨.polynomial 116,[59, 15, 488, 61, 60],⟨areaIndex (5,7,9),true,(181629/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[60, 44, 34, 63, 46],⟨areaIndex (0,4,7),true,(6453/40000)⟩⟩, .regular ⟨.polynomial 97,[39, 484, 13, 73, 54],⟨areaIndex (2,3,8),true,(4949/40000)⟩⟩,
   .regular ⟨.polynomial 118,[40, 464, 43, 56, 52],⟨areaIndex (0,8,9),true,(2259/10000)⟩⟩, .regular ⟨.polynomial 119,[44, 468, 37, 13, 50],⟨areaIndex (0,3,8),true,(41957/200000)⟩⟩,
   .regular ⟨.polynomial 85,[2, 466, 58, 14, 54],⟨areaIndex (3,8,9),true,(69773/500000)⟩⟩, .regular ⟨.polynomial 120,[3, 40, 24, 470, 27],⟨areaIndex (2,7,8),true,(176417/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[25, 468, 60, 46, 56],⟨areaIndex (5,8,9),true,(5119/25000)⟩⟩, .regular ⟨.polynomial 122,[1, 469, 61, 51, 57],⟨areaIndex (7,8,9),true,(64599/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(64599/500000)⟩, ⟨areaIndex (5,8,9),true,(5119/25000)⟩, ⟨areaIndex (2,7,8),true,(176417/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(69773/500000)⟩, ⟨areaIndex (0,3,8),true,(41957/200000)⟩, ⟨areaIndex (0,8,9),true,(2259/10000)⟩,
   ⟨areaIndex (2,3,8),true,(4949/40000)⟩, ⟨areaIndex (0,4,7),true,(6453/40000)⟩, ⟨areaIndex (5,7,9),true,(181629/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(3673/15625)⟩, ⟨areaIndex (0,4,7),true,(151437/1000000)⟩, ⟨areaIndex (0,2,7),true,(33973/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 123,[470, 38, 62, 21, 22, 4, 58],⟨areaIndex (0,3,9),true,(550037/1000000)⟩⟩, .regular ⟨.polynomial 124,[1, 503, 2, 8, 9, 50, 55],⟨areaIndex (0,4,9),true,(74791/200000)⟩⟩,
   .regular ⟨.polynomial 125,[33, 70, 479, 13, 30, 11, 410],⟨areaIndex (0,4,7),true,(162597/1000000)⟩⟩, .regular ⟨.polynomial 126,[34, 500, 28, 14, 89, 0, 72],⟨areaIndex (2,4,9),true,(14571/40000)⟩⟩,
   .regular ⟨.polynomial 127,[45, 46, 492, 8, 94, 53, 65],⟨areaIndex (3,4,7),true,(315399/1000000)⟩⟩, .regular ⟨.polynomial 128,[46, 502, 493, 4, 95, 3, 70],⟨areaIndex (0,1,9),true,(310057/500000)⟩⟩,
   .regular ⟨.polynomial 129,[96, 11, 479, 0, 497, 503, 39],⟨areaIndex (0,3,9),true,(558467/1000000)⟩⟩, .regular ⟨.polynomial 130,[47, 504, 488, 0, 36, 21, 71],⟨areaIndex (0,2,9),true,(458493/1000000)⟩⟩,
   .regular ⟨.polynomial 131,[19, 27, 505, 31, 0, 98, 477],⟨areaIndex (2,7,9),true,(235369/1000000)⟩⟩, .regular ⟨.polynomial 98,[77, 28, 506, 43, 23, 99, 478],⟨areaIndex (5,7,9),true,(195231/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[81, 29, 0, 51, 26, 100, 472],⟨areaIndex (4,7,9),true,(56729/200000)⟩⟩, .regular ⟨.polynomial 78,[484, 117, 53, 52, 15, 499, 46],⟨areaIndex (0,3,7),true,(245659/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(245659/1000000)⟩, ⟨areaIndex (4,7,9),true,(56729/200000)⟩, ⟨areaIndex (5,7,9),true,(195231/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(235369/1000000)⟩, ⟨areaIndex (0,2,9),true,(458493/1000000)⟩, ⟨areaIndex (0,3,9),true,(558467/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(310057/500000)⟩, ⟨areaIndex (3,4,7),true,(315399/1000000)⟩, ⟨areaIndex (2,4,9),true,(14571/40000)⟩,
   ⟨areaIndex (0,4,7),true,(162597/1000000)⟩, ⟨areaIndex (0,4,9),true,(74791/200000)⟩, ⟨areaIndex (0,3,9),true,(550037/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 71,[112, 49, 38, 53, 98, 29, 420],⟨areaIndex (1,4,9),true,(325047/500000)⟩⟩, .regular ⟨.polynomial 99,[30, 1, 515, 103, 524, 8, 77],⟨areaIndex (0,1,4),true,(257309/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[484, 43, 76, 9, 10, 487, 72],⟨areaIndex (3,7,9),true,(92357/250000)⟩⟩, .regular ⟨.polynomial 134,[1, 488, 503, 19, 12, 506, 65],⟨areaIndex (0,1,7),true,(9709/50000)⟩⟩,
   .regular ⟨.polynomial 135,[504, 19, 5, 507, 3, 489, 66],⟨areaIndex (1,7,9),true,(165487/500000)⟩⟩, .regular ⟨.polynomial 73,[56, 65, 32, 49, 528, 35, 479],⟨areaIndex (0,4,8),true,(10641/50000)⟩⟩,
   .regular ⟨.polynomial 24,[482, 76, 56, 488, 10, 36, 0],⟨areaIndex (2,3,9),false,(305457/1000000)⟩⟩, .regular ⟨.polynomial 88,[59, 489, 45, 37, 105, 67, 77],⟨areaIndex (3,5,9),true,(657099/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[61, 10, 508, 0, 110, 36, 85],⟨areaIndex (1,5,9),true,(187403/250000)⟩⟩, .regular ⟨.polynomial 137,[111, 22, 494, 0, 512, 11, 477],⟨areaIndex (1,7,8),true,(194031/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 519, 37, 5, 533, 7, 491],⟨areaIndex (5,7,9),true,(198161/1000000)⟩⟩, .regular ⟨.polynomial 37,[34, 520, 14],⟨areaIndex (0,2,9),true,(464261/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(464261/1000000)⟩, ⟨areaIndex (5,7,9),true,(198161/1000000)⟩, ⟨areaIndex (1,7,8),true,(194031/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(187403/250000)⟩, ⟨areaIndex (3,5,9),true,(657099/1000000)⟩, ⟨areaIndex (2,3,9),false,(305457/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(10641/50000)⟩, ⟨areaIndex (1,7,9),true,(165487/500000)⟩, ⟨areaIndex (0,1,7),true,(9709/50000)⟩,
   ⟨areaIndex (3,7,9),true,(92357/250000)⟩, ⟨areaIndex (0,1,4),true,(257309/1000000)⟩, ⟨areaIndex (1,4,9),true,(325047/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 39,[515, 2, 497],⟨areaIndex (1,3,7),true,(380031/1000000)⟩⟩, .regular ⟨.polynomial 104,[433, 6, 5],⟨areaIndex (2,5,9),false,(277679/500000)⟩⟩,
   .regular ⟨.polynomial 104,[434, 52, 6],⟨areaIndex (2,3,9),true,(60783/250000)⟩⟩, .regular ⟨.polynomial 105,[508, 1, 4],⟨areaIndex (2,7,9),false,(264197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[497, 3, 16, 12, 4, 523, 1],⟨areaIndex (2,7,9),true,(286353/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(286353/1000000)⟩, ⟨areaIndex (2,7,9),false,(264197/1000000)⟩, ⟨areaIndex (2,3,9),true,(60783/250000)⟩,
   ⟨areaIndex (2,5,9),false,(277679/500000)⟩, ⟨areaIndex (1,3,7),true,(380031/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (2,7,9)) (low := (286353/1000000))
    (high := (264197/1000000)) hb41
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmmmStage0
