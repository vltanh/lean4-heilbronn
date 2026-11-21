module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmppmStage0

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
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164010139/200000000)⟩, ⟨areaIndex (2,5,9),false,(105378767/125000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(233978313841/250000000000)⟩, ⟨areaIndex (1,4,5),false,(440339/500000)⟩, ⟨areaIndex (1,3,9),false,(330512719339/500000000000)⟩,
   ⟨areaIndex (1,3,7),false,(137623663577/200000000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,9),false,(401097050117/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(166965141407/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (105378767/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (137623663577/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 1 2 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 1 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 2 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 2 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 9 0 1 3 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 5 0 2 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 7 0 1 2 3

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,3,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (4,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 7 1 4 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 7 0 2 3 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 7 0 1 2 3

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 1 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 8 9 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 8 9 1 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,1,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 44, 55, 51, 9],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 29, 58, 40, 10],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 39, 1, 40, 15],⟨areaIndex (3,5,7),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 23, 2, 39, 9],⟨areaIndex (0,3,8),true,(13927/125000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 24, 40, 1, 10],⟨areaIndex (3,5,8),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 65, 30, 64, 35, 63, 7],⟨areaIndex (0,1,7),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 5, 41, 63, 47, 59, 19],⟨areaIndex (2,4,7),true,(97713/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 3, 33, 66, 47, 60, 17],⟨areaIndex (1,4,8),true,(23427/250000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 52, 33, 59, 38, 54, 17],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 9,[65, 46, 34, 68, 57, 7, 16],⟨areaIndex (0,2,7),true,(101733/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 66, 54, 41, 61, 35, 11],⟨areaIndex (0,3,7),true,(34529/250000)⟩⟩, .regular ⟨.polynomial 11,[48, 65, 0, 50, 5, 39, 24],⟨areaIndex (2,7,9),true,(114241/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(114241/1000000)⟩, ⟨areaIndex (0,3,7),true,(34529/250000)⟩, ⟨areaIndex (0,2,7),true,(101733/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(6711/40000)⟩, ⟨areaIndex (1,4,8),true,(23427/250000)⟩, ⟨areaIndex (2,4,7),true,(97713/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10647/100000)⟩, ⟨areaIndex (3,5,8),true,(111667/1000000)⟩, ⟨areaIndex (0,3,8),true,(13927/125000)⟩,
   ⟨areaIndex (3,5,7),true,(132241/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 29, 0, 62, 56, 39, 21],⟨areaIndex (4,5,7),true,(46797/500000)⟩⟩, .regular ⟨.polynomial 13,[73, 4, 11, 61, 72, 38, 23],⟨areaIndex (1,5,7),true,(100027/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 8, 3],⟨areaIndex (1,3,7),false,(635893/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 60, 49],⟨areaIndex (0,1,8),true,(29247/100000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 61, 39],⟨areaIndex (0,2,8),true,(287733/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 61, 5],⟨areaIndex (0,2,9),true,(154487/500000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 4, 5],⟨areaIndex (1,4,5),true,(286621/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 52, 35],⟨areaIndex (1,4,9),true,(69927/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 45, 7],⟨areaIndex (2,4,5),true,(284307/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 39, 36],⟨areaIndex (3,5,9),true,(297667/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [41, 7] ⟨areaIndex (1,3,9),true,(52787/500000)⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,3,9),true,(52787/500000)⟩, ⟨areaIndex (3,5,9),true,(297667/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(284307/1000000)⟩, ⟨areaIndex (1,4,9),true,(69927/250000)⟩, ⟨areaIndex (1,4,5),true,(286621/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(154487/500000)⟩, ⟨areaIndex (0,2,8),true,(287733/1000000)⟩, ⟨areaIndex (0,1,8),true,(29247/100000)⟩,
   ⟨areaIndex (1,3,7),false,(635893/1000000)⟩, ⟨areaIndex (1,5,7),true,(100027/1000000)⟩, ⟨areaIndex (4,5,7),true,(46797/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[57],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(715693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[40, 64, 16, 21, 9, 66, 55],⟨areaIndex (2,7,9),true,(40359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[41, 64, 24, 12, 84, 4, 3],⟨areaIndex (2,5,8),false,(673259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[42, 65, 25, 13, 11, 68, 57],⟨areaIndex (2,8,9),true,(28953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[42, 65, 79, 24, 13, 70, 56],⟨areaIndex (2,7,8),true,(114693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[40, 3, 75, 21, 44, 29, 8],⟨areaIndex (1,3,7),false,(150953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[41, 4, 76, 22, 84, 63, 10],⟨areaIndex (3,5,7),true,(203539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[42, 5, 77, 23, 83, 12, 50],⟨areaIndex (4,5,7),true,(145901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[43, 6, 78, 24, 81, 58, 49],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 55, 69, 71, 94, 24],⟨areaIndex (0,3,8),true,(128163/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(128163/1000000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (4,5,7),true,(145901/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(203539/1000000)⟩, ⟨areaIndex (1,3,7),false,(150953/250000)⟩, ⟨areaIndex (2,7,8),true,(114693/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(28953/250000)⟩, ⟨areaIndex (2,5,8),false,(673259/1000000)⟩, ⟨areaIndex (2,7,9),true,(40359/250000)⟩,
   ⟨areaIndex (2,3,4),false,(715693/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[4, 56, 70, 72, 74, 3],⟨areaIndex (3,5,8),true,(432/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[5, 57, 71, 73, 18, 59, 3],⟨areaIndex (4,5,8),true,(130969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 59, 64, 67, 79, 75, 73],⟨areaIndex (1,7,8),true,(117169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 6, 64, 69, 99, 98, 97],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 5, 9, 65, 72, 62, 61],⟨areaIndex (3,4,7),true,(62789/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[41, 56, 59, 4, 30, 89, 85],⟨areaIndex (0,7,8),true,(24529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[42, 57, 60, 5, 40, 18, 81],⟨areaIndex (1,2,8),true,(47913/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 63],⟨areaIndex (0,1,3),true,(348983/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 64],⟨areaIndex (0,2,3),true,(348983/500000)⟩⟩, .regular ⟨.polynomial 28,[65, 10],⟨areaIndex (1,3,5),true,(28711/40000)⟩⟩,
   .regular ⟨.polynomial 29,[66, 11],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 30,[60, 7, 36],⟨areaIndex (1,3,7),false,(587739/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(587739/1000000)⟩, ⟨areaIndex (2,3,5),true,(28711/40000)⟩, ⟨areaIndex (1,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (0,2,3),true,(348983/500000)⟩, ⟨areaIndex (0,1,3),true,(348983/500000)⟩, ⟨areaIndex (1,2,8),true,(47913/500000)⟩,
   ⟨areaIndex (0,7,8),true,(24529/250000)⟩, ⟨areaIndex (3,4,7),true,(62789/500000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (1,7,8),true,(117169/1000000)⟩, ⟨areaIndex (4,5,8),true,(130969/1000000)⟩, ⟨areaIndex (3,5,8),true,(432/3125)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[8, 6, 9],⟨areaIndex (0,1,8),true,(369909/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 93, 21],⟨areaIndex (0,2,9),true,(356169/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 93, 68],⟨areaIndex (0,3,9),true,(314163/1000000)⟩⟩, .regular ⟨.polynomial 34,[87, 12, 71],⟨areaIndex (1,3,7),true,(303169/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[87, 38, 18],⟨areaIndex (1,4,5),true,(21183/62500)⟩⟩, .regular ⟨.polynomial 36,[82, 22, 73],⟨areaIndex (2,3,7),true,(300693/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[79, 23, 19],⟨areaIndex (2,5,8),true,(162809/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 71, 70],⟨areaIndex (4,5,9),true,(316969/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 100, 16, 5, 67],⟨areaIndex (0,3,7),true,(141471/1000000)⟩⟩, .regular ⟨.polynomial 1,[117, 85, 12, 96, 66],⟨areaIndex (1,2,3),true,(52997/500000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 78, 1, 94, 10],⟨areaIndex (0,3,8),true,(132827/1000000)⟩⟩, .regular ⟨.polynomial 4,[13, 79, 95, 26, 11],⟨areaIndex (3,5,8),true,(72891/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(72891/500000)⟩, ⟨areaIndex (0,3,8),true,(132827/1000000)⟩, ⟨areaIndex (1,2,3),true,(52997/500000)⟩,
   ⟨areaIndex (0,3,7),true,(141471/1000000)⟩, ⟨areaIndex (4,5,9),true,(316969/1000000)⟩, ⟨areaIndex (2,5,8),true,(162809/500000)⟩,
   ⟨areaIndex (2,3,7),true,(300693/1000000)⟩, ⟨areaIndex (1,4,5),true,(21183/62500)⟩, ⟨areaIndex (1,3,7),true,(303169/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(314163/1000000)⟩, ⟨areaIndex (0,2,9),true,(356169/1000000)⟩, ⟨areaIndex (0,1,8),true,(369909/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[116, 82, 110, 13, 34],⟨areaIndex (0,3,5),true,(104579/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 105, 5, 21, 41, 109, 64],⟨areaIndex (0,4,7),true,(113839/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[118, 10, 87, 18, 110, 4, 69],⟨areaIndex (0,2,7),true,(52219/500000)⟩⟩, .regular ⟨.polynomial 42,[91, 23, 12, 104, 13, 11, 73],⟨areaIndex (1,7,9),true,(21069/125000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 120, 108, 17, 13, 89, 65],⟨areaIndex (0,3,7),true,(144617/1000000)⟩⟩, .regular ⟨.polynomial 43,[125, 24, 7, 3, 20, 100, 78],⟨areaIndex (2,4,7),true,(10069/100000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 28, 20, 92, 42, 87, 41],⟨areaIndex (1,4,8),true,(24929/250000)⟩⟩, .regular ⟨.polynomial 13,[127, 34, 9, 115, 23, 92, 77],⟨areaIndex (1,5,7),true,(104191/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 112, 7, 4, 126, 87, 81],⟨areaIndex (5,7,9),true,(125303/1000000)⟩⟩, .regular ⟨.polynomial 46,[24, 84, 8, 39, 125, 87, 44],⟨areaIndex (0,8,9),true,(18891/200000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 85, 24, 40, 46, 88, 45],⟨areaIndex (1,8,9),true,(28333/250000)⟩⟩, .regular ⟨.polynomial 14,[84, 31, 6],⟨areaIndex (1,3,7),false,(290619/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(290619/500000)⟩, ⟨areaIndex (1,8,9),true,(28333/250000)⟩, ⟨areaIndex (0,8,9),true,(18891/200000)⟩,
   ⟨areaIndex (5,7,9),true,(125303/1000000)⟩, ⟨areaIndex (1,5,7),true,(104191/1000000)⟩, ⟨areaIndex (1,4,8),true,(24929/250000)⟩,
   ⟨areaIndex (2,4,7),true,(10069/100000)⟩, ⟨areaIndex (0,3,7),true,(144617/1000000)⟩, ⟨areaIndex (1,7,9),true,(21069/125000)⟩,
   ⟨areaIndex (0,2,7),true,(52219/500000)⟩, ⟨areaIndex (0,4,7),true,(113839/1000000)⟩, ⟨areaIndex (0,3,5),true,(104579/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[9, 30, 41],⟨areaIndex (0,2,8),true,(317247/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 117, 45],⟨areaIndex (0,2,9),true,(179437/500000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 6, 40],⟨areaIndex (1,4,5),true,(85773/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 4, 91],⟨areaIndex (1,4,9),true,(4782/15625)⟩⟩,
   .regular ⟨.polynomial 20,[10, 101, 42],⟨areaIndex (2,4,5),true,(339591/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 95, 92],⟨areaIndex (3,5,9),true,(165891/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(52997/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(660409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[93, 28, 15, 40, 6, 119, 108],⟨areaIndex (2,7,9),true,(92273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[94, 117, 22, 32, 137, 2, 56],⟨areaIndex (2,5,8),false,(324279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[95, 118, 23, 33, 8, 121, 110],⟨areaIndex (2,8,9),true,(60541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[95, 118, 21, 43, 10, 40, 109],⟨areaIndex (2,7,8),true,(59183/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59183/500000)⟩, ⟨areaIndex (2,8,9),true,(60541/500000)⟩, ⟨areaIndex (2,5,8),false,(324279/500000)⟩,
   ⟨areaIndex (2,7,9),true,(92273/500000)⟩, ⟨areaIndex (2,3,4),false,(660409/1000000)⟩, ⟨areaIndex (1,2,5),true,(52997/500000)⟩,
   ⟨areaIndex (3,5,9),true,(165891/500000)⟩, ⟨areaIndex (2,4,5),true,(339591/1000000)⟩, ⟨areaIndex (1,4,9),true,(4782/15625)⟩,
   ⟨areaIndex (1,4,5),true,(85773/250000)⟩, ⟨areaIndex (0,2,9),true,(179437/500000)⟩, ⟨areaIndex (0,2,8),true,(317247/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[95, 20, 128, 44, 134, 9, 28],⟨areaIndex (4,5,7),true,(41291/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[94, 4, 129, 22, 24, 38, 7],⟨areaIndex (3,5,7),true,(220941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[95, 5, 130, 23, 133, 31, 101],⟨areaIndex (5,7,8),true,(31043/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 107, 48, 123, 43, 22],⟨areaIndex (0,3,8),true,(4213/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,5, true⟩,[16, 108, 49, 124, 146, 27, 136],⟨areaIndex (0,5,8),true,(47667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[17, 109, 50, 125, 43, 3],⟨areaIndex (3,5,8),true,(150197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[18, 110, 51, 126, 15, 112, 5],⟨areaIndex (4,5,8),true,(72281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 112, 117, 120, 132, 39, 126],⟨areaIndex (1,7,8),true,(30649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 6, 117, 38, 152, 48, 150],⟨areaIndex (0,1,7),true,(15503/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 6, 9, 118, 125, 115, 114],⟨areaIndex (3,4,7),true,(128611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[94, 109, 112, 4, 29, 142, 138],⟨areaIndex (0,7,8),true,(98853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[95, 110, 113, 5, 37, 16, 134],⟨areaIndex (1,2,8),true,(95947/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(95947/1000000)⟩, ⟨areaIndex (0,7,8),true,(98853/1000000)⟩, ⟨areaIndex (3,4,7),true,(128611/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15503/100000)⟩, ⟨areaIndex (1,7,8),true,(30649/250000)⟩, ⟨areaIndex (4,5,8),true,(72281/500000)⟩,
   ⟨areaIndex (3,5,8),true,(150197/1000000)⟩, ⟨areaIndex (0,5,8),true,(47667/500000)⟩, ⟨areaIndex (0,3,8),true,(4213/31250)⟩,
   ⟨areaIndex (5,7,8),true,(31043/250000)⟩, ⟨areaIndex (3,5,7),true,(220941/1000000)⟩, ⟨areaIndex (4,5,7),true,(41291/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[1, 116],⟨areaIndex (0,1,3),true,(698703/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 117],⟨areaIndex (0,2,3),true,(698703/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[118, 11],⟨areaIndex (1,3,5),true,(362011/500000)⟩⟩, .regular ⟨.polynomial 29,[119, 12],⟨areaIndex (2,3,5),true,(362011/500000)⟩⟩,
   .regular ⟨.polynomial 30,[113, 7, 35],⟨areaIndex (1,3,7),false,(18151/31250)⟩⟩, .regular ⟨.polynomial 31,[8, 6, 9],⟨areaIndex (0,1,8),true,(376479/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 32, 120],⟨areaIndex (0,3,9),true,(322271/1000000)⟩⟩, .regular ⟨.polynomial 34,[139, 11, 123],⟨areaIndex (1,3,7),true,(77149/250000)⟩⟩,
   .regular ⟨.polynomial 35,[139, 36, 19],⟨areaIndex (1,4,5),true,(72471/200000)⟩⟩, .regular ⟨.polynomial 36,[134, 21, 125],⟨areaIndex (2,3,7),true,(152183/500000)⟩⟩,
   .regular ⟨.polynomial 37,[131, 22, 19],⟨areaIndex (2,5,8),true,(167769/500000)⟩⟩, .regular ⟨.polynomial 48,[132, 26, 38],⟨areaIndex (2,5,9),true,(402849/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(402849/1000000)⟩, ⟨areaIndex (2,5,8),true,(167769/500000)⟩, ⟨areaIndex (2,3,7),true,(152183/500000)⟩,
   ⟨areaIndex (1,4,5),true,(72471/200000)⟩, ⟨areaIndex (1,3,7),true,(77149/250000)⟩, ⟨areaIndex (0,3,9),true,(322271/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(376479/1000000)⟩, ⟨areaIndex (1,3,7),false,(18151/31250)⟩, ⟨areaIndex (2,3,5),true,(362011/500000)⟩,
   ⟨areaIndex (1,3,5),true,(362011/500000)⟩, ⟨areaIndex (0,2,3),true,(698703/1000000)⟩, ⟨areaIndex (0,1,3),true,(698703/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 49,[18, 126, 123],⟨areaIndex (3,5,9),true,(336197/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 125, 124],⟨areaIndex (4,5,9),true,(165281/500000)⟩⟩,
   .regular ⟨.polynomial 1,[170, 138, 12, 149, 119],⟨areaIndex (1,2,3),true,(26523/250000)⟩⟩, .regular ⟨.polynomial 3,[14, 131, 46, 147, 10],⟨areaIndex (0,3,8),true,(33757/250000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 132, 148, 26, 11],⟨areaIndex (3,5,8),true,(75651/500000)⟩⟩, .regular ⟨.polynomial 40,[169, 135, 163, 13, 87],⟨areaIndex (0,3,5),true,(21077/200000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 158, 4, 21, 38, 162, 117],⟨areaIndex (0,4,7),true,(60587/500000)⟩⟩, .regular ⟨.polynomial 9,[171, 11, 140, 18, 163, 4, 122],⟨areaIndex (0,2,7),true,(26257/250000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 157, 8, 12, 144, 48, 91],⟨areaIndex (1,7,9),true,(9111/50000)⟩⟩, .regular ⟨.polynomial 10,[136, 173, 161, 17, 14, 142, 118],⟨areaIndex (0,3,7),true,(146201/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[178, 24, 7, 3, 20, 153, 131],⟨areaIndex (2,4,7),true,(20397/200000)⟩⟩, .regular ⟨.polynomial 44,[8, 28, 20, 145, 40, 140, 94],⟨areaIndex (1,4,8),true,(20403/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(20403/200000)⟩, ⟨areaIndex (2,4,7),true,(20397/200000)⟩, ⟨areaIndex (0,3,7),true,(146201/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(9111/50000)⟩, ⟨areaIndex (0,2,7),true,(26257/250000)⟩, ⟨areaIndex (0,4,7),true,(60587/500000)⟩,
   ⟨areaIndex (0,3,5),true,(21077/200000)⟩, ⟨areaIndex (3,5,8),true,(75651/500000)⟩, ⟨areaIndex (0,3,8),true,(33757/250000)⟩,
   ⟨areaIndex (1,2,3),true,(26523/250000)⟩, ⟨areaIndex (4,5,9),true,(165281/500000)⟩, ⟨areaIndex (3,5,9),true,(336197/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[180, 34, 9, 168, 23, 145, 130],⟨areaIndex (1,5,7),true,(106077/1000000)⟩⟩, .regular ⟨.polynomial 45,[22, 165, 7, 4, 179, 140, 134],⟨areaIndex (5,7,9),true,(127753/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 137, 8, 39, 178, 140, 97],⟨areaIndex (0,8,9),true,(47623/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 138, 24, 40, 44, 141, 98],⟨areaIndex (1,8,9),true,(118401/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[137, 31, 6],⟨areaIndex (1,3,7),false,(36203/62500)⟩⟩, .regular ⟨.polynomial 17,[9, 169, 44],⟨areaIndex (0,2,9),true,(191287/500000)⟩⟩,
   .regular ⟨.polynomial 18,[161, 5, 41],⟨areaIndex (1,4,5),true,(364241/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 3, 143],⟨areaIndex (1,4,9),true,(39177/125000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 153, 43],⟨areaIndex (2,4,5),true,(360149/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 147, 144],⟨areaIndex (3,5,9),true,(168651/500000)⟩⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(26523/250000)⟩⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (3,4,5),false,(137989/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(137989/500000)⟩, ⟨areaIndex (1,2,5),true,(26523/250000)⟩, ⟨areaIndex (3,5,9),true,(168651/500000)⟩,
   ⟨areaIndex (2,4,5),true,(360149/1000000)⟩, ⟨areaIndex (1,4,9),true,(39177/125000)⟩, ⟨areaIndex (1,4,5),true,(364241/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(191287/500000)⟩, ⟨areaIndex (1,3,7),false,(36203/62500)⟩, ⟨areaIndex (1,8,9),true,(118401/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(47623/500000)⟩, ⟨areaIndex (5,7,9),true,(127753/1000000)⟩, ⟨areaIndex (1,5,7),true,(106077/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(639851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[146, 29, 15, 40, 7, 172, 161],⟨areaIndex (2,7,9),true,(194491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[147, 170, 22, 32, 190, 3, 109],⟨areaIndex (2,5,8),false,(646011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[148, 171, 23, 33, 9, 174, 163],⟨areaIndex (2,8,9),true,(61793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[147, 19, 180, 43, 186, 9, 26],⟨areaIndex (4,5,7),true,(42589/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[146, 3, 181, 21, 23, 37, 7],⟨areaIndex (3,5,7),true,(223383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[147, 4, 182, 22, 49, 31, 153],⟨areaIndex (5,7,8),true,(25231/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[14, 159, 47, 175, 42, 21],⟨areaIndex (0,3,8),true,(135651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,5, true⟩,[15, 160, 48, 176, 198, 26, 188],⟨areaIndex (0,5,8),true,(95621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 161, 49, 177, 42, 3],⟨areaIndex (3,5,8),true,(38027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 162, 50, 178, 15, 164, 5],⟨areaIndex (4,5,8),true,(18621/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[147, 6, 22, 178, 47, 169, 36],⟨areaIndex (2,7,8),true,(59591/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59591/500000)⟩, ⟨areaIndex (4,5,8),true,(18621/125000)⟩, ⟨areaIndex (3,5,8),true,(38027/250000)⟩,
   ⟨areaIndex (0,5,8),true,(95621/1000000)⟩, ⟨areaIndex (0,3,8),true,(135651/1000000)⟩, ⟨areaIndex (5,7,8),true,(25231/200000)⟩,
   ⟨areaIndex (3,5,7),true,(223383/1000000)⟩, ⟨areaIndex (4,5,7),true,(42589/250000)⟩, ⟨areaIndex (2,8,9),true,(61793/500000)⟩,
   ⟨areaIndex (2,5,8),false,(646011/1000000)⟩, ⟨areaIndex (2,7,9),true,(194491/1000000)⟩, ⟨areaIndex (2,3,4),false,(639851/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 165, 170, 173, 185, 40, 179],⟨areaIndex (1,7,8),true,(7771/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 7, 170, 39, 205, 48, 203],⟨areaIndex (0,1,7),true,(77553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[121, 8, 171, 40, 120, 14],⟨areaIndex (4,5,7),false,(433421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 8, 3, 172, 179, 169, 168],⟨areaIndex (3,4,7),true,(64661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[148, 163, 166, 6, 30, 196, 192],⟨areaIndex (0,7,8),true,(99033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[149, 164, 167, 7, 38, 18, 188],⟨areaIndex (1,2,8),true,(95969/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 170],⟨areaIndex (0,1,3),true,(698883/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 171],⟨areaIndex (0,2,3),true,(698883/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[172, 13],⟨areaIndex (1,3,5),true,(145201/200000)⟩⟩, .regular ⟨.polynomial 29,[173, 14],⟨areaIndex (2,3,5),true,(145201/200000)⟩⟩,
   .regular ⟨.polynomial 30,[167, 8, 36],⟨areaIndex (1,3,7),false,(144793/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 6, 10],⟨areaIndex (0,1,8),true,(15139/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(15139/40000)⟩, ⟨areaIndex (1,3,7),false,(144793/250000)⟩, ⟨areaIndex (2,3,5),true,(145201/200000)⟩,
   ⟨areaIndex (1,3,5),true,(145201/200000)⟩, ⟨areaIndex (0,2,3),true,(698883/1000000)⟩, ⟨areaIndex (0,1,3),true,(698883/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(95969/1000000)⟩, ⟨areaIndex (0,7,8),true,(99033/1000000)⟩, ⟨areaIndex (3,4,7),true,(64661/500000)⟩,
   ⟨areaIndex (4,5,7),false,(433421/1000000)⟩, ⟨areaIndex (0,1,7),true,(77553/500000)⟩, ⟨areaIndex (1,7,8),true,(7771/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[16, 33, 174],⟨areaIndex (0,3,9),true,(323897/1000000)⟩⟩, .regular ⟨.polynomial 34,[193, 12, 177],⟨areaIndex (1,3,7),true,(4849/15625)⟩⟩,
   .regular ⟨.polynomial 35,[193, 37, 21],⟨areaIndex (1,4,5),true,(369433/1000000)⟩⟩, .regular ⟨.polynomial 36,[188, 15, 179],⟨areaIndex (2,3,7),true,(152591/500000)⟩⟩,
   .regular ⟨.polynomial 37,[185, 16, 21],⟨areaIndex (2,5,8),true,(338337/1000000)⟩⟩, .regular ⟨.polynomial 48,[186, 27, 39],⟨areaIndex (2,5,9),true,(103811/250000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 180, 177],⟨areaIndex (3,5,9),true,(84527/250000)⟩⟩, .regular ⟨.polynomial 38,[20, 179, 178],⟨areaIndex (4,5,9),true,(41871/125000)⟩⟩,
   .regular ⟨.polynomial 1,[224, 192, 12, 203, 173],⟨areaIndex (1,2,3),true,(26529/250000)⟩⟩, .regular ⟨.polynomial 3,[14, 185, 47, 201, 10],⟨areaIndex (0,3,8),true,(67849/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 186, 202, 28, 11],⟨areaIndex (3,5,8),true,(152447/1000000)⟩⟩, .regular ⟨.polynomial 40,[223, 189, 217, 13, 141],⟨areaIndex (0,3,5),true,(105641/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(105641/1000000)⟩, ⟨areaIndex (3,5,8),true,(152447/1000000)⟩, ⟨areaIndex (0,3,8),true,(67849/500000)⟩,
   ⟨areaIndex (1,2,3),true,(26529/250000)⟩, ⟨areaIndex (4,5,9),true,(41871/125000)⟩, ⟨areaIndex (3,5,9),true,(84527/250000)⟩,
   ⟨areaIndex (2,5,9),true,(103811/250000)⟩, ⟨areaIndex (2,5,8),true,(338337/1000000)⟩, ⟨areaIndex (2,3,7),true,(152591/500000)⟩,
   ⟨areaIndex (1,4,5),true,(369433/1000000)⟩, ⟨areaIndex (1,3,7),true,(4849/15625)⟩, ⟨areaIndex (0,3,9),true,(323897/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[218, 46, 216, 4, 21],⟨areaIndex (0,5,9),true,(49643/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 213, 5, 23, 41, 217, 172],⟨areaIndex (0,4,7),true,(61683/500000)⟩⟩,
   .regular ⟨.polynomial 9,[226, 12, 195, 19, 218, 5, 177],⟨areaIndex (0,2,7),true,(26303/250000)⟩⟩, .regular ⟨.polynomial 50,[8, 212, 9, 13, 199, 50, 146],⟨areaIndex (1,7,9),true,(187623/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[191, 228, 216, 18, 15, 197, 173],⟨areaIndex (0,3,7),true,(146599/1000000)⟩⟩, .regular ⟨.polynomial 43,[233, 25, 8, 3, 21, 208, 186],⟨areaIndex (2,4,7),true,(51173/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 31, 21, 200, 43, 195, 149],⟨areaIndex (1,4,8),true,(25687/250000)⟩⟩, .regular ⟨.polynomial 13,[235, 37, 10, 223, 24, 200, 185],⟨areaIndex (1,5,7),true,(2127/20000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 220, 8, 4, 234, 195, 189],⟨areaIndex (5,7,9),true,(16083/125000)⟩⟩, .regular ⟨.polynomial 46,[25, 192, 9, 41, 233, 195, 152],⟨areaIndex (0,8,9),true,(9559/100000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 193, 25, 42, 47, 196, 153],⟨areaIndex (1,8,9),true,(60341/500000)⟩⟩, .regular ⟨.polynomial 14,[192, 33, 6],⟨areaIndex (1,3,7),false,(289387/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(289387/500000)⟩, ⟨areaIndex (1,8,9),true,(60341/500000)⟩, ⟨areaIndex (0,8,9),true,(9559/100000)⟩,
   ⟨areaIndex (5,7,9),true,(16083/125000)⟩, ⟨areaIndex (1,5,7),true,(2127/20000)⟩, ⟨areaIndex (1,4,8),true,(25687/250000)⟩,
   ⟨areaIndex (2,4,7),true,(51173/500000)⟩, ⟨areaIndex (0,3,7),true,(146599/1000000)⟩, ⟨areaIndex (1,7,9),true,(187623/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26303/250000)⟩, ⟨areaIndex (0,4,7),true,(61683/500000)⟩, ⟨areaIndex (0,5,9),true,(49643/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[9, 224, 46],⟨areaIndex (0,2,9),true,(392703/1000000)⟩⟩, .regular ⟨.polynomial 18,[216, 5, 44],⟨areaIndex (1,4,5),true,(184853/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 3, 198],⟨areaIndex (1,4,9),true,(31643/100000)⟩⟩, .regular ⟨.polynomial 20,[9, 208, 46],⟨areaIndex (2,4,5),true,(182851/500000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 202, 199],⟨areaIndex (3,5,9),true,(338447/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(26529/250000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(54799/200000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(317149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[201, 30, 15, 42, 7, 227, 216],⟨areaIndex (2,7,9),true,(99317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[202, 225, 23, 33, 245, 3, 164],⟨areaIndex (2,5,8),false,(161309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[203, 226, 24, 34, 9, 229, 218],⟨areaIndex (2,8,9),true,(24931/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[202, 19, 235, 45, 199, 196],⟨areaIndex (3,7,9),false,(307489/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(307489/500000)⟩, ⟨areaIndex (2,8,9),true,(24931/200000)⟩, ⟨areaIndex (2,5,8),false,(161309/250000)⟩,
   ⟨areaIndex (2,7,9),true,(99317/500000)⟩, ⟨areaIndex (2,3,4),false,(317149/500000)⟩, ⟨areaIndex (3,4,5),false,(54799/200000)⟩,
   ⟨areaIndex (1,2,5),true,(26529/250000)⟩, ⟨areaIndex (3,5,9),true,(338447/1000000)⟩, ⟨areaIndex (2,4,5),true,(182851/500000)⟩,
   ⟨areaIndex (1,4,9),true,(31643/100000)⟩, ⟨areaIndex (1,4,5),true,(184853/500000)⟩, ⟨areaIndex (0,2,9),true,(392703/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[203, 20, 236, 46, 242, 10, 28],⟨areaIndex (4,5,7),true,(21483/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[202, 4, 237, 22, 25, 39, 8],⟨areaIndex (3,5,7),true,(224067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[203, 5, 238, 23, 53, 33, 209],⟨areaIndex (5,7,8),true,(63313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 215, 50, 231, 44, 22],⟨areaIndex (0,3,8),true,(27171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 216, 51, 232, 43, 2],⟨areaIndex (3,5,8),true,(152661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 217, 52, 233, 15, 219, 4],⟨areaIndex (4,5,8),true,(75067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[202, 5, 22, 233, 48, 224, 37],⟨areaIndex (2,7,8),true,(119487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 220, 225, 228, 240, 41, 234],⟨areaIndex (1,7,8),true,(24973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[175, 6, 225, 40, 260, 49, 258],⟨areaIndex (0,1,7),true,(38781/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[176, 7, 226, 41, 175, 14],⟨areaIndex (4,5,7),false,(432569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 7, 3, 227, 234, 224, 223],⟨areaIndex (3,4,7),true,(64751/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[203, 218, 221, 6, 30, 251, 247],⟨areaIndex (0,7,8),true,(49539/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(49539/500000)⟩, ⟨areaIndex (3,4,7),true,(64751/500000)⟩, ⟨areaIndex (4,5,7),false,(432569/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(38781/250000)⟩, ⟨areaIndex (1,7,8),true,(24973/200000)⟩, ⟨areaIndex (2,7,8),true,(119487/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(75067/500000)⟩, ⟨areaIndex (3,5,8),true,(152661/1000000)⟩, ⟨areaIndex (0,3,8),true,(27171/200000)⟩,
   ⟨areaIndex (5,7,8),true,(63313/500000)⟩, ⟨areaIndex (3,5,7),true,(224067/1000000)⟩, ⟨areaIndex (4,5,7),true,(21483/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[204, 219, 222, 7, 39, 18, 243],⟨areaIndex (1,2,8),true,(47987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[13, 219, 223, 225, 37, 253, 36],⟨areaIndex (0,5,8),true,(47931/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 226],⟨areaIndex (0,1,3),true,(43683/62500)⟩⟩, .regular ⟨.polynomial 27,[3, 227],⟨areaIndex (0,2,3),true,(43683/62500)⟩⟩,
   .regular ⟨.polynomial 28,[228, 13],⟨areaIndex (1,3,5),true,(181619/250000)⟩⟩, .regular ⟨.polynomial 29,[229, 14],⟨areaIndex (2,3,5),true,(181619/250000)⟩⟩,
   .regular ⟨.polynomial 30,[223, 9, 37],⟨areaIndex (1,3,7),false,(144689/250000)⟩⟩, .regular ⟨.polynomial 31,[10, 7, 11],⟨areaIndex (0,1,8),true,(379067/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 34, 230],⟨areaIndex (0,3,9),true,(64889/200000)⟩⟩, .regular ⟨.polynomial 34,[249, 13, 233],⟨areaIndex (1,3,7),true,(62173/200000)⟩⟩,
   .regular ⟨.polynomial 35,[249, 38, 21],⟨areaIndex (1,4,5),true,(185607/500000)⟩⟩, .regular ⟨.polynomial 36,[244, 16, 235],⟨areaIndex (2,3,7),true,(305487/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(305487/1000000)⟩, ⟨areaIndex (1,4,5),true,(185607/500000)⟩, ⟨areaIndex (1,3,7),true,(62173/200000)⟩,
   ⟨areaIndex (0,3,9),true,(64889/200000)⟩, ⟨areaIndex (0,1,8),true,(379067/1000000)⟩, ⟨areaIndex (1,3,7),false,(144689/250000)⟩,
   ⟨areaIndex (2,3,5),true,(181619/250000)⟩, ⟨areaIndex (1,3,5),true,(181619/250000)⟩, ⟨areaIndex (0,2,3),true,(43683/62500)⟩,
   ⟨areaIndex (0,1,3),true,(43683/62500)⟩, ⟨areaIndex (0,5,8),true,(47931/500000)⟩, ⟨areaIndex (1,2,8),true,(47987/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[241, 17, 21],⟨areaIndex (2,5,8),true,(339113/1000000)⟩⟩, .regular ⟨.polynomial 48,[242, 28, 40],⟨areaIndex (2,5,9),true,(210149/500000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 236, 233],⟨areaIndex (3,5,9),true,(338661/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 235, 234],⟨areaIndex (4,5,9),true,(168067/500000)⟩⟩,
   .regular ⟨.polynomial 1,[280, 248, 12, 259, 229],⟨areaIndex (1,2,3),true,(53061/500000)⟩⟩, .regular ⟨.polynomial 3,[14, 241, 48, 257, 10],⟨areaIndex (0,3,8),true,(135867/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 242, 258, 28, 11],⟨areaIndex (3,5,8),true,(76371/500000)⟩⟩, .regular ⟨.polynomial 40,[279, 245, 273, 13, 197],⟨areaIndex (0,3,5),true,(52851/500000)⟩⟩,
   .regular ⟨.polynomial 51,[274, 47, 272, 4, 22],⟨areaIndex (0,5,9),true,(99929/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 269, 5, 24, 42, 273, 228],⟨areaIndex (0,4,7),true,(62021/500000)⟩⟩,
   .regular ⟨.polynomial 9,[282, 12, 251, 19, 274, 5, 233],⟨areaIndex (0,2,7),true,(52633/500000)⟩⟩, .regular ⟨.polynomial 50,[8, 268, 9, 13, 255, 51, 202],⟨areaIndex (1,7,9),true,(94841/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(94841/500000)⟩, ⟨areaIndex (0,2,7),true,(52633/500000)⟩, ⟨areaIndex (0,4,7),true,(62021/500000)⟩,
   ⟨areaIndex (0,5,9),true,(99929/1000000)⟩, ⟨areaIndex (0,3,5),true,(52851/500000)⟩, ⟨areaIndex (3,5,8),true,(76371/500000)⟩,
   ⟨areaIndex (0,3,8),true,(135867/1000000)⟩, ⟨areaIndex (1,2,3),true,(53061/500000)⟩, ⟨areaIndex (4,5,9),true,(168067/500000)⟩,
   ⟨areaIndex (3,5,9),true,(338661/1000000)⟩, ⟨areaIndex (2,5,9),true,(210149/500000)⟩, ⟨areaIndex (2,5,8),true,(339113/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[247, 284, 272, 18, 15, 253, 229],⟨areaIndex (0,3,7),true,(18339/125000)⟩⟩, .regular ⟨.polynomial 43,[289, 26, 8, 3, 21, 264, 242],⟨areaIndex (2,4,7),true,(25613/250000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 32, 21, 256, 44, 251, 205],⟨areaIndex (1,4,8),true,(12867/125000)⟩⟩, .regular ⟨.polynomial 13,[291, 37, 10, 279, 24, 256, 241],⟨areaIndex (1,5,7),true,(53213/500000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 276, 8, 4, 290, 251, 245],⟨areaIndex (5,7,9),true,(64487/500000)⟩⟩, .regular ⟨.polynomial 46,[25, 248, 9, 42, 289, 251, 208],⟨areaIndex (0,8,9),true,(5983/62500)⟩⟩,
   .regular ⟨.polynomial 47,[13, 249, 25, 43, 48, 252, 209],⟨areaIndex (1,8,9),true,(60803/500000)⟩⟩, .regular ⟨.polynomial 14,[248, 34, 6],⟨areaIndex (1,3,7),false,(578643/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 280, 47],⟨areaIndex (0,2,9),true,(3969/10000)⟩⟩, .regular ⟨.polynomial 18,[272, 5, 44],⟨areaIndex (1,4,5),true,(37129/100000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 3, 254],⟨areaIndex (1,4,9),true,(158771/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 264, 46],⟨areaIndex (2,4,5),true,(91829/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(91829/250000)⟩, ⟨areaIndex (1,4,9),true,(158771/500000)⟩, ⟨areaIndex (1,4,5),true,(37129/100000)⟩,
   ⟨areaIndex (0,2,9),true,(3969/10000)⟩, ⟨areaIndex (1,3,7),false,(578643/1000000)⟩, ⟨areaIndex (1,8,9),true,(60803/500000)⟩,
   ⟨areaIndex (0,8,9),true,(5983/62500)⟩, ⟨areaIndex (5,7,9),true,(64487/500000)⟩, ⟨areaIndex (1,5,7),true,(53213/500000)⟩,
   ⟨areaIndex (1,4,8),true,(12867/125000)⟩, ⟨areaIndex (2,4,7),true,(25613/250000)⟩, ⟨areaIndex (0,3,7),true,(18339/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[17, 258, 255],⟨areaIndex (3,5,9),true,(169371/500000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(53061/500000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(68381/250000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(158171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[257, 30, 15, 43, 7, 283, 272],⟨areaIndex (2,7,9),true,(25037/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[258, 281, 23, 33, 301, 3, 220],⟨areaIndex (2,5,8),false,(645041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[259, 282, 24, 34, 9, 285, 274],⟨areaIndex (2,8,9),true,(125099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[258, 19, 291, 46, 255, 252],⟨areaIndex (3,7,9),false,(7687/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[259, 20, 292, 47, 298, 10, 28],⟨areaIndex (4,5,7),true,(86139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[258, 4, 293, 22, 25, 39, 8],⟨areaIndex (3,5,7),true,(56059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[259, 5, 294, 23, 44, 33, 265],⟨areaIndex (5,7,8),true,(63403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 271, 51, 287, 44, 22],⟨areaIndex (0,3,8),true,(135911/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(135911/1000000)⟩, ⟨areaIndex (5,7,8),true,(63403/500000)⟩, ⟨areaIndex (3,5,7),true,(56059/250000)⟩,
   ⟨areaIndex (4,5,7),true,(86139/500000)⟩, ⟨areaIndex (3,7,9),false,(7687/12500)⟩, ⟨areaIndex (2,8,9),true,(125099/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(645041/1000000)⟩, ⟨areaIndex (2,7,9),true,(25037/125000)⟩, ⟨areaIndex (2,3,4),false,(158171/250000)⟩,
   ⟨areaIndex (3,4,5),false,(68381/250000)⟩, ⟨areaIndex (1,2,5),true,(53061/500000)⟩, ⟨areaIndex (3,5,9),true,(169371/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 272, 52, 288, 43, 2],⟨areaIndex (3,5,8),true,(152799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 273, 53, 289, 15, 275, 4],⟨areaIndex (4,5,8),true,(37617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[258, 5, 22, 289, 49, 280, 37],⟨areaIndex (2,7,8),true,(119571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 276, 281, 284, 296, 41, 290],⟨areaIndex (1,7,8),true,(3907/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[231, 6, 281, 40, 316, 49, 314],⟨areaIndex (0,1,7),true,(155129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[232, 7, 282, 41, 231, 14],⟨areaIndex (4,5,7),false,(216139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 7, 3, 283, 290, 280, 279],⟨areaIndex (3,4,7),true,(32391/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[259, 274, 277, 6, 30, 307, 303],⟨areaIndex (0,7,8),true,(99091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[260, 275, 278, 7, 39, 18, 299],⟨areaIndex (1,2,8),true,(11997/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[13, 275, 279, 281, 37, 309, 36],⟨areaIndex (0,5,8),true,(2999/31250)⟩⟩,
   .regular ⟨.polynomial 26,[2, 282],⟨areaIndex (0,1,3),true,(698941/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 283],⟨areaIndex (0,2,3),true,(698941/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(698941/1000000)⟩, ⟨areaIndex (0,1,3),true,(698941/1000000)⟩, ⟨areaIndex (0,5,8),true,(2999/31250)⟩,
   ⟨areaIndex (1,2,8),true,(11997/125000)⟩, ⟨areaIndex (0,7,8),true,(99091/1000000)⟩, ⟨areaIndex (3,4,7),true,(32391/250000)⟩,
   ⟨areaIndex (4,5,7),false,(216139/500000)⟩, ⟨areaIndex (0,1,7),true,(155129/1000000)⟩, ⟨areaIndex (1,7,8),true,(3907/31250)⟩,
   ⟨areaIndex (2,7,8),true,(119571/1000000)⟩, ⟨areaIndex (4,5,8),true,(37617/250000)⟩, ⟨areaIndex (3,5,8),true,(152799/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[284, 13],⟨areaIndex (1,3,5),true,(11354/15625)⟩⟩, .regular ⟨.polynomial 29,[285, 14],⟨areaIndex (2,3,5),true,(11354/15625)⟩⟩,
   .regular ⟨.polynomial 30,[279, 9, 37],⟨areaIndex (1,3,7),false,(289319/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 7, 11],⟨areaIndex (0,1,8),true,(94811/250000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 34, 286],⟨areaIndex (0,3,9),true,(324639/1000000)⟩⟩, .regular ⟨.polynomial 34,[305, 13, 289],⟨areaIndex (1,3,7),true,(19439/62500)⟩⟩,
   .regular ⟨.polynomial 35,[305, 38, 21],⟨areaIndex (1,4,5),true,(46463/125000)⟩⟩, .regular ⟨.polynomial 36,[300, 16, 291],⟨areaIndex (2,3,7),true,(305571/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[297, 17, 21],⟨areaIndex (2,5,8),true,(339377/1000000)⟩⟩, .regular ⟨.polynomial 48,[298, 28, 40],⟨areaIndex (2,5,9),true,(42227/100000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 292, 289],⟨areaIndex (3,5,9),true,(338799/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 291, 290],⟨areaIndex (4,5,9),true,(84117/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(84117/250000)⟩, ⟨areaIndex (3,5,9),true,(338799/1000000)⟩, ⟨areaIndex (2,5,9),true,(42227/100000)⟩,
   ⟨areaIndex (2,5,8),true,(339377/1000000)⟩, ⟨areaIndex (2,3,7),true,(305571/1000000)⟩, ⟨areaIndex (1,4,5),true,(46463/125000)⟩,
   ⟨areaIndex (1,3,7),true,(19439/62500)⟩, ⟨areaIndex (0,3,9),true,(324639/1000000)⟩, ⟨areaIndex (0,1,8),true,(94811/250000)⟩,
   ⟨areaIndex (1,3,7),false,(289319/500000)⟩, ⟨areaIndex (2,3,5),true,(11354/15625)⟩, ⟨areaIndex (1,3,5),true,(11354/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 1,[336, 304, 12, 315, 285],⟨areaIndex (1,2,3),true,(26531/250000)⟩⟩, .regular ⟨.polynomial 3,[14, 297, 48, 313, 10],⟨areaIndex (0,3,8),true,(27183/200000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 298, 314, 28, 11],⟨areaIndex (3,5,8),true,(152829/1000000)⟩⟩, .regular ⟨.polynomial 40,[335, 301, 329, 13, 253],⟨areaIndex (0,3,5),true,(4229/40000)⟩⟩,
   .regular ⟨.polynomial 51,[330, 47, 328, 4, 22],⟨areaIndex (0,5,9),true,(50067/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 325, 5, 24, 42, 329, 284],⟨areaIndex (0,4,7),true,(124259/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[338, 12, 307, 19, 330, 5, 289],⟨areaIndex (0,2,7),true,(105283/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 324, 9, 13, 311, 51, 258],⟨areaIndex (1,7,9),true,(95227/500000)⟩⟩,
   .regular ⟨.polynomial 10,[303, 340, 328, 18, 15, 309, 285],⟨areaIndex (0,3,7),true,(146753/1000000)⟩⟩, .regular ⟨.polynomial 43,[345, 26, 8, 3, 21, 320, 298],⟨areaIndex (2,4,7),true,(102487/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 32, 21, 312, 44, 307, 261],⟨areaIndex (1,4,8),true,(20599/200000)⟩⟩, .regular ⟨.polynomial 13,[347, 37, 10, 335, 24, 312, 297],⟨areaIndex (1,5,7),true,(21289/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(21289/200000)⟩, ⟨areaIndex (1,4,8),true,(20599/200000)⟩, ⟨areaIndex (2,4,7),true,(102487/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(146753/1000000)⟩, ⟨areaIndex (1,7,9),true,(95227/500000)⟩, ⟨areaIndex (0,2,7),true,(105283/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(124259/1000000)⟩, ⟨areaIndex (0,5,9),true,(50067/500000)⟩, ⟨areaIndex (0,3,5),true,(4229/40000)⟩,
   ⟨areaIndex (3,5,8),true,(152829/1000000)⟩, ⟨areaIndex (0,3,8),true,(27183/200000)⟩, ⟨areaIndex (1,2,3),true,(26531/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[23, 332, 8, 4, 346, 307, 301],⟨areaIndex (5,7,9),true,(12909/100000)⟩⟩, .regular ⟨.polynomial 46,[25, 304, 9, 42, 345, 307, 264],⟨areaIndex (0,8,9),true,(11973/125000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 305, 25, 43, 48, 308, 265],⟨areaIndex (1,8,9),true,(121987/1000000)⟩⟩, .regular ⟨.polynomial 14,[304, 34, 6],⟨areaIndex (1,3,7),false,(578597/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 336, 47],⟨areaIndex (0,2,9),true,(398579/1000000)⟩⟩, .regular ⟨.polynomial 18,[328, 5, 44],⟨areaIndex (1,4,5),true,(371723/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 3, 310],⟨areaIndex (1,4,9),true,(158991/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 320, 46],⟨areaIndex (2,4,5),true,(73553/200000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 314, 311],⟨areaIndex (3,5,9),true,(338829/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(26531/250000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(4271/15625)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(126447/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(126447/200000)⟩, ⟨areaIndex (3,4,5),false,(4271/15625)⟩, ⟨areaIndex (1,2,5),true,(26531/250000)⟩,
   ⟨areaIndex (3,5,9),true,(338829/1000000)⟩, ⟨areaIndex (2,4,5),true,(73553/200000)⟩, ⟨areaIndex (1,4,9),true,(158991/500000)⟩,
   ⟨areaIndex (1,4,5),true,(371723/1000000)⟩, ⟨areaIndex (0,2,9),true,(398579/1000000)⟩, ⟨areaIndex (1,3,7),false,(578597/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(121987/1000000)⟩, ⟨areaIndex (0,8,9),true,(11973/125000)⟩, ⟨areaIndex (5,7,9),true,(12909/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[313, 30, 15, 43, 7, 339, 328],⟨areaIndex (2,7,9),true,(12559/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[314, 337, 23, 33, 357, 3, 276],⟨areaIndex (2,5,8),false,(128997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[315, 338, 24, 34, 9, 341, 330],⟨areaIndex (2,8,9),true,(31319/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[314, 19, 347, 46, 311, 308],⟨areaIndex (3,7,9),false,(122991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[315, 20, 348, 47, 354, 10, 28],⟨areaIndex (4,5,7),true,(86197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[314, 4, 349, 22, 25, 39, 8],⟨areaIndex (3,5,7),true,(28037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[315, 5, 350, 23, 44, 33, 321],⟨areaIndex (5,7,8),true,(203/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 327, 51, 343, 44, 22],⟨areaIndex (0,3,8),true,(135931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 328, 52, 344, 43, 2],⟨areaIndex (3,5,8),true,(152849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 329, 53, 345, 15, 331, 4],⟨areaIndex (4,5,8),true,(150561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[314, 5, 22, 345, 49, 336, 37],⟨areaIndex (2,7,8),true,(299/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 332, 337, 340, 352, 41, 346],⟨areaIndex (1,7,8),true,(12507/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(12507/100000)⟩, ⟨areaIndex (2,7,8),true,(299/2500)⟩, ⟨areaIndex (4,5,8),true,(150561/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(152849/1000000)⟩, ⟨areaIndex (0,3,8),true,(135931/1000000)⟩, ⟨areaIndex (5,7,8),true,(203/1600)⟩,
   ⟨areaIndex (3,5,7),true,(28037/125000)⟩, ⟨areaIndex (4,5,7),true,(86197/500000)⟩, ⟨areaIndex (3,7,9),false,(122991/200000)⟩,
   ⟨areaIndex (2,8,9),true,(31319/250000)⟩, ⟨areaIndex (2,5,8),false,(128997/200000)⟩, ⟨areaIndex (2,7,9),true,(12559/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[287, 6, 337, 40, 372, 49, 370],⟨areaIndex (0,1,7),true,(15513/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[288, 7, 338, 41, 287, 14],⟨areaIndex (4,5,7),false,(432193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 7, 3, 339, 346, 336, 335],⟨areaIndex (3,4,7),true,(32397/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[315, 330, 333, 6, 30, 363, 359],⟨areaIndex (0,7,8),true,(19819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[12, 330, 334, 336, 36, 364, 35],⟨areaIndex (0,5,8),true,(96003/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 337],⟨areaIndex (0,1,3),true,(139789/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 338],⟨areaIndex (0,2,3),true,(139789/200000)⟩⟩, .regular ⟨.polynomial 28,[339, 12],⟨areaIndex (1,3,5),true,(29069/40000)⟩⟩,
   .regular ⟨.polynomial 29,[340, 13],⟨areaIndex (2,3,5),true,(29069/40000)⟩⟩, .regular ⟨.polynomial 30,[334, 8, 36],⟨areaIndex (1,3,7),false,(144649/250000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 6, 10],⟨areaIndex (0,1,8),true,(75859/200000)⟩⟩, .regular ⟨.polynomial 33,[15, 33, 341],⟨areaIndex (0,3,9),true,(64943/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(64943/200000)⟩, ⟨areaIndex (0,1,8),true,(75859/200000)⟩, ⟨areaIndex (1,3,7),false,(144649/250000)⟩,
   ⟨areaIndex (2,3,5),true,(29069/40000)⟩, ⟨areaIndex (1,3,5),true,(29069/40000)⟩, ⟨areaIndex (0,2,3),true,(139789/200000)⟩,
   ⟨areaIndex (0,1,3),true,(139789/200000)⟩, ⟨areaIndex (0,5,8),true,(96003/1000000)⟩, ⟨areaIndex (0,7,8),true,(19819/200000)⟩,
   ⟨areaIndex (3,4,7),true,(32397/250000)⟩, ⟨areaIndex (4,5,7),false,(432193/1000000)⟩, ⟨areaIndex (0,1,7),true,(15513/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[360, 12, 344],⟨areaIndex (1,3,7),true,(31107/100000)⟩⟩, .regular ⟨.polynomial 35,[360, 37, 20],⟨areaIndex (1,4,5),true,(371839/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[355, 15, 346],⟨areaIndex (2,3,7),true,(191/625)⟩⟩, .regular ⟨.polynomial 37,[352, 16, 20],⟨areaIndex (2,5,8),true,(13579/40000)⟩⟩,
   .regular ⟨.polynomial 48,[353, 27, 39],⟨areaIndex (2,5,9),true,(211517/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 347, 344],⟨areaIndex (3,5,9),true,(338849/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 346, 345],⟨areaIndex (4,5,9),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 1,[391, 359, 12, 370, 340],⟨areaIndex (1,2,3),true,(849/8000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 352, 47, 368, 10],⟨areaIndex (0,3,8),true,(33983/250000)⟩⟩, .regular ⟨.polynomial 4,[13, 353, 369, 27, 11],⟨areaIndex (3,5,8),true,(152861/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[390, 356, 384, 13, 308],⟨areaIndex (0,3,5),true,(52867/500000)⟩⟩, .regular ⟨.polynomial 51,[385, 46, 383, 4, 21],⟨areaIndex (0,5,9),true,(100199/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(100199/1000000)⟩, ⟨areaIndex (0,3,5),true,(52867/500000)⟩, ⟨areaIndex (3,5,8),true,(152861/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(33983/250000)⟩, ⟨areaIndex (1,2,3),true,(849/8000)⟩, ⟨areaIndex (4,5,9),true,(336561/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(338849/1000000)⟩, ⟨areaIndex (2,5,9),true,(211517/500000)⟩, ⟨areaIndex (2,5,8),true,(13579/40000)⟩,
   ⟨areaIndex (2,3,7),true,(191/625)⟩, ⟨areaIndex (1,4,5),true,(371839/1000000)⟩, ⟨areaIndex (1,3,7),true,(31107/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[10, 380, 5, 23, 41, 384, 339],⟨areaIndex (0,4,7),true,(31083/250000)⟩⟩, .regular ⟨.polynomial 9,[393, 12, 362, 19, 385, 5, 344],⟨areaIndex (0,2,7),true,(13161/125000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 379, 9, 13, 366, 50, 313],⟨areaIndex (1,7,9),true,(23843/125000)⟩⟩, .regular ⟨.polynomial 10,[358, 395, 383, 18, 15, 364, 340],⟨areaIndex (0,3,7),true,(146769/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[400, 25, 8, 3, 21, 375, 353],⟨areaIndex (2,4,7),true,(102499/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 31, 21, 367, 43, 362, 316],⟨areaIndex (1,4,8),true,(103013/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[402, 36, 10, 390, 24, 367, 352],⟨areaIndex (1,5,7),true,(26613/250000)⟩⟩, .regular ⟨.polynomial 45,[23, 387, 8, 4, 401, 362, 356],⟨areaIndex (5,7,9),true,(25827/200000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 359, 9, 41, 400, 362, 319],⟨areaIndex (0,8,9),true,(47903/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 360, 25, 42, 47, 363, 320],⟨areaIndex (1,8,9),true,(122139/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[359, 33, 6],⟨areaIndex (1,3,7),false,(28929/50000)⟩⟩, .regular ⟨.polynomial 17,[9, 391, 46],⟨areaIndex (0,2,9),true,(6238/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(6238/15625)⟩, ⟨areaIndex (1,3,7),false,(28929/50000)⟩, ⟨areaIndex (1,8,9),true,(122139/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(47903/500000)⟩, ⟨areaIndex (5,7,9),true,(25827/200000)⟩, ⟨areaIndex (1,5,7),true,(26613/250000)⟩,
   ⟨areaIndex (1,4,8),true,(103013/1000000)⟩, ⟨areaIndex (2,4,7),true,(102499/1000000)⟩, ⟨areaIndex (0,3,7),true,(146769/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23843/125000)⟩, ⟨areaIndex (0,2,7),true,(13161/125000)⟩, ⟨areaIndex (0,4,7),true,(31083/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 18,[383, 5, 43],⟨areaIndex (1,4,5),true,(185923/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 3, 365],⟨areaIndex (1,4,9),true,(39769/125000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 375, 45],⟨areaIndex (2,4,5),true,(367893/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 369, 366],⟨areaIndex (3,5,9),true,(338861/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(849/8000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(632107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[367, 29, 14, 41, 6, 393, 382],⟨areaIndex (2,7,9),true,(20119/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[368, 391, 22, 32, 411, 2, 330],⟨areaIndex (2,5,8),false,(128993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[369, 392, 23, 33, 8, 395, 384],⟨areaIndex (2,8,9),true,(25069/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[368, 18, 401, 44, 365, 362],⟨areaIndex (3,7,9),false,(307477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[369, 19, 402, 45, 408, 9, 27],⟨areaIndex (4,5,7),true,(172427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[368, 4, 403, 21, 24, 38, 7],⟨areaIndex (3,5,7),true,(112159/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(112159/500000)⟩, ⟨areaIndex (4,5,7),true,(172427/1000000)⟩, ⟨areaIndex (3,7,9),false,(307477/500000)⟩,
   ⟨areaIndex (2,8,9),true,(25069/200000)⟩, ⟨areaIndex (2,5,8),false,(128993/200000)⟩, ⟨areaIndex (2,7,9),true,(20119/100000)⟩,
   ⟨areaIndex (2,3,4),false,(632107/1000000)⟩, ⟨areaIndex (1,2,5),true,(849/8000)⟩, ⟨areaIndex (3,5,9),true,(338861/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367893/1000000)⟩, ⟨areaIndex (1,4,9),true,(39769/125000)⟩, ⟨areaIndex (1,4,5),true,(185923/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[369, 5, 404, 22, 43, 32, 375],⟨areaIndex (5,7,8),true,(126899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[14, 381, 49, 397, 43, 21],⟨areaIndex (0,3,8),true,(67969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[15, 382, 50, 398, 42, 2],⟨areaIndex (3,5,8),true,(152869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[16, 383, 51, 399, 14, 385, 4],⟨areaIndex (4,5,8),true,(37647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[368, 5, 21, 399, 103, 390, 36],⟨areaIndex (2,7,8),true,(11961/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 386, 391, 394, 406, 40, 400],⟨areaIndex (1,7,8),true,(125083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[341, 6, 391, 39, 426, 48, 424],⟨areaIndex (0,1,7),true,(155131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 6, 2, 392, 399, 389, 388],⟨areaIndex (3,4,7),true,(32399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[368, 383, 386, 5, 28, 416, 412],⟨areaIndex (0,7,8),true,(99097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[11, 383, 387, 389, 34, 417, 33],⟨areaIndex (0,5,8),true,(48007/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 390],⟨areaIndex (0,1,3),true,(698947/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 391],⟨areaIndex (0,2,3),true,(698947/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(698947/1000000)⟩, ⟨areaIndex (0,1,3),true,(698947/1000000)⟩, ⟨areaIndex (0,5,8),true,(48007/500000)⟩,
   ⟨areaIndex (0,7,8),true,(99097/1000000)⟩, ⟨areaIndex (3,4,7),true,(32399/250000)⟩, ⟨areaIndex (0,1,7),true,(155131/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125083/1000000)⟩, ⟨areaIndex (2,7,8),true,(11961/100000)⟩, ⟨areaIndex (4,5,8),true,(37647/250000)⟩,
   ⟨areaIndex (3,5,8),true,(152869/1000000)⟩, ⟨areaIndex (0,3,8),true,(67969/500000)⟩, ⟨areaIndex (5,7,8),true,(126899/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[392, 11],⟨areaIndex (1,3,5),true,(726749/1000000)⟩⟩, .regular ⟨.polynomial 29,[393, 12],⟨areaIndex (2,3,5),true,(726749/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[387, 7, 34],⟨areaIndex (1,3,7),false,(578579/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 6, 9],⟨areaIndex (0,1,8),true,(379311/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 31, 394],⟨areaIndex (0,3,9),true,(40593/125000)⟩⟩, .regular ⟨.polynomial 34,[413, 11, 397],⟨areaIndex (1,3,7),true,(311083/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[413, 35, 19],⟨areaIndex (1,4,5),true,(371879/1000000)⟩⟩, .regular ⟨.polynomial 37,[404, 14, 18],⟨areaIndex (2,5,8),true,(339509/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[405, 25, 36],⟨areaIndex (2,5,9),true,(16933/40000)⟩⟩, .regular ⟨.polynomial 49,[18, 399, 396],⟨areaIndex (3,5,9),true,(338869/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 398, 397],⟨areaIndex (4,5,9),true,(84147/250000)⟩⟩, .regular ⟨.polynomial 3,[12, 403, 43, 419, 8],⟨areaIndex (0,3,8),true,(135939/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(135939/1000000)⟩, ⟨areaIndex (4,5,9),true,(84147/250000)⟩, ⟨areaIndex (3,5,9),true,(338869/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(16933/40000)⟩, ⟨areaIndex (2,5,8),true,(339509/1000000)⟩, ⟨areaIndex (1,4,5),true,(371879/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(311083/1000000)⟩, ⟨areaIndex (0,3,9),true,(40593/125000)⟩, ⟨areaIndex (0,1,8),true,(379311/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(578579/1000000)⟩, ⟨areaIndex (2,3,5),true,(726749/1000000)⟩, ⟨areaIndex (1,3,5),true,(726749/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 4,[11, 404, 420, 24, 9],⟨areaIndex (3,5,8),true,(152873/1000000)⟩⟩, .regular ⟨.polynomial 40,[441, 407, 435, 11, 359],⟨areaIndex (0,3,5),true,(105737/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 430, 3, 19, 36, 434, 389],⟨areaIndex (0,4,7),true,(124357/1000000)⟩⟩, .regular ⟨.polynomial 9,[443, 9, 412, 16, 435, 55, 394],⟨areaIndex (0,2,7),true,(105289/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 429, 7, 10, 416, 45, 363],⟨areaIndex (1,7,9),true,(190853/1000000)⟩⟩, .regular ⟨.polynomial 10,[408, 445, 433, 15, 12, 414, 390],⟨areaIndex (0,3,7),true,(5871/40000)⟩⟩,
   .regular ⟨.polynomial 43,[450, 22, 58, 3, 18, 425, 403],⟨areaIndex (2,4,7),true,(102503/1000000)⟩⟩, .regular ⟨.polynomial 44,[59, 27, 18, 417, 38, 412, 366],⟨areaIndex (1,4,8),true,(103019/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[452, 32, 60, 440, 21, 417, 402],⟨areaIndex (1,5,7),true,(53227/500000)⟩⟩, .regular ⟨.polynomial 45,[20, 437, 7, 4, 451, 412, 406],⟨areaIndex (5,7,9),true,(129151/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 409, 8, 37, 450, 412, 369],⟨areaIndex (0,8,9),true,(19163/200000)⟩⟩, .regular ⟨.polynomial 47,[63, 410, 22, 38, 42, 413, 370],⟨areaIndex (1,8,9),true,(61099/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(61099/500000)⟩, ⟨areaIndex (0,8,9),true,(19163/200000)⟩, ⟨areaIndex (5,7,9),true,(129151/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(53227/500000)⟩, ⟨areaIndex (1,4,8),true,(103019/1000000)⟩, ⟨areaIndex (2,4,7),true,(102503/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5871/40000)⟩, ⟨areaIndex (1,7,9),true,(190853/1000000)⟩, ⟨areaIndex (0,2,7),true,(105289/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(124357/1000000)⟩, ⟨areaIndex (0,3,5),true,(105737/1000000)⟩, ⟨areaIndex (3,5,8),true,(152873/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 14,[409, 29, 6],⟨areaIndex (1,3,7),false,(578573/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 441, 42],⟨areaIndex (0,2,9),true,(399479/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[433, 5, 39],⟨areaIndex (1,4,5),true,(371881/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 3, 415],⟨areaIndex (1,4,9),true,(318217/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 425, 41],⟨areaIndex (2,4,5),true,(36793/100000)⟩⟩, .regular ⟨.polynomial 21,[16, 419, 416],⟨areaIndex (3,5,9),true,(338873/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(63207/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[416, 25, 13, 36, 5, 442, 431],⟨areaIndex (2,7,9),true,(100641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[417, 440, 20, 28, 460, 51, 379],⟨areaIndex (2,5,8),false,(644957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[416, 16, 449, 38, 455, 6, 22],⟨areaIndex (4,5,7),true,(172437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[415, 2, 450, 18, 20, 32, 4],⟨areaIndex (3,5,7),true,(112163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[416, 3, 451, 19, 37, 27, 422],⟨areaIndex (5,7,8),true,(126907/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(126907/1000000)⟩, ⟨areaIndex (3,5,7),true,(112163/500000)⟩, ⟨areaIndex (4,5,7),true,(172437/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(644957/1000000)⟩, ⟨areaIndex (2,7,9),true,(100641/500000)⟩, ⟨areaIndex (2,3,4),false,(63207/100000)⟩,
   ⟨areaIndex (3,5,9),true,(338873/1000000)⟩, ⟨areaIndex (2,4,5),true,(36793/100000)⟩, ⟨areaIndex (1,4,9),true,(318217/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(371881/1000000)⟩, ⟨areaIndex (0,2,9),true,(399479/1000000)⟩, ⟨areaIndex (1,3,7),false,(578573/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[11, 428, 42, 444, 37, 18],⟨areaIndex (0,3,8),true,(135941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[12, 429, 43, 445, 36, 2],⟨areaIndex (3,5,8),true,(38219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[13, 430, 44, 446, 11, 432, 4],⟨areaIndex (4,5,8),true,(37649/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[415, 5, 18, 446, 150, 437, 31],⟨areaIndex (2,7,8),true,(59807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 433, 438, 441, 453, 34, 447],⟨areaIndex (1,7,8),true,(125087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 5, 1, 438, 445, 435, 434],⟨areaIndex (3,4,7),true,(64799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[414, 429, 432, 4, 24, 462, 458],⟨areaIndex (0,7,8),true,(49549/500000)⟩⟩, .regular ⟨.polynomial 26,[0, 435],⟨areaIndex (0,1,3),true,(174737/250000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 436],⟨areaIndex (0,2,3),true,(174737/250000)⟩⟩, .regular ⟨.polynomial 28,[437, 9],⟨areaIndex (1,3,5),true,(726757/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[438, 10],⟨areaIndex (2,3,5),true,(726757/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 24, 437],⟨areaIndex (0,3,9),true,(81189/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(81189/250000)⟩, ⟨areaIndex (2,3,5),true,(726757/1000000)⟩, ⟨areaIndex (1,3,5),true,(726757/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(174737/250000)⟩, ⟨areaIndex (0,1,3),true,(174737/250000)⟩, ⟨areaIndex (0,7,8),true,(49549/500000)⟩,
   ⟨areaIndex (3,4,7),true,(64799/500000)⟩, ⟨areaIndex (1,7,8),true,(125087/1000000)⟩, ⟨areaIndex (2,7,8),true,(59807/500000)⟩,
   ⟨areaIndex (4,5,8),true,(37649/250000)⟩, ⟨areaIndex (3,5,8),true,(38219/250000)⟩, ⟨areaIndex (0,3,8),true,(135941/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[456, 7, 440],⟨areaIndex (1,3,7),true,(311087/1000000)⟩⟩, .regular ⟨.polynomial 35,[456, 28, 15],⟨areaIndex (1,4,5),true,(371891/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[447, 18, 28],⟨areaIndex (2,5,9),true,(423433/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 441, 438],⟨areaIndex (3,5,9),true,(84719/250000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 440, 439],⟨areaIndex (4,5,9),true,(84149/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 445, 461, 18, 28],⟨areaIndex (3,5,8),true,(152877/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[482, 448, 476, 7, 400],⟨areaIndex (0,3,5),true,(52869/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 471, 2, 60, 27, 475, 430],⟨areaIndex (0,4,7),true,(62183/500000)⟩⟩,
   .regular ⟨.polynomial 9,[484, 7, 453, 12, 476, 96, 435],⟨areaIndex (0,2,7),true,(10529/100000)⟩⟩, .regular ⟨.polynomial 50,[5, 470, 6, 8, 457, 36, 404],⟨areaIndex (1,7,9),true,(190893/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[449, 486, 474, 11, 10, 455, 431],⟨areaIndex (0,3,7),true,(146777/1000000)⟩⟩, .regular ⟨.polynomial 43,[491, 17, 99, 3, 14, 466, 444],⟨areaIndex (2,4,7),true,(12813/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(12813/125000)⟩, ⟨areaIndex (0,3,7),true,(146777/1000000)⟩, ⟨areaIndex (1,7,9),true,(190893/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(10529/100000)⟩, ⟨areaIndex (0,4,7),true,(62183/500000)⟩, ⟨areaIndex (0,3,5),true,(52869/500000)⟩,
   ⟨areaIndex (3,5,8),true,(152877/1000000)⟩, ⟨areaIndex (4,5,9),true,(84149/250000)⟩, ⟨areaIndex (3,5,9),true,(84719/250000)⟩,
   ⟨areaIndex (2,5,9),true,(423433/1000000)⟩, ⟨areaIndex (1,4,5),true,(371891/1000000)⟩, ⟨areaIndex (1,3,7),true,(311087/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 13,[492, 25, 100, 480, 16, 457, 442],⟨areaIndex (1,5,7),true,(21291/200000)⟩⟩, .regular ⟨.polynomial 45,[15, 477, 6, 3, 491, 452, 446],⟨areaIndex (5,7,9),true,(129157/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[447, 67, 3],⟨areaIndex (1,3,7),false,(578571/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 479, 31],⟨areaIndex (0,2,9),true,(99893/250000)⟩⟩,
   .regular ⟨.polynomial 18,[471, 3, 30],⟨areaIndex (1,4,5),true,(92973/250000)⟩⟩, .regular ⟨.polynomial 20,[5, 462, 31],⟨areaIndex (2,4,5),true,(367941/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 456, 453],⟨areaIndex (3,5,9),true,(338877/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(632059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[453, 19, 9, 73, 4, 479, 468],⟨areaIndex (2,7,9),true,(50329/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[452, 11, 485, 74, 491, 4, 16],⟨areaIndex (4,5,7),true,(172439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[451, 1, 486, 13, 15, 23, 3],⟨areaIndex (3,5,7),true,(28041/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[8, 463, 30, 479, 27, 12],⟨areaIndex (0,3,8),true,(67971/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(67971/500000)⟩, ⟨areaIndex (3,5,7),true,(28041/125000)⟩, ⟨areaIndex (4,5,7),true,(172439/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(50329/250000)⟩, ⟨areaIndex (2,3,4),false,(632059/1000000)⟩, ⟨areaIndex (3,5,9),true,(338877/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367941/1000000)⟩, ⟨areaIndex (1,4,5),true,(92973/250000)⟩, ⟨areaIndex (0,2,9),true,(99893/250000)⟩,
   ⟨areaIndex (1,3,7),false,(578571/1000000)⟩, ⟨areaIndex (5,7,9),true,(129157/1000000)⟩, ⟨areaIndex (1,5,7),true,(21291/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[9, 464, 31, 480, 26, 1],⟨areaIndex (3,5,8),true,(76439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 466, 471, 474, 486, 24, 480],⟨areaIndex (1,7,8),true,(3909/31250)⟩⟩,
   .regular ⟨.polynomial 31,[79, 31, 0],⟨areaIndex (0,1,8),true,(379317/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 491, 6],⟨areaIndex (0,2,9),true,(199803/500000)⟩⟩,
   .regular ⟨.polynomial 34,[484, 2, 468],⟨areaIndex (1,3,7),true,(19443/62500)⟩⟩, .regular ⟨.polynomial 48,[474, 8, 15],⟨areaIndex (2,5,9),true,(423473/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 468, 465],⟨areaIndex (3,5,9),true,(169439/500000)⟩⟩, .regular ⟨.polynomial 50,[0, 492, 1, 2, 479, 18, 426],⟨areaIndex (1,7,9),true,(190907/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[512, 9, 120, 500, 36, 477, 462],⟨areaIndex (1,5,7),true,(13307/125000)⟩⟩, .regular ⟨.polynomial 52,[86, 497, 1],⟨areaIndex (0,1,9),true,(219519/500000)⟩⟩,
   .regular ⟨.polynomial 18,[489, 1, 12],⟨areaIndex (1,4,5),true,(74379/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(74379/200000)⟩, ⟨areaIndex (0,1,9),true,(219519/500000)⟩, ⟨areaIndex (1,5,7),true,(13307/125000)⟩,
   ⟨areaIndex (1,7,9),true,(190907/1000000)⟩, ⟨areaIndex (3,5,9),true,(169439/500000)⟩, ⟨areaIndex (2,5,9),true,(423473/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(19443/62500)⟩, ⟨areaIndex (0,2,9),true,(199803/500000)⟩, ⟨areaIndex (0,1,8),true,(379317/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(3909/31250)⟩, ⟨areaIndex (3,5,8),true,(76439/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(174737/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(379317/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(219519/500000)⟩, ⟨areaIndex (0,2,3),true,(174737/250000)⟩, ⟨areaIndex (0,2,9),true,(199803/500000)⟩,
   ⟨areaIndex (0,3,8),true,(67971/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(11997/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(74379/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmppmStage0
