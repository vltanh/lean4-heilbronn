module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmmpStage0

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
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(752524632909/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(408863/1000000)⟩, ⟨areaIndex (2,4,5),false,(880057/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(158503510347/500000000000)⟩, ⟨areaIndex (2,3,5),false,(945024259/1000000000)⟩, ⟨areaIndex (2,3,4),false,(408863/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(927278780399/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(983845249/1000000000)⟩, ⟨areaIndex (1,2,9),false,(8212830339/20000000000)⟩,
   ⟨areaIndex (1,2,4),false,(14127/20000)⟩, ⟨areaIndex (0,2,9),false,(135838356591/200000000000)⟩, ⟨areaIndex (0,2,4),false,(880057/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(448320981203/500000000000)⟩, ⟨areaIndex (0,1,5),false,(138706500869/500000000000)⟩, ⟨areaIndex (0,1,3),false,(432694587461/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(247475367091/1000000000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(119943/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(5531523771/12500000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(18382624587/50000000000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (752524632909/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (408863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (158503510347/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (408863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (927278780399/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (983845249/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (8212830339/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (14127/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (135838356591/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (138706500869/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (247475367091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (5531523771/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (18382624587/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 1 2 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 8 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 3 2 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 0 2 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 4 2 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 4 2 5 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 4 2 7 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 7 2 3 5 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 2 5 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 1 3 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 7 0 1 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 7 1 5 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 9 1 2 3 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 1 2 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 9 1 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 8 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 2 4 5 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 8 3 4 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,3,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,2,5,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,3,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,5,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,5,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (5,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (1,3,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,3,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,8,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (2,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (4,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,1,2,3,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 1 7 2 3 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 7 1 3 5 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 7 3 5 8 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 8 1 3 4 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 4 7 2 3 5 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 4 7 2 3 5 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 4 7 2 5 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (2,4,5,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 22],⟨areaIndex (7,8,9),false,(6107/40000)⟩⟩, .regular ⟨.polynomial 1,[15, 47, 39],⟨areaIndex (0,1,8),false,(49339/100000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 33, 17],⟨areaIndex (1,5,8),false,(555279/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 28, 19],⟨areaIndex (2,7,9),false,(15221/40000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 25, 19],⟨areaIndex (2,5,8),false,(22661/40000)⟩⟩, .regular ⟨.polynomial 4,[5, 29, 20],⟨areaIndex (2,8,9),false,(15221/40000)⟩⟩,
   .regular ⟨.polynomial 5,[60, 34, 56, 47, 16],⟨areaIndex (1,2,3),true,(107761/1000000)⟩⟩, .regular ⟨.polynomial 6,[61, 30, 56, 48, 17],⟨areaIndex (1,2,5),true,(107761/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 31, 36, 35, 12],⟨areaIndex (2,4,9),true,(156379/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 3, 37, 33, 32],⟨areaIndex (2,3,8),false,(60097/125000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 33, 1, 34, 12],⟨areaIndex (2,8,9),true,(61457/500000)⟩⟩, .regular ⟨.polynomial 10,[36, 0, 34, 33, 6],⟨areaIndex (2,7,9),true,(134103/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(134103/1000000)⟩, ⟨areaIndex (2,8,9),true,(61457/500000)⟩, ⟨areaIndex (2,3,8),false,(60097/125000)⟩,
   ⟨areaIndex (2,4,9),true,(156379/1000000)⟩, ⟨areaIndex (1,2,5),true,(107761/1000000)⟩, ⟨areaIndex (1,2,3),true,(107761/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(15221/40000)⟩, ⟨areaIndex (2,5,8),false,(22661/40000)⟩, ⟨areaIndex (2,7,9),false,(15221/40000)⟩,
   ⟨areaIndex (1,5,8),false,(555279/1000000)⟩, ⟨areaIndex (0,1,8),false,(49339/100000)⟩, ⟨areaIndex (7,8,9),false,(6107/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[41, 31, 40, 32, 17],⟨areaIndex (3,5,9),true,(179011/1000000)⟩⟩, .regular ⟨.polynomial 12,[64, 36, 58, 5, 19],⟨areaIndex (0,2,5),true,(51013/500000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 29, 38, 1, 14],⟨areaIndex (3,5,8),true,(30427/200000)⟩⟩, .regular ⟨.polynomial 14,[42, 30, 39, 33, 15],⟨areaIndex (4,5,8),true,(177519/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 4, 48, 38, 15],⟨areaIndex (1,2,7),true,(4323/31250)⟩⟩, .regular ⟨.polynomial 16,[63, 48, 61, 55, 15],⟨areaIndex (3,8,9),true,(52589/500000)⟩⟩,
   .regular ⟨.polynomial 17,[65, 33, 62, 42, 12],⟨areaIndex (0,5,8),true,(68187/500000)⟩⟩, .regular ⟨.polynomial 18,[61, 34, 50, 43, 13],⟨areaIndex (1,5,8),true,(272749/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 35, 51, 44, 17],⟨areaIndex (2,8,9),true,(186911/1000000)⟩⟩, .regular ⟨.polynomial 19,[54, 0, 52, 43, 20],⟨areaIndex (1,2,8),true,(283803/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 9, 56, 50, 22],⟨areaIndex (1,3,9),true,(10789/100000)⟩⟩, .regular ⟨.polynomial 21,[29, 17, 64, 38, 46],⟨areaIndex (1,8,9),false,(495971/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(495971/1000000)⟩, ⟨areaIndex (1,3,9),true,(10789/100000)⟩, ⟨areaIndex (1,2,8),true,(283803/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(186911/1000000)⟩, ⟨areaIndex (1,5,8),true,(272749/1000000)⟩, ⟨areaIndex (0,5,8),true,(68187/500000)⟩,
   ⟨areaIndex (3,8,9),true,(52589/500000)⟩, ⟨areaIndex (1,2,7),true,(4323/31250)⟩, ⟨areaIndex (4,5,8),true,(177519/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(30427/200000)⟩, ⟨areaIndex (0,2,5),true,(51013/500000)⟩, ⟨areaIndex (3,5,9),true,(179011/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[52, 42, 47, 43, 25],⟨areaIndex (3,5,9),true,(53537/250000)⟩⟩, .regular ⟨.polynomial 23,[0, 79, 48, 78, 28, 38, 29],⟨areaIndex (0,1,9),true,(437671/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[56, 7, 46, 73, 53, 72, 30],⟨areaIndex (0,4,8),true,(113061/1000000)⟩⟩, .regular ⟨.polynomial 25,[51, 4, 42, 20, 50, 65, 34],⟨areaIndex (2,8,9),true,(237587/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 63, 50, 80, 75, 64, 37],⟨areaIndex (0,7,8),true,(12173/125000)⟩⟩, .regular ⟨.polynomial 27,[4, 72, 52, 69, 57, 66, 33],⟨areaIndex (1,4,9),true,(311661/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 65, 52, 67, 54, 66, 39],⟨areaIndex (5,7,8),true,(53621/500000)⟩⟩, .regular ⟨.polynomial 29,[53, 1, 3, 67, 19, 66, 30],⟨areaIndex (1,2,4),true,(208127/500000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 65, 17, 15, 56, 71, 22],⟨areaIndex (1,5,7),true,(231989/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 16, 56, 72, 61, 0, 37],⟨areaIndex (1,7,9),true,(61237/500000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 0, 49, 17, 57, 67, 28],⟨areaIndex (1,5,7),true,(293219/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 13, 58, 73, 63, 15, 39],⟨areaIndex (1,8,9),true,(148021/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(148021/500000)⟩, ⟨areaIndex (1,5,7),true,(293219/1000000)⟩, ⟨areaIndex (1,7,9),true,(61237/500000)⟩,
   ⟨areaIndex (1,5,7),true,(231989/1000000)⟩, ⟨areaIndex (1,2,4),true,(208127/500000)⟩, ⟨areaIndex (5,7,8),true,(53621/500000)⟩,
   ⟨areaIndex (1,4,9),true,(311661/1000000)⟩, ⟨areaIndex (0,7,8),true,(12173/125000)⟩, ⟨areaIndex (2,8,9),true,(237587/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(113061/1000000)⟩, ⟨areaIndex (0,1,9),true,(437671/1000000)⟩, ⟨areaIndex (3,5,9),true,(53537/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[89, 60, 74, 22, 82, 28, 40],⟨areaIndex (0,1,8),true,(49123/200000)⟩⟩, .regular ⟨.polynomial 35,[88, 25, 82, 20, 11, 62, 43],⟨areaIndex (0,2,7),true,(98967/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[53, 21, 2, 63, 72, 60, 34],⟨areaIndex (1,5,8),true,(137887/500000)⟩⟩, .regular ⟨.polynomial 37,[32, 54, 77, 62, 17, 14, 45],⟨areaIndex (2,3,8),true,(7129/25000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 55, 75, 63, 18, 58, 46],⟨areaIndex (2,4,8),true,(187093/1000000)⟩⟩, .regular ⟨.polynomial 39,[81, 57, 77, 16, 80, 59, 47],⟨areaIndex (3,4,7),true,(130243/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[72, 11, 62, 64, 71, 59, 44],⟨areaIndex (3,7,8),true,(48891/500000)⟩⟩, .regular ⟨.polynomial 41,[47, 42, 18, 65, 71, 12, 66],⟨areaIndex (3,7,8),false,(164831/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[62, 66, 67, 61, 35, 13, 46],⟨areaIndex (7,8,9),true,(59273/500000)⟩⟩, .regular ⟨.polynomial 43,[65, 0, 20, 62, 64, 14, 1],⟨areaIndex (4,5,9),true,(124109/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 17, 68],⟨areaIndex (0,2,8),true,(289351/1000000)⟩⟩, .regular ⟨.polynomial 45,[93, 91, 29],⟨areaIndex (0,3,9),true,(145589/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(145589/500000)⟩, ⟨areaIndex (0,2,8),true,(289351/1000000)⟩, ⟨areaIndex (4,5,9),true,(124109/500000)⟩,
   ⟨areaIndex (7,8,9),true,(59273/500000)⟩, ⟨areaIndex (3,7,8),false,(164831/1000000)⟩, ⟨areaIndex (3,7,8),true,(48891/500000)⟩,
   ⟨areaIndex (3,4,7),true,(130243/1000000)⟩, ⟨areaIndex (2,4,8),true,(187093/1000000)⟩, ⟨areaIndex (2,3,8),true,(7129/25000)⟩,
   ⟨areaIndex (1,5,8),true,(137887/500000)⟩, ⟨areaIndex (0,2,7),true,(98967/1000000)⟩, ⟨areaIndex (0,1,8),true,(49123/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[56, 54, 71],⟨areaIndex (1,2,5),false,(643921/1000000)⟩⟩, .regular ⟨.polynomial 47,[32, 82, 71],⟨areaIndex (1,2,8),true,(20271/62500)⟩⟩,
   .regular ⟨.polynomial 48,[89, 86, 8],⟨areaIndex (1,3,4),true,(316243/1000000)⟩⟩, .regular ⟨.polynomial 49,[90, 84, 8],⟨areaIndex (1,3,8),true,(141891/500000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 18, 68],⟨areaIndex (1,5,9),true,(694693/1000000)⟩⟩, .regular ⟨.polynomial 51,[86, 19, 8],⟨areaIndex (1,8,9),true,(16701/50000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 78, 39],⟨areaIndex (2,3,5),true,(143259/200000)⟩⟩, .regular ⟨.polynomial 53,[80, 77, 24],⟨areaIndex (2,5,8),true,(146621/500000)⟩⟩,
   .regular ⟨.polynomial 54,[56, 28, 71],⟨areaIndex (2,5,8),false,(210969/500000)⟩⟩, .regular ⟨.polynomial 54,[1, 57, 72],⟨areaIndex (2,8,9),false,(366283/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 73, 13],⟨areaIndex (5,7,9),true,(79697/250000)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [9, 2] ⟨areaIndex (1,2,5),true,(190563/1000000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(190563/1000000)⟩, ⟨areaIndex (5,7,9),true,(79697/250000)⟩, ⟨areaIndex (2,8,9),false,(366283/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(210969/500000)⟩, ⟨areaIndex (2,5,8),true,(146621/500000)⟩, ⟨areaIndex (2,3,5),true,(143259/200000)⟩,
   ⟨areaIndex (1,8,9),true,(16701/50000)⟩, ⟨areaIndex (1,5,9),true,(694693/1000000)⟩, ⟨areaIndex (1,3,8),true,(141891/500000)⟩,
   ⟨areaIndex (1,3,4),true,(316243/1000000)⟩, ⟨areaIndex (1,2,8),true,(20271/62500)⟩, ⟨areaIndex (1,2,5),false,(643921/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 57,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 58,[88],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[76, 10, 108, 25, 116, 74],⟨areaIndex (0,2,8),false,(496259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[74, 22, 36, 16, 15, 91, 82],⟨areaIndex (3,8,9),true,(135131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[1, 86, 35, 26, 16, 92, 0],⟨areaIndex (3,7,9),true,(138541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[72, 50, 26, 13, 106, 93, 88],⟨areaIndex (2,8,9),true,(266353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[72, 7, 32, 31, 15, 86, 85],⟨areaIndex (3,4,7),true,(42437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[73, 82, 13, 28, 73],⟨areaIndex (1,5,8),false,(500259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[74, 83, 14, 29, 8, 68],⟨areaIndex (2,5,8),false,(386869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[75, 84, 15, 30, 18, 89, 88],⟨areaIndex (3,4,8),true,(115389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[46, 25, 36, 103, 78, 12],⟨areaIndex (2,7,9),false,(5042/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[73, 55, 15, 30, 73],⟨areaIndex (4,5,8),false,(199861/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(199861/500000)⟩, ⟨areaIndex (2,7,9),false,(5042/15625)⟩, ⟨areaIndex (3,4,8),true,(115389/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(386869/1000000)⟩, ⟨areaIndex (1,5,8),false,(500259/1000000)⟩, ⟨areaIndex (3,4,7),true,(42437/250000)⟩,
   ⟨areaIndex (2,8,9),true,(266353/1000000)⟩, ⟨areaIndex (3,7,9),true,(138541/1000000)⟩, ⟨areaIndex (3,8,9),true,(135131/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(496259/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,5, false⟩,[3, 41, 94, 97, 23, 4],⟨areaIndex (1,5,7),false,(454593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[4, 42, 95, 98, 96, 7],⟨areaIndex (2,7,9),true,(11543/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 43, 96, 99, 76, 2],⟨areaIndex (4,5,7),false,(553031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,2, true⟩,[75, 90, 9, 19, 26, 83],⟨areaIndex (1,2,8),false,(473439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[76, 91, 10, 20, 16, 23],⟨areaIndex (1,5,8),true,(18391/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[77, 92, 11, 21, 118, 83],⟨areaIndex (1,8,9),false,(439849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[78, 93, 12, 22, 17, 106],⟨areaIndex (2,3,8),false,(25327/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[79, 94, 13, 23, 24, 54],⟨areaIndex (3,5,8),true,(171971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[80, 95, 14, 24, 107, 34],⟨areaIndex (4,5,8),true,(45623/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[6, 50, 98, 0, 72, 104, 7],⟨areaIndex (2,8,9),true,(54273/200000)⟩⟩,
   .regular ⟨.polynomial 0,[104, 37],⟨areaIndex (2,5,9),true,(179599/250000)⟩⟩, .regular ⟨.polynomial 59,[122, 119, 16],⟨areaIndex (1,3,4),true,(88937/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(88937/250000)⟩, ⟨areaIndex (2,5,9),true,(179599/250000)⟩, ⟨areaIndex (2,8,9),true,(54273/200000)⟩,
   ⟨areaIndex (4,5,8),true,(45623/250000)⟩, ⟨areaIndex (3,5,8),true,(171971/1000000)⟩, ⟨areaIndex (2,3,8),false,(25327/62500)⟩,
   ⟨areaIndex (1,8,9),false,(439849/1000000)⟩, ⟨areaIndex (1,5,8),true,(18391/62500)⟩, ⟨areaIndex (1,2,8),false,(473439/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(553031/1000000)⟩, ⟨areaIndex (2,7,9),true,(11543/50000)⟩, ⟨areaIndex (1,5,7),false,(454593/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[32, 7, 4],⟨areaIndex (1,3,5),true,(750009/1000000)⟩⟩, .regular ⟨.polynomial 61,[7, 118, 40],⟨areaIndex (1,7,9),false,(228303/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[46, 30, 6],⟨areaIndex (2,3,5),true,(750373/1000000)⟩⟩, .regular ⟨.polynomial 63,[6, 104, 56],⟨areaIndex (4,5,7),true,(191367/500000)⟩⟩,
   .regular ⟨.polynomial 7,[118, 5, 116, 115, 27],⟨areaIndex (2,4,9),true,(166161/1000000)⟩⟩, .regular ⟨.polynomial 64,[2, 111, 49, 114, 20],⟨areaIndex (2,3,7),true,(248933/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[29, 19, 118, 115, 7],⟨areaIndex (2,3,7),false,(197683/500000)⟩⟩, .regular ⟨.polynomial 10,[116, 9, 8, 113, 22],⟨areaIndex (2,7,9),true,(23793/100000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 111, 120, 112, 30],⟨areaIndex (3,5,9),true,(256319/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 108, 37, 0, 93],⟨areaIndex (3,5,8),true,(38523/200000)⟩⟩,
   .regular ⟨.polynomial 66,[133, 116, 127, 4, 50],⟨areaIndex (1,2,7),true,(192923/1000000)⟩⟩, .regular ⟨.polynomial 67,[0, 30, 134, 3, 4],⟨areaIndex (1,7,9),true,(123569/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(123569/1000000)⟩, ⟨areaIndex (1,2,7),true,(192923/1000000)⟩, ⟨areaIndex (3,5,8),true,(38523/200000)⟩,
   ⟨areaIndex (3,5,9),true,(256319/1000000)⟩, ⟨areaIndex (2,7,9),true,(23793/100000)⟩, ⟨areaIndex (2,3,7),false,(197683/500000)⟩,
   ⟨areaIndex (2,3,7),true,(248933/1000000)⟩, ⟨areaIndex (2,4,9),true,(166161/1000000)⟩, ⟨areaIndex (4,5,7),true,(191367/500000)⟩,
   ⟨areaIndex (2,3,5),true,(750373/1000000)⟩, ⟨areaIndex (1,7,9),false,(228303/1000000)⟩, ⟨areaIndex (1,3,5),true,(750009/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[129, 4, 0, 118, 95],⟨areaIndex (1,2,7),true,(110101/500000)⟩⟩, .regular ⟨.polynomial 68,[136, 52, 130, 32, 53],⟨areaIndex (1,7,9),true,(36263/250000)⟩⟩,
   .regular ⟨.polynomial 69,[134, 39, 0, 10, 25],⟨areaIndex (4,7,9),true,(9367/50000)⟩⟩, .regular ⟨.polynomial 70,[121, 0, 7, 116, 98],⟨areaIndex (2,4,7),true,(259047/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[50, 6, 48, 44, 21],⟨areaIndex (1,5,8),true,(359519/1000000)⟩⟩, .regular ⟨.polynomial 71,[51, 7, 49, 45, 33],⟨areaIndex (2,3,8),true,(145613/500000)⟩⟩,
   .regular ⟨.polynomial 19,[135, 20, 48, 124, 101],⟨areaIndex (1,2,8),true,(184381/500000)⟩⟩, .regular ⟨.polynomial 72,[1, 120, 125, 33, 59],⟨areaIndex (2,4,8),true,(229417/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 40, 22, 34, 25],⟨areaIndex (4,8,9),true,(153773/1000000)⟩⟩, .regular ⟨.polynomial 74,[127, 0, 23, 122, 104],⟨areaIndex (2,4,8),true,(258967/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[125, 9, 17, 145, 134, 142, 20],⟨areaIndex (2,3,4),true,(19527/100000)⟩⟩, .regular ⟨.polynomial 30,[20, 140, 13, 10, 51, 146, 34],⟨areaIndex (2,3,8),true,(153401/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(153401/500000)⟩, ⟨areaIndex (2,3,4),true,(19527/100000)⟩, ⟨areaIndex (2,4,8),true,(258967/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(153773/1000000)⟩, ⟨areaIndex (2,4,8),true,(229417/1000000)⟩, ⟨areaIndex (1,2,8),true,(184381/500000)⟩,
   ⟨areaIndex (2,3,8),true,(145613/500000)⟩, ⟨areaIndex (1,5,8),true,(359519/1000000)⟩, ⟨areaIndex (2,4,7),true,(259047/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(9367/50000)⟩, ⟨areaIndex (1,7,9),true,(36263/250000)⟩, ⟨areaIndex (1,2,7),true,(110101/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[15, 5, 25, 56, 136, 7, 30],⟨areaIndex (2,3,5),true,(754403/1000000)⟩⟩, .regular ⟨.polynomial 76,[24, 131, 15, 12, 57, 134, 41],⟨areaIndex (2,3,7),true,(27697/100000)⟩⟩,
   .regular ⟨.polynomial 77,[125, 0, 46, 135, 17, 132, 39],⟨areaIndex (3,5,8),true,(192641/1000000)⟩⟩, .regular ⟨.polynomial 78,[27, 133, 147, 3, 150, 5, 35],⟨areaIndex (3,4,7),true,(90509/500000)⟩⟩,
   .regular ⟨.polynomial 79,[3, 129, 1, 12, 56, 0, 33],⟨areaIndex (4,5,7),true,(53409/125000)⟩⟩, .regular ⟨.polynomial 80,[20, 13, 30, 1, 141, 0, 52],⟨areaIndex (4,7,9),true,(130197/500000)⟩⟩,
   .regular ⟨.polynomial 81,[58, 0, 129, 14, 31, 131, 56],⟨areaIndex (4,5,7),true,(456643/1000000)⟩⟩, .regular ⟨.polynomial 82,[15, 140, 0],⟨areaIndex (2,4,5),true,(80869/100000)⟩⟩,
   .regular ⟨.polynomial 58,[9],⟨areaIndex (2,4,5),false,(80473/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(80473/100000)⟩, ⟨areaIndex (2,4,5),true,(80869/100000)⟩, ⟨areaIndex (4,5,7),true,(456643/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(130197/500000)⟩, ⟨areaIndex (4,5,7),true,(53409/125000)⟩, ⟨areaIndex (3,4,7),true,(90509/500000)⟩,
   ⟨areaIndex (3,5,8),true,(192641/1000000)⟩, ⟨areaIndex (2,3,7),true,(27697/100000)⟩, ⟨areaIndex (2,3,5),true,(754403/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,5)) (low := (80869/100000))
    (high := (80473/100000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmmpStage0
