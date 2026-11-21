module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127367/1000000),(311367/500000)), ((10657/100000),(201211/500000)), ((56779/125000),(836739/1000000)), ((121331/200000),(907/1000)), ((10657/100000),(390673/500000)), ((121331/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((211049/500000),(836739/1000000)), ((177123/1000000),(636457/1000000)), ((19957/100000),(614211/1000000)), ((158009/500000),(401073/500000)), ((818653/1000000),(1)), ((4217/12500),(368299/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(55022148921/62500000000)⟩, ⟨areaIndex (2,3,5),false,(119719553/125000000)⟩, ⟨areaIndex (1,5,9),false,(48596462443/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(89343/100000)⟩, ⟨areaIndex (1,3,5),false,(99008899/100000000)⟩, ⟨areaIndex (1,3,4),false,(89343/100000)⟩,
   ⟨areaIndex (1,2,9),false,(268920512531/500000000000)⟩, ⟨areaIndex (1,2,5),false,(730169/1000000)⟩, ⟨areaIndex (1,2,4),false,(730169/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(662263283/1000000000)⟩, ⟨areaIndex (0,3,5),false,(872633/1000000)⟩, ⟨areaIndex (0,3,4),false,(10269440973/12500000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(730166063787/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121331/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(1347949011/3906250000)⟩, ⟨areaIndex (0,1,9),true,(126648330661/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(2230559027/12500000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (55022148921/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119719553/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48596462443/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (99008899/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (89343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (268920512531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (730169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (730169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (662263283/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (872633/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (10269440973/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (730166063787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121331/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (1347949011/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (126648330661/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2230559027/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 8 1 2 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 9 2 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 1 3 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 8 1 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,3,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 8 1 2 3 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 3 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 8 0 1 2 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 1 2 3 4

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,5,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,2,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,5,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,5,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 9 2 5 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,5,8,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,5,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,7,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 34, 21],⟨areaIndex (1,2,7),false,(175921/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 32, 26],⟨areaIndex (3,5,7),false,(585757/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 27, 23],⟨areaIndex (5,7,9),false,(101671/200000)⟩⟩, .regular ⟨.polynomial 3,[63, 26, 56, 46, 15],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 27, 33, 29, 5],⟨areaIndex (2,7,9),true,(1181/12500)⟩⟩, .regular ⟨.polynomial 5,[46, 21, 45, 22, 3],⟨areaIndex (1,3,9),true,(111083/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 1, 40, 31, 3],⟨areaIndex (1,2,7),true,(51447/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 52, 30, 63, 50, 54, 9],⟨areaIndex (0,2,8),true,(52789/500000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 42, 35, 2, 39, 45, 14],⟨areaIndex (3,4,7),true,(115693/1000000)⟩⟩, .regular ⟨.polynomial 9,[25, 5, 43, 41, 3, 34, 9],⟨areaIndex (1,3,7),true,(122291/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 24, 41, 45, 0, 34, 9],⟨areaIndex (3,5,8),true,(32663/250000)⟩⟩, .regular ⟨.polynomial 11,[43, 45, 52, 6, 7, 27, 20],⟨areaIndex (5,7,9),true,(202313/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(202313/1000000)⟩, ⟨areaIndex (3,5,8),true,(32663/250000)⟩, ⟨areaIndex (1,3,7),true,(122291/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(115693/1000000)⟩, ⟨areaIndex (0,2,8),true,(52789/500000)⟩, ⟨areaIndex (1,2,7),true,(51447/500000)⟩,
   ⟨areaIndex (1,3,9),true,(111083/1000000)⟩, ⟨areaIndex (2,7,9),true,(1181/12500)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(101671/200000)⟩, ⟨areaIndex (3,5,7),false,(585757/1000000)⟩, ⟨areaIndex (1,2,7),false,(175921/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 2, 43],⟨areaIndex (1,2,3),true,(63637/200000)⟩⟩, .regular ⟨.polynomial 13,[44, 40, 4],⟨areaIndex (2,3,4),true,(301693/1000000)⟩⟩,
   .support 14 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [44, 23] ⟨areaIndex (1,3,8),true,(49191/500000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(63637/200000)⟩⟩,
   .regular ⟨.polynomial 16,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[46],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[30, 38, 68, 71, 76, 9, 58],⟨areaIndex (1,7,8),true,(11737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[30, 9, 67, 72, 80, 7, 4],⟨areaIndex (1,2,8),true,(140997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[31, 10, 68, 73, 67, 37, 9],⟨areaIndex (7,8,9),true,(104649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[31, 53, 12, 15, 78, 14, 74],⟨areaIndex (0,7,8),true,(47661/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[31, 49, 61, 2, 17, 52, 41],⟨areaIndex (3,8,9),true,(95303/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(95303/1000000)⟩, ⟨areaIndex (0,7,8),true,(47661/500000)⟩, ⟨areaIndex (7,8,9),true,(104649/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(140997/1000000)⟩, ⟨areaIndex (1,7,8),true,(11737/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(63637/200000)⟩,
   ⟨areaIndex (1,3,8),true,(49191/500000)⟩, ⟨areaIndex (2,3,4),true,(301693/1000000)⟩, ⟨areaIndex (1,2,3),true,(63637/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[30, 19, 58, 17, 83, 78, 75],⟨areaIndex (0,3,7),true,(37899/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,4, false⟩,[31, 20, 59, 18, 33, 28],⟨areaIndex (1,4,7),false,(22133/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[32, 21, 60, 19, 10, 26],⟨areaIndex (2,5,7),false,(129397/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[33, 22, 61, 20, 69, 13, 45],⟨areaIndex (3,4,7),true,(161759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[34, 23, 62, 21, 69, 60, 45],⟨areaIndex (3,5,7),true,(17947/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[35, 24, 63, 22, 14, 59, 5],⟨areaIndex (3,7,8),true,(127607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 45, 10, 68, 88, 80, 78],⟨areaIndex (0,5,8),true,(117423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[5, 46, 11, 69, 25, 49, 47],⟨areaIndex (3,8,9),true,(47687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 3, 57, 63, 92, 91, 90],⟨areaIndex (0,1,7),true,(119283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 4, 58, 64, 20, 17],⟨areaIndex (1,2,7),true,(130501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[17, 5, 59, 65, 15, 16],⟨areaIndex (3,4,7),false,(456663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[18, 6, 60, 66, 18],⟨areaIndex (3,5,7),false,(107/200)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (3,4,7),false,(456663/1000000)⟩, ⟨areaIndex (1,2,7),true,(130501/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(119283/1000000)⟩, ⟨areaIndex (3,8,9),true,(47687/500000)⟩, ⟨areaIndex (0,5,8),true,(117423/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(127607/1000000)⟩, ⟨areaIndex (3,5,7),true,(17947/62500)⟩, ⟨areaIndex (3,4,7),true,(161759/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(129397/250000)⟩, ⟨areaIndex (1,4,7),false,(22133/31250)⟩, ⟨areaIndex (0,3,7),true,(37899/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 25, 60, 66, 96, 95, 94],⟨areaIndex (0,1,8),true,(101761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 51, 59, 61, 23, 57, 9],⟨areaIndex (3,4,8),true,(35713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 52, 60, 62, 70, 9],⟨areaIndex (3,5,8),true,(44073/250000)⟩⟩, .regular ⟨.polynomial 18,[9, 53],⟨areaIndex (2,3,5),true,(727457/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 18],⟨areaIndex (2,5,9),true,(704499/1000000)⟩⟩, .regular ⟨.polynomial 20,[93, 90, 3],⟨areaIndex (0,3,4),true,(82213/250000)⟩⟩,
   .regular ⟨.polynomial 21,[94, 11, 3],⟨areaIndex (0,3,5),true,(77343/200000)⟩⟩, .regular ⟨.polynomial 22,[12, 20, 57],⟨areaIndex (0,5,7),true,(61149/200000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 34, 75],⟨areaIndex (1,2,3),true,(5403/15625)⟩⟩, .regular ⟨.polynomial 24,[76, 72, 17],⟨areaIndex (2,3,4),true,(347759/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 68, 16],⟨areaIndex (2,3,8),true,(313607/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 72, 31, 78, 30],⟨areaIndex (1,2,7),true,(138993/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(138993/1000000)⟩, ⟨areaIndex (2,3,8),true,(313607/1000000)⟩, ⟨areaIndex (2,3,4),true,(347759/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(5403/15625)⟩, ⟨areaIndex (0,5,7),true,(61149/200000)⟩, ⟨areaIndex (0,3,5),true,(77343/200000)⟩,
   ⟨areaIndex (0,3,4),true,(82213/250000)⟩, ⟨areaIndex (2,5,9),true,(704499/1000000)⟩, ⟨areaIndex (2,3,5),true,(727457/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(44073/250000)⟩, ⟨areaIndex (3,4,8),true,(35713/250000)⟩, ⟨areaIndex (0,1,8),true,(101761/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[79, 7, 77, 73, 31],⟨areaIndex (2,7,9),true,(100843/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 65, 24, 67, 14],⟨areaIndex (0,3,9),true,(97843/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 66, 40, 67, 14],⟨areaIndex (1,3,9),true,(126713/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 69, 80, 71, 32],⟨areaIndex (3,5,9),true,(26457/250000)⟩⟩,
   .regular ⟨.polynomial 29,[110, 12, 9, 36, 56],⟨areaIndex (0,2,5),true,(192609/1000000)⟩⟩, .regular ⟨.polynomial 30,[37, 14, 94, 77, 36],⟨areaIndex (1,5,8),true,(7753/62500)⟩⟩,
   .regular ⟨.polynomial 31,[14, 68, 78, 25, 27],⟨areaIndex (3,5,8),true,(5697/31250)⟩⟩, .regular ⟨.polynomial 32,[30, 80, 11, 86, 19],⟨areaIndex (0,2,7),true,(33051/250000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 25, 16, 19, 40, 108, 60],⟨areaIndex (0,2,8),true,(29133/200000)⟩⟩, .regular ⟨.polynomial 34,[109, 16, 25, 4, 7, 81, 40],⟨areaIndex (0,8,9),true,(51261/500000)⟩⟩,
   .regular ⟨.polynomial 9,[74, 42, 92, 18, 7, 83, 58],⟨areaIndex (1,3,7),true,(75309/500000)⟩⟩, .regular ⟨.polynomial 35,[119, 4, 43, 111, 117, 12, 72],⟨areaIndex (1,3,8),true,(10369/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(10369/100000)⟩, ⟨areaIndex (1,3,7),true,(75309/500000)⟩, ⟨areaIndex (0,8,9),true,(51261/500000)⟩,
   ⟨areaIndex (0,2,8),true,(29133/200000)⟩, ⟨areaIndex (0,2,7),true,(33051/250000)⟩, ⟨areaIndex (3,5,8),true,(5697/31250)⟩,
   ⟨areaIndex (1,5,8),true,(7753/62500)⟩, ⟨areaIndex (0,2,5),true,(192609/1000000)⟩, ⟨areaIndex (3,5,9),true,(26457/250000)⟩,
   ⟨areaIndex (1,3,9),true,(126713/1000000)⟩, ⟨areaIndex (0,3,9),true,(97843/1000000)⟩, ⟨areaIndex (2,7,9),true,(100843/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[20, 94, 101, 11, 44, 76, 69],⟨areaIndex (5,7,9),true,(59803/250000)⟩⟩, .regular ⟨.polynomial 36,[5, 36, 92],⟨areaIndex (0,2,3),true,(471/1250)⟩⟩,
   .regular ⟨.polynomial 37,[114, 31, 7],⟨areaIndex (0,3,5),true,(392727/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 4, 94],⟨areaIndex (1,2,3),true,(382611/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 102, 26],⟨areaIndex (1,3,4),true,(169771/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 45, 79],⟨areaIndex (1,5,7),true,(167209/500000)⟩⟩,
   .support 14 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [19, 75] ⟨areaIndex (1,3,8),true,(55293/500000)⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(382611/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[28],⟨areaIndex (3,4,5),false,(272543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[79, 14, 38, 121, 129, 5, 1],⟨areaIndex (1,2,8),true,(32567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[80, 15, 39, 122, 37, 11, 4],⟨areaIndex (1,7,8),true,(146427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[79, 97, 109, 1, 20, 100, 89],⟨areaIndex (3,8,9),true,(97293/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(97293/1000000)⟩, ⟨areaIndex (1,7,8),true,(146427/1000000)⟩, ⟨areaIndex (1,2,8),true,(32567/200000)⟩,
   ⟨areaIndex (3,4,5),false,(272543/1000000)⟩, ⟨areaIndex (1,2,5),true,(382611/1000000)⟩, ⟨areaIndex (1,3,8),true,(55293/500000)⟩,
   ⟨areaIndex (1,5,7),true,(167209/500000)⟩, ⟨areaIndex (1,3,4),true,(169771/500000)⟩, ⟨areaIndex (1,2,3),true,(382611/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(392727/1000000)⟩, ⟨areaIndex (0,2,3),true,(471/1250)⟩, ⟨areaIndex (5,7,9),true,(59803/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[78, 23, 106, 24, 131, 10, 22],⟨areaIndex (0,3,7),true,(16119/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[79, 24, 107, 25, 36, 16, 15],⟨areaIndex (0,7,8),true,(109549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[80, 25, 108, 26, 81, 76],⟨areaIndex (1,5,7),false,(747893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[81, 26, 109, 27, 7, 75],⟨areaIndex (2,5,7),false,(491329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[82, 27, 110, 28, 11, 30, 94],⟨areaIndex (3,4,7),true,(45819/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[83, 28, 111, 29, 118, 37, 25],⟨areaIndex (3,5,7),true,(307219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[84, 29, 112, 30, 11, 31, 6],⟨areaIndex (3,7,8),true,(137189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[84, 41, 117, 12, 137, 16, 129],⟨areaIndex (0,5,8),true,(124199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[84, 25, 26, 13, 114, 96, 19],⟨areaIndex (7,8,9),true,(10933/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 95, 10, 27, 30, 29, 97],⟨areaIndex (3,8,9),true,(99703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[65, 4, 107, 113, 18, 14],⟨areaIndex (1,2,7),true,(6277/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[66, 5, 108, 114, 64, 14],⟨areaIndex (3,4,7),false,(453233/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(453233/1000000)⟩, ⟨areaIndex (1,2,7),true,(6277/40000)⟩, ⟨areaIndex (3,8,9),true,(99703/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(10933/100000)⟩, ⟨areaIndex (0,5,8),true,(124199/1000000)⟩, ⟨areaIndex (3,7,8),true,(137189/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(307219/1000000)⟩, ⟨areaIndex (3,4,7),true,(45819/250000)⟩, ⟨areaIndex (2,5,7),false,(491329/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(747893/1000000)⟩, ⟨areaIndex (0,7,8),true,(109549/1000000)⟩, ⟨areaIndex (0,3,7),true,(16119/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[67, 29, 108, 37, 20, 16],⟨areaIndex (1,2,8),true,(42881/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 99, 107, 109, 39, 105, 8],⟨areaIndex (3,4,8),true,(158309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 100, 108, 110, 46, 8],⟨areaIndex (3,5,8),true,(97923/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 101],⟨areaIndex (2,3,5),true,(737039/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[102, 7],⟨areaIndex (2,5,9),true,(35459/50000)⟩⟩, .regular ⟨.polynomial 20,[141, 138, 3],⟨areaIndex (0,3,4),true,(344309/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[142, 10, 3],⟨areaIndex (0,3,5),true,(82609/200000)⟩⟩, .regular ⟨.polynomial 22,[11, 17, 105],⟨areaIndex (0,5,7),true,(81687/250000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 33, 123],⟨areaIndex (1,2,3),true,(400543/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 131, 119],⟨areaIndex (1,2,4),true,(89381/250000)⟩⟩,
   .regular ⟨.polynomial 41,[27, 132, 8],⟨areaIndex (1,3,4),true,(72379/200000)⟩⟩, .regular ⟨.polynomial 24,[126, 122, 18],⟨areaIndex (2,3,4),true,(92319/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(92319/250000)⟩, ⟨areaIndex (1,3,4),true,(72379/200000)⟩, ⟨areaIndex (1,2,4),true,(89381/250000)⟩,
   ⟨areaIndex (1,2,3),true,(400543/1000000)⟩, ⟨areaIndex (0,5,7),true,(81687/250000)⟩, ⟨areaIndex (0,3,5),true,(82609/200000)⟩,
   ⟨areaIndex (0,3,4),true,(344309/1000000)⟩, ⟨areaIndex (2,5,9),true,(35459/50000)⟩, ⟨areaIndex (2,3,5),true,(737039/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(97923/500000)⟩, ⟨areaIndex (3,4,8),true,(158309/1000000)⟩, ⟨areaIndex (1,2,8),true,(42881/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[127, 118, 17],⟨areaIndex (2,3,8),true,(323189/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 122, 29, 128, 80],⟨areaIndex (1,2,7),true,(162441/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[129, 9, 127, 123, 81],⟨areaIndex (2,7,9),true,(101323/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 115, 26, 117, 15],⟨areaIndex (0,3,9),true,(25931/250000)⟩⟩,
   .regular ⟨.polynomial 5,[141, 116, 41, 48, 64],⟨areaIndex (1,3,9),true,(135249/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 119, 130, 121, 82],⟨areaIndex (3,5,9),true,(13383/125000)⟩⟩,
   .regular ⟨.polynomial 29,[160, 14, 11, 34, 106],⟨areaIndex (0,2,5),true,(14303/62500)⟩⟩, .regular ⟨.polynomial 30,[35, 16, 144, 127, 86],⟨areaIndex (1,5,8),true,(7241/50000)⟩⟩,
   .regular ⟨.polynomial 42,[132, 2, 15, 124, 87],⟨areaIndex (4,5,9),true,(2113/20000)⟩⟩, .regular ⟨.polynomial 31,[17, 119, 129, 27, 29],⟨areaIndex (3,5,8),true,(197659/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[33, 131, 14, 137, 70],⟨areaIndex (0,2,7),true,(140859/1000000)⟩⟩, .regular ⟨.polynomial 34,[159, 18, 25, 4, 7, 131, 90],⟨areaIndex (0,8,9),true,(27127/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(27127/250000)⟩, ⟨areaIndex (0,2,7),true,(140859/1000000)⟩, ⟨areaIndex (3,5,8),true,(197659/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(2113/20000)⟩, ⟨areaIndex (1,5,8),true,(7241/50000)⟩, ⟨areaIndex (0,2,5),true,(14303/62500)⟩,
   ⟨areaIndex (3,5,9),true,(13383/125000)⟩, ⟨areaIndex (1,3,9),true,(135249/1000000)⟩, ⟨areaIndex (0,3,9),true,(25931/250000)⟩,
   ⟨areaIndex (2,7,9),true,(101323/1000000)⟩, ⟨areaIndex (1,2,7),true,(162441/1000000)⟩, ⟨areaIndex (2,3,8),true,(323189/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[124, 40, 142, 20, 7, 133, 108],⟨areaIndex (1,3,7),true,(161141/1000000)⟩⟩, .regular ⟨.polynomial 35,[169, 3, 41, 161, 167, 12, 122],⟨areaIndex (1,3,8),true,(1798/15625)⟩⟩,
   .regular ⟨.polynomial 43,[14, 144, 15, 11, 16, 126, 119],⟨areaIndex (4,7,9),true,(15743/100000)⟩⟩, .regular ⟨.polynomial 11,[23, 145, 152, 12, 43, 127, 120],⟨areaIndex (5,7,9),true,(62511/250000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 39, 143],⟨areaIndex (0,2,3),true,(395049/1000000)⟩⟩, .regular ⟨.polynomial 37,[165, 33, 7],⟨areaIndex (0,3,5),true,(207429/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 5, 145],⟨areaIndex (1,2,3),true,(208291/500000)⟩⟩, .regular ⟨.polynomial 44,[47, 121, 26],⟨areaIndex (1,5,9),true,(553949/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[122, 150, 17],⟨areaIndex (1,2,7),false,(343519/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 155, 31],⟨areaIndex (1,3,4),true,(366381/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 47, 132],⟨areaIndex (1,5,7),true,(384247/1000000)⟩⟩, .regular ⟨.polynomial 46,[146, 20, 8],⟨areaIndex (2,4,9),true,(351753/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(351753/1000000)⟩, ⟨areaIndex (1,5,7),true,(384247/1000000)⟩, ⟨areaIndex (1,3,4),true,(366381/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(343519/1000000)⟩, ⟨areaIndex (1,5,9),true,(553949/1000000)⟩, ⟨areaIndex (1,2,3),true,(208291/500000)⟩,
   ⟨areaIndex (0,3,5),true,(207429/500000)⟩, ⟨areaIndex (0,2,3),true,(395049/1000000)⟩, ⟨areaIndex (5,7,9),true,(62511/250000)⟩,
   ⟨areaIndex (4,7,9),true,(15743/100000)⟩, ⟨areaIndex (1,3,8),true,(1798/15625)⟩, ⟨areaIndex (1,3,7),true,(161141/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[5],⟨areaIndex (1,2,5),true,(208291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[131, 15, 41, 173, 88, 12, 2],⟨areaIndex (1,7,8),true,(76739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[132, 16, 42, 174, 177, 21, 6],⟨areaIndex (1,8,9),true,(173411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[129, 24, 157, 25, 182, 10, 23],⟨areaIndex (0,3,7),true,(84087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[130, 25, 158, 26, 131, 126],⟨areaIndex (1,5,7),false,(373513/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[131, 26, 159, 27, 4, 125],⟨areaIndex (2,5,7),false,(241901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[132, 27, 160, 28, 8, 30, 144],⟨areaIndex (3,4,7),true,(192273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[133, 28, 161, 29, 168, 39, 25],⟨areaIndex (3,5,7),true,(9691/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[134, 29, 162, 30, 18, 31, 46],⟨areaIndex (3,7,8),true,(70621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[134, 43, 167, 19, 187, 15, 179],⟨areaIndex (0,5,8),true,(126503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[134, 24, 26, 20, 164, 146, 18],⟨areaIndex (7,8,9),true,(27813/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 145, 9, 27, 30, 29, 147],⟨areaIndex (3,8,9),true,(101149/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(101149/1000000)⟩, ⟨areaIndex (7,8,9),true,(27813/250000)⟩, ⟨areaIndex (0,5,8),true,(126503/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(70621/500000)⟩, ⟨areaIndex (3,5,7),true,(9691/31250)⟩, ⟨areaIndex (3,4,7),true,(192273/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(241901/500000)⟩, ⟨areaIndex (1,5,7),false,(373513/500000)⟩, ⟨areaIndex (0,3,7),true,(84087/500000)⟩,
   ⟨areaIndex (1,8,9),true,(173411/1000000)⟩, ⟨areaIndex (1,7,8),true,(76739/500000)⟩, ⟨areaIndex (1,2,5),true,(208291/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[115, 4, 157, 163, 19, 29],⟨areaIndex (0,2,7),true,(28997/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[116, 5, 158, 164, 18, 12],⟨areaIndex (1,2,7),true,(85429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 148, 156, 158, 13, 15],⟨areaIndex (1,5,8),true,(153941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 149, 157, 159, 39, 155, 8],⟨areaIndex (3,4,8),true,(16519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 150, 158, 160, 48, 8],⟨areaIndex (3,5,8),true,(201291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[11, 151, 159, 161, 17, 32, 26],⟨areaIndex (4,8,9),true,(162911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 152, 160, 162, 49, 26],⟨areaIndex (5,8,9),true,(184389/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 153],⟨areaIndex (2,3,5),true,(185273/250000)⟩⟩,
   .regular ⟨.polynomial 19,[154, 9],⟨areaIndex (2,5,9),true,(355551/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 17, 172],⟨areaIndex (0,2,3),true,(406159/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[194, 12, 5],⟨areaIndex (0,3,5),true,(210397/500000)⟩⟩, .regular ⟨.polynomial 48,[13, 35, 4],⟨areaIndex (0,5,9),true,(2097/5000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(2097/5000)⟩, ⟨areaIndex (0,3,5),true,(210397/500000)⟩, ⟨areaIndex (0,2,3),true,(406159/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(355551/500000)⟩, ⟨areaIndex (2,3,5),true,(185273/250000)⟩, ⟨areaIndex (5,8,9),true,(184389/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(162911/1000000)⟩, ⟨areaIndex (3,5,8),true,(201291/1000000)⟩, ⟨areaIndex (3,4,8),true,(16519/100000)⟩,
   ⟨areaIndex (1,5,8),true,(153941/1000000)⟩, ⟨areaIndex (1,2,7),true,(85429/500000)⟩, ⟨areaIndex (0,2,7),true,(28997/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[10, 35, 175],⟨areaIndex (1,2,3),true,(424999/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 179, 46],⟨areaIndex (1,2,9),true,(365181/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 24, 160],⟨areaIndex (1,5,7),true,(400419/1000000)⟩⟩, .regular ⟨.polynomial 24,[178, 174, 20],⟨areaIndex (2,3,4),true,(378273/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[179, 170, 19],⟨areaIndex (2,3,8),true,(163621/500000)⟩⟩, .regular ⟨.polynomial 50,[7, 174, 46, 180, 132],⟨areaIndex (0,2,7),true,(74201/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 175, 29, 181, 133],⟨areaIndex (1,2,7),true,(173447/1000000)⟩⟩, .regular ⟨.polynomial 4,[182, 10, 180, 176, 134],⟨areaIndex (2,7,9),true,(1269/12500)⟩⟩,
   .regular ⟨.polynomial 51,[9, 168, 28, 50, 116],⟨areaIndex (0,3,9),true,(53401/500000)⟩⟩, .regular ⟨.polynomial 5,[194, 169, 44, 51, 117],⟨areaIndex (1,3,9),true,(137703/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 172, 183, 174, 135],⟨areaIndex (3,5,9),true,(107587/1000000)⟩⟩, .regular ⟨.polynomial 52,[213, 14, 11, 34, 157],⟨areaIndex (0,2,5),true,(123901/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(123901/500000)⟩, ⟨areaIndex (3,5,9),true,(107587/1000000)⟩, ⟨areaIndex (1,3,9),true,(137703/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(53401/500000)⟩, ⟨areaIndex (2,7,9),true,(1269/12500)⟩, ⟨areaIndex (1,2,7),true,(173447/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(74201/500000)⟩, ⟨areaIndex (2,3,8),true,(163621/500000)⟩, ⟨areaIndex (2,3,4),true,(378273/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(400419/1000000)⟩, ⟨areaIndex (1,2,9),true,(365181/1000000)⟩, ⟨areaIndex (1,2,3),true,(424999/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[35, 170, 9, 180, 30],⟨areaIndex (1,5,8),true,(157049/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 171, 181, 29, 31],⟨areaIndex (3,5,8),true,(20207/100000)⟩⟩,
   .regular ⟨.polynomial 54,[182, 46, 17, 172, 32],⟨areaIndex (5,8,9),true,(92379/500000)⟩⟩, .regular ⟨.polynomial 55,[184, 36, 173, 13, 183, 193, 161],⟨areaIndex (2,7,8),true,(4681/50000)⟩⟩,
   .regular ⟨.polynomial 34,[212, 19, 28, 4, 7, 184, 143],⟨areaIndex (0,8,9),true,(111499/1000000)⟩⟩, .regular ⟨.polynomial 9,[177, 40, 195, 21, 7, 186, 161],⟨areaIndex (1,3,7),true,(10371/62500)⟩⟩,
   .regular ⟨.polynomial 35,[222, 4, 41, 214, 220, 13, 175],⟨areaIndex (1,3,8),true,(30119/250000)⟩⟩, .regular ⟨.polynomial 10,[18, 177, 194, 6, 1, 187, 46],⟨areaIndex (3,5,8),true,(202499/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 198, 205, 12, 43, 180, 173],⟨areaIndex (5,7,9),true,(63891/250000)⟩⟩, .regular ⟨.polynomial 36,[15, 41, 196],⟨areaIndex (0,2,3),true,(51197/125000)⟩⟩,
   .regular ⟨.polynomial 56,[36, 5, 7],⟨areaIndex (0,5,9),true,(10569/25000)⟩⟩, .regular ⟨.polynomial 12,[16, 5, 198],⟨areaIndex (1,2,3),true,(432383/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(432383/1000000)⟩, ⟨areaIndex (0,5,9),true,(10569/25000)⟩, ⟨areaIndex (0,2,3),true,(51197/125000)⟩,
   ⟨areaIndex (5,7,9),true,(63891/250000)⟩, ⟨areaIndex (3,5,8),true,(202499/1000000)⟩, ⟨areaIndex (1,3,8),true,(30119/250000)⟩,
   ⟨areaIndex (1,3,7),true,(10371/62500)⟩, ⟨areaIndex (0,8,9),true,(111499/1000000)⟩, ⟨areaIndex (2,7,8),true,(4681/50000)⟩,
   ⟨areaIndex (5,8,9),true,(92379/500000)⟩, ⟨areaIndex (3,5,8),true,(20207/100000)⟩, ⟨areaIndex (1,5,8),true,(157049/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[47, 174, 27],⟨areaIndex (1,5,9),true,(294921/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 207, 33],⟨areaIndex (1,3,4),true,(189333/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 48, 184],⟨areaIndex (1,5,7),true,(403527/1000000)⟩⟩, .regular ⟨.polynomial 57,[202, 11, 42],⟨areaIndex (2,3,8),true,(163931/500000)⟩⟩,
   .regular ⟨.polynomial 58,[196, 12, 186],⟨areaIndex (2,5,7),true,(13981/50000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (1,2,5),true,(432383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[184, 10, 44, 226, 141, 12, 3],⟨areaIndex (1,7,8),true,(156339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[185, 11, 45, 227, 230, 21, 6],⟨areaIndex (1,8,9),true,(35523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[182, 24, 210, 25, 235, 10, 23],⟨areaIndex (0,3,7),true,(86339/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[183, 25, 211, 26, 184, 179],⟨areaIndex (1,5,7),false,(74667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[184, 26, 212, 27, 4, 178],⟨areaIndex (2,5,7),false,(60043/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[185, 27, 213, 28, 9, 31, 197],⟨areaIndex (3,4,7),true,(24531/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(24531/125000)⟩, ⟨areaIndex (2,5,7),false,(60043/125000)⟩, ⟨areaIndex (1,5,7),false,(74667/100000)⟩,
   ⟨areaIndex (0,3,7),true,(86339/500000)⟩, ⟨areaIndex (1,8,9),true,(35523/200000)⟩, ⟨areaIndex (1,7,8),true,(156339/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(432383/1000000)⟩, ⟨areaIndex (2,5,7),true,(13981/50000)⟩, ⟨areaIndex (2,3,8),true,(163931/500000)⟩,
   ⟨areaIndex (1,5,7),true,(403527/1000000)⟩, ⟨areaIndex (1,3,4),true,(189333/500000)⟩, ⟨areaIndex (1,5,9),true,(294921/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[186, 28, 214, 29, 221, 40, 25],⟨areaIndex (3,5,7),true,(31133/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[187, 29, 215, 30, 18, 9, 49],⟨areaIndex (3,7,8),true,(71999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[186, 18, 25, 19, 216, 198, 17],⟨areaIndex (7,8,9),true,(112781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[186, 45, 7, 221, 241, 233, 16],⟨areaIndex (0,5,8),true,(5093/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 198, 9, 27, 30, 29, 200],⟨areaIndex (3,8,9),true,(50811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[168, 4, 12, 216, 245, 244, 243],⟨areaIndex (0,1,7),true,(119341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[169, 5, 13, 217, 20, 30],⟨areaIndex (0,2,7),true,(151677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[170, 6, 14, 218, 19, 13],⟨areaIndex (1,2,7),true,(88817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[171, 7, 15, 219, 217, 47],⟨areaIndex (2,7,9),true,(6349/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[172, 8, 16, 220, 172],⟨areaIndex (3,5,7),false,(26719/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 204, 30, 214, 16, 19],⟨areaIndex (1,5,8),true,(161841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 205, 31, 215, 43, 211, 11],⟨areaIndex (3,4,8),true,(84111/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(84111/500000)⟩, ⟨areaIndex (1,5,8),true,(161841/1000000)⟩, ⟨areaIndex (3,5,7),false,(26719/50000)⟩,
   ⟨areaIndex (2,7,9),true,(6349/62500)⟩, ⟨areaIndex (1,2,7),true,(88817/500000)⟩, ⟨areaIndex (0,2,7),true,(151677/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(119341/1000000)⟩, ⟨areaIndex (3,8,9),true,(50811/500000)⟩, ⟨areaIndex (0,5,8),true,(5093/40000)⟩,
   ⟨areaIndex (7,8,9),true,(112781/1000000)⟩, ⟨areaIndex (3,7,8),true,(71999/500000)⟩, ⟨areaIndex (3,5,7),true,(31133/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 206, 32, 216, 52, 11],⟨areaIndex (3,5,8),true,(2547/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 207, 33, 217, 52, 28],⟨areaIndex (5,8,9),true,(187157/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 208],⟨areaIndex (2,3,5),true,(92981/125000)⟩⟩, .regular ⟨.polynomial 19,[209, 12],⟨areaIndex (2,5,9),true,(712631/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 19, 227],⟨areaIndex (0,2,3),true,(83471/200000)⟩⟩, .regular ⟨.polynomial 21,[249, 13, 4],⟨areaIndex (0,3,5),true,(84817/200000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 37, 4],⟨areaIndex (0,5,9),true,(425981/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 37, 230],⟨areaIndex (1,2,3),true,(43657/100000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 234, 11],⟨areaIndex (1,2,9),true,(186109/500000)⟩⟩, .regular ⟨.polynomial 0,[207, 235, 12],⟨areaIndex (1,2,7),false,(171629/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 27, 216],⟨areaIndex (1,5,7),true,(20559/50000)⟩⟩, .regular ⟨.polynomial 24,[234, 230, 23],⟨areaIndex (2,3,4),true,(47781/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(47781/125000)⟩, ⟨areaIndex (1,5,7),true,(20559/50000)⟩, ⟨areaIndex (1,2,7),false,(171629/500000)⟩,
   ⟨areaIndex (1,2,9),true,(186109/500000)⟩, ⟨areaIndex (1,2,3),true,(43657/100000)⟩, ⟨areaIndex (0,5,9),true,(425981/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(84817/200000)⟩, ⟨areaIndex (0,2,3),true,(83471/200000)⟩, ⟨areaIndex (2,5,9),true,(712631/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(92981/125000)⟩, ⟨areaIndex (5,8,9),true,(187157/1000000)⟩, ⟨areaIndex (3,5,8),true,(2547/12500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[235, 44, 22],⟨areaIndex (2,3,8),true,(165309/500000)⟩⟩, .regular ⟨.polynomial 50,[8, 32, 49, 236, 188],⟨areaIndex (0,2,7),true,(6163/40000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 33, 32, 237, 189],⟨areaIndex (1,2,7),true,(7157/40000)⟩⟩, .regular ⟨.polynomial 4,[238, 11, 236, 34, 190],⟨areaIndex (2,7,9),true,(101741/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 224, 31, 53, 18],⟨areaIndex (0,3,9),true,(10857/100000)⟩⟩, .regular ⟨.polynomial 5,[250, 225, 47, 54, 19],⟨areaIndex (1,3,9),true,(69493/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 228, 239, 230, 191],⟨areaIndex (3,5,9),true,(53971/500000)⟩⟩, .regular ⟨.polynomial 52,[269, 15, 12, 37, 213],⟨areaIndex (0,2,5),true,(51539/200000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 226, 9, 236, 33],⟨areaIndex (1,5,8),true,(163323/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 227, 237, 32, 34],⟨areaIndex (3,5,8),true,(102147/500000)⟩⟩,
   .regular ⟨.polynomial 55,[41, 38, 228, 13, 238, 248, 216],⟨areaIndex (2,7,8),true,(95613/1000000)⟩⟩, .regular ⟨.polynomial 34,[267, 19, 30, 3, 6, 239, 198],⟨areaIndex (0,8,9),true,(4523/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(4523/40000)⟩, ⟨areaIndex (2,7,8),true,(95613/1000000)⟩, ⟨areaIndex (3,5,8),true,(102147/500000)⟩,
   ⟨areaIndex (1,5,8),true,(163323/1000000)⟩, ⟨areaIndex (0,2,5),true,(51539/200000)⟩, ⟨areaIndex (3,5,9),true,(53971/500000)⟩,
   ⟨areaIndex (1,3,9),true,(69493/500000)⟩, ⟨areaIndex (0,3,9),true,(10857/100000)⟩, ⟨areaIndex (2,7,9),true,(101741/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(7157/40000)⟩, ⟨areaIndex (0,2,7),true,(6163/40000)⟩, ⟨areaIndex (2,3,8),true,(165309/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[232, 42, 250, 21, 6, 43, 216],⟨areaIndex (1,3,7),true,(168401/1000000)⟩⟩, .regular ⟨.polynomial 35,[277, 3, 43, 269, 275, 12, 230],⟨areaIndex (1,3,8),true,(61601/500000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 232, 249, 5, 1, 242, 16],⟨areaIndex (3,5,8),true,(52039/250000)⟩⟩, .regular ⟨.polynomial 11,[24, 253, 260, 11, 45, 235, 228],⟨areaIndex (5,7,9),true,(258373/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 43, 251],⟨areaIndex (0,2,3),true,(419753/1000000)⟩⟩, .regular ⟨.polynomial 37,[273, 37, 2],⟨areaIndex (0,3,5),true,(428481/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 5, 253],⟨areaIndex (1,2,3),true,(220163/500000)⟩⟩, .regular ⟨.polynomial 44,[49, 229, 27],⟨areaIndex (1,5,9),true,(151793/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 262, 32],⟨areaIndex (1,3,4),true,(48053/125000)⟩⟩, .regular ⟨.polynomial 39,[12, 50, 239],⟨areaIndex (1,5,7),true,(206331/500000)⟩⟩,
   .regular ⟨.polynomial 57,[257, 11, 44],⟨areaIndex (2,3,8),true,(332611/1000000)⟩⟩, .regular ⟨.polynomial 58,[251, 12, 241],⟨areaIndex (2,5,7),true,(281613/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(281613/1000000)⟩, ⟨areaIndex (2,3,8),true,(332611/1000000)⟩, ⟨areaIndex (1,5,7),true,(206331/500000)⟩,
   ⟨areaIndex (1,3,4),true,(48053/125000)⟩, ⟨areaIndex (1,5,9),true,(151793/250000)⟩, ⟨areaIndex (1,2,3),true,(220163/500000)⟩,
   ⟨areaIndex (0,3,5),true,(428481/1000000)⟩, ⟨areaIndex (0,2,3),true,(419753/1000000)⟩, ⟨areaIndex (5,7,9),true,(258373/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(52039/250000)⟩, ⟨areaIndex (1,3,8),true,(61601/500000)⟩, ⟨areaIndex (1,3,7),true,(168401/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[5],⟨areaIndex (1,2,5),true,(220163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[239, 10, 45, 281, 43, 12, 3],⟨areaIndex (1,7,8),true,(157759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[240, 11, 46, 282, 285, 20, 6],⟨areaIndex (1,8,9),true,(179659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[237, 23, 265, 24, 290, 10, 22],⟨areaIndex (0,3,7),true,(35119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[238, 24, 266, 25, 239, 234],⟨areaIndex (1,5,7),false,(746271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[239, 25, 267, 26, 4, 233],⟨areaIndex (2,5,7),false,(239151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[240, 26, 268, 27, 9, 30, 252],⟨areaIndex (3,4,7),true,(99071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[241, 27, 269, 28, 276, 40, 24],⟨areaIndex (3,5,7),true,(156119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[242, 28, 270, 29, 18, 9, 51],⟨areaIndex (3,7,8),true,(29129/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[242, 45, 275, 19, 295, 15, 287],⟨areaIndex (0,5,8),true,(127921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[242, 19, 25, 20, 272, 254, 18],⟨areaIndex (7,8,9),true,(56789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 253, 9, 26, 29, 28, 255],⟨areaIndex (3,8,9),true,(101889/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(101889/1000000)⟩, ⟨areaIndex (7,8,9),true,(56789/500000)⟩, ⟨areaIndex (0,5,8),true,(127921/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(29129/200000)⟩, ⟨areaIndex (3,5,7),true,(156119/500000)⟩, ⟨areaIndex (3,4,7),true,(99071/500000)⟩,
   ⟨areaIndex (2,5,7),false,(239151/500000)⟩, ⟨areaIndex (1,5,7),false,(746271/1000000)⟩, ⟨areaIndex (0,3,7),true,(35119/200000)⟩,
   ⟨areaIndex (1,8,9),true,(179659/1000000)⟩, ⟨areaIndex (1,7,8),true,(157759/1000000)⟩, ⟨areaIndex (1,2,5),true,(220163/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[223, 4, 12, 271, 300, 299, 298],⟨areaIndex (0,1,7),true,(119529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[224, 5, 13, 272, 20, 29],⟨areaIndex (0,2,7),true,(156751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[225, 6, 14, 273, 19, 13],⟨areaIndex (1,2,7),true,(36373/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[226, 7, 15, 274, 272, 47],⟨areaIndex (2,7,9),true,(20389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[227, 8, 16, 275, 227],⟨areaIndex (3,5,7),false,(532387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 259, 30, 269, 16, 19],⟨areaIndex (1,5,8),true,(165853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 260, 31, 270, 42, 266, 11],⟨areaIndex (3,4,8),true,(42421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 261, 32, 271, 51, 27],⟨areaIndex (5,8,9),true,(188799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 262],⟨areaIndex (2,3,5),true,(149099/200000)⟩⟩, .regular ⟨.polynomial 19,[263, 10],⟨areaIndex (2,5,9),true,(178357/250000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 18, 281],⟨areaIndex (0,2,3),true,(212673/500000)⟩⟩, .regular ⟨.polynomial 21,[303, 13, 32],⟨areaIndex (0,3,5),true,(429077/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(429077/1000000)⟩, ⟨areaIndex (0,2,3),true,(212673/500000)⟩, ⟨areaIndex (2,5,9),true,(178357/250000)⟩,
   ⟨areaIndex (2,3,5),true,(149099/200000)⟩, ⟨areaIndex (5,8,9),true,(188799/1000000)⟩, ⟨areaIndex (3,4,8),true,(42421/250000)⟩,
   ⟨areaIndex (1,5,8),true,(165853/1000000)⟩, ⟨areaIndex (3,5,7),false,(532387/1000000)⟩, ⟨areaIndex (2,7,9),true,(20389/200000)⟩,
   ⟨areaIndex (1,2,7),true,(36373/200000)⟩, ⟨areaIndex (0,2,7),true,(156751/1000000)⟩, ⟨areaIndex (0,1,7),true,(119529/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[14, 36, 4],⟨areaIndex (0,5,9),true,(85959/200000)⟩⟩, .regular ⟨.polynomial 23,[10, 36, 284],⟨areaIndex (1,2,3),true,(221633/500000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 288, 10],⟨areaIndex (1,2,9),true,(37681/100000)⟩⟩, .regular ⟨.polynomial 0,[261, 289, 11],⟨areaIndex (1,2,7),false,(342897/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 26, 270],⟨areaIndex (1,5,7),true,(104153/250000)⟩⟩, .regular ⟨.polynomial 24,[288, 284, 22],⟨areaIndex (2,3,4),true,(192071/500000)⟩⟩,
   .regular ⟨.polynomial 25,[289, 43, 21],⟨areaIndex (2,3,8),true,(167129/500000)⟩⟩, .regular ⟨.polynomial 50,[8, 31, 47, 290, 242],⟨areaIndex (0,2,7),true,(158487/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 32, 31, 291, 243],⟨areaIndex (1,2,7),true,(91389/500000)⟩⟩, .regular ⟨.polynomial 4,[292, 11, 290, 33, 244],⟨areaIndex (2,7,9),true,(102027/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 278, 30, 51, 17],⟨areaIndex (0,3,9),true,(22111/200000)⟩⟩, .regular ⟨.polynomial 5,[304, 279, 46, 52, 18],⟨areaIndex (1,3,9),true,(35029/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(35029/250000)⟩, ⟨areaIndex (0,3,9),true,(22111/200000)⟩, ⟨areaIndex (2,7,9),true,(102027/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(91389/500000)⟩, ⟨areaIndex (0,2,7),true,(158487/1000000)⟩, ⟨areaIndex (2,3,8),true,(167129/500000)⟩,
   ⟨areaIndex (2,3,4),true,(192071/500000)⟩, ⟨areaIndex (1,5,7),true,(104153/250000)⟩, ⟨areaIndex (1,2,7),false,(342897/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(37681/100000)⟩, ⟨areaIndex (1,2,3),true,(221633/500000)⟩, ⟨areaIndex (0,5,9),true,(85959/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[15, 282, 293, 284, 245],⟨areaIndex (3,5,9),true,(21631/200000)⟩⟩, .regular ⟨.polynomial 52,[323, 15, 12, 36, 267],⟨areaIndex (0,2,5),true,(13149/50000)⟩⟩,
   .regular ⟨.polynomial 53,[37, 280, 9, 290, 32],⟨areaIndex (1,5,8),true,(166621/1000000)⟩⟩, .regular ⟨.polynomial 55,[39, 36, 281, 12, 291, 301, 269],⟨areaIndex (2,7,8),true,(97009/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[320, 18, 28, 2, 5, 292, 251],⟨areaIndex (0,8,9),true,(114029/1000000)⟩⟩, .regular ⟨.polynomial 9,[285, 40, 303, 20, 5, 41, 269],⟨areaIndex (1,3,7),true,(17009/100000)⟩⟩,
   .regular ⟨.polynomial 35,[330, 51, 41, 322, 328, 11, 283],⟨areaIndex (1,3,8),true,(125169/1000000)⟩⟩, .regular ⟨.polynomial 10,[17, 285, 302, 4, 1, 295, 15],⟨areaIndex (3,5,8),true,(26443/125000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 306, 313, 10, 43, 288, 281],⟨areaIndex (5,7,9),true,(129991/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 41, 304],⟨areaIndex (0,2,3),true,(213541/500000)⟩⟩,
   .regular ⟨.polynomial 37,[326, 36, 2],⟨areaIndex (0,3,5),true,(86493/200000)⟩⟩, .regular ⟨.polynomial 12,[14, 5, 306],⟨areaIndex (1,2,3),true,(111467/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(111467/250000)⟩, ⟨areaIndex (0,3,5),true,(86493/200000)⟩, ⟨areaIndex (0,2,3),true,(213541/500000)⟩,
   ⟨areaIndex (5,7,9),true,(129991/500000)⟩, ⟨areaIndex (3,5,8),true,(26443/125000)⟩, ⟨areaIndex (1,3,8),true,(125169/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(17009/100000)⟩, ⟨areaIndex (0,8,9),true,(114029/1000000)⟩, ⟨areaIndex (2,7,8),true,(97009/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(166621/1000000)⟩, ⟨areaIndex (0,2,5),true,(13149/50000)⟩, ⟨areaIndex (3,5,9),true,(21631/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[47, 282, 26],⟨areaIndex (1,5,9),true,(76989/125000)⟩⟩, .regular ⟨.polynomial 38,[6, 315, 30],⟨areaIndex (1,3,4),true,(387853/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 48, 292],⟨areaIndex (1,5,7),true,(20869/50000)⟩⟩, .regular ⟨.polynomial 57,[310, 11, 42],⟨areaIndex (2,3,8),true,(167827/500000)⟩⟩,
   .regular ⟨.polynomial 58,[304, 12, 294],⟨areaIndex (2,5,7),true,(283009/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (1,2,5),true,(111467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[292, 10, 44, 334, 41, 12, 3],⟨areaIndex (1,7,8),true,(39671/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[293, 11, 45, 335, 338, 19, 6],⟨areaIndex (1,8,9),true,(36153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[290, 22, 318, 23, 343, 10, 21],⟨areaIndex (0,3,7),true,(35633/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[291, 23, 319, 24, 292, 287],⟨areaIndex (1,5,7),false,(372877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[292, 24, 320, 25, 4, 286],⟨areaIndex (2,5,7),false,(476549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[293, 25, 321, 26, 9, 29, 305],⟨areaIndex (3,4,7),true,(7971/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(7971/40000)⟩, ⟨areaIndex (2,5,7),false,(476549/1000000)⟩, ⟨areaIndex (1,5,7),false,(372877/500000)⟩,
   ⟨areaIndex (0,3,7),true,(35633/200000)⟩, ⟨areaIndex (1,8,9),true,(36153/200000)⟩, ⟨areaIndex (1,7,8),true,(39671/250000)⟩,
   ⟨areaIndex (1,2,5),true,(111467/250000)⟩, ⟨areaIndex (2,5,7),true,(283009/1000000)⟩, ⟨areaIndex (2,3,8),true,(167827/500000)⟩,
   ⟨areaIndex (1,5,7),true,(20869/50000)⟩, ⟨areaIndex (1,3,4),true,(387853/1000000)⟩, ⟨areaIndex (1,5,9),true,(76989/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[294, 26, 322, 27, 329, 39, 23],⟨areaIndex (3,5,7),true,(312923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[295, 27, 323, 28, 18, 9, 49],⟨areaIndex (3,7,8),true,(73363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[295, 43, 328, 19, 348, 15, 340],⟨areaIndex (0,5,8),true,(8021/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[295, 19, 24, 20, 325, 307, 18],⟨areaIndex (7,8,9),true,(11411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 306, 9, 25, 28, 27, 308],⟨areaIndex (3,8,9),true,(1021/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[276, 4, 12, 324, 353, 352, 351],⟨areaIndex (0,1,7),true,(119661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[277, 5, 13, 325, 20, 28],⟨areaIndex (0,2,7),true,(80113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[278, 6, 14, 326, 19, 13],⟨areaIndex (1,2,7),true,(4621/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[279, 7, 15, 327, 325, 46],⟨areaIndex (2,7,9),true,(10217/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[280, 8, 16, 328, 280],⟨areaIndex (3,5,7),false,(530991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 312, 30, 322, 16, 19],⟨areaIndex (1,5,8),true,(33693/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 313, 31, 323, 41, 319, 11],⟨areaIndex (3,4,8),true,(170557/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(170557/1000000)⟩, ⟨areaIndex (1,5,8),true,(33693/200000)⟩, ⟨areaIndex (3,5,7),false,(530991/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(10217/100000)⟩, ⟨areaIndex (1,2,7),true,(4621/25000)⟩, ⟨areaIndex (0,2,7),true,(80113/500000)⟩,
   ⟨areaIndex (0,1,7),true,(119661/1000000)⟩, ⟨areaIndex (3,8,9),true,(1021/10000)⟩, ⟨areaIndex (7,8,9),true,(11411/100000)⟩,
   ⟨areaIndex (0,5,8),true,(8021/62500)⟩, ⟨areaIndex (3,7,8),true,(73363/500000)⟩, ⟨areaIndex (3,5,7),true,(312923/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 314, 32, 324, 50, 27],⟨areaIndex (5,8,9),true,(189963/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 315],⟨areaIndex (2,3,5),true,(46661/62500)⟩⟩,
   .regular ⟨.polynomial 19,[316, 10],⟨areaIndex (2,5,9),true,(17849/25000)⟩⟩, .regular ⟨.polynomial 47,[8, 18, 334],⟨areaIndex (0,2,3),true,(431391/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[356, 13, 32],⟨areaIndex (0,3,5),true,(5411/12500)⟩⟩, .regular ⟨.polynomial 48,[14, 36, 4],⟨areaIndex (0,5,9),true,(54041/125000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 36, 337],⟨areaIndex (1,2,3),true,(44793/100000)⟩⟩, .regular ⟨.polynomial 0,[11, 341, 10],⟨areaIndex (1,2,9),true,(38001/100000)⟩⟩,
   .regular ⟨.polynomial 0,[314, 342, 11],⟨areaIndex (1,2,7),false,(21417/62500)⟩⟩, .regular ⟨.polynomial 49,[10, 26, 323],⟨areaIndex (1,5,7),true,(420149/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[341, 337, 22],⟨areaIndex (2,3,4),true,(15411/40000)⟩⟩, .regular ⟨.polynomial 25,[342, 43, 21],⟨areaIndex (2,3,8),true,(67347/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(67347/200000)⟩, ⟨areaIndex (2,3,4),true,(15411/40000)⟩, ⟨areaIndex (1,5,7),true,(420149/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(21417/62500)⟩, ⟨areaIndex (1,2,9),true,(38001/100000)⟩, ⟨areaIndex (1,2,3),true,(44793/100000)⟩,
   ⟨areaIndex (0,5,9),true,(54041/125000)⟩, ⟨areaIndex (0,3,5),true,(5411/12500)⟩, ⟨areaIndex (0,2,3),true,(431391/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(17849/25000)⟩, ⟨areaIndex (2,3,5),true,(46661/62500)⟩, ⟨areaIndex (5,8,9),true,(189963/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 59,[372, 35, 370, 4, 319],⟨areaIndex (0,1,9),true,(1982/15625)⟩⟩, .regular ⟨.polynomial 50,[9, 32, 47, 344, 296],⟨areaIndex (0,2,7),true,(16157/100000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 33, 32, 345, 297],⟨areaIndex (1,2,7),true,(185483/1000000)⟩⟩, .regular ⟨.polynomial 4,[346, 12, 344, 34, 298],⟨areaIndex (2,7,9),true,(4089/40000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 332, 31, 51, 18],⟨areaIndex (0,3,9),true,(22421/200000)⟩⟩, .regular ⟨.polynomial 5,[358, 333, 47, 52, 19],⟨areaIndex (1,3,9),true,(4403/31250)⟩⟩,
   .regular ⟨.polynomial 28,[16, 336, 347, 338, 299],⟨areaIndex (3,5,9),true,(54147/500000)⟩⟩, .regular ⟨.polynomial 52,[377, 16, 13, 37, 321],⟨areaIndex (0,2,5),true,(66661/250000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 334, 10, 344, 33],⟨areaIndex (1,5,8),true,(33801/200000)⟩⟩, .regular ⟨.polynomial 55,[40, 37, 335, 13, 345, 355, 323],⟨areaIndex (2,7,8),true,(12237/125000)⟩⟩,
   .regular ⟨.polynomial 34,[374, 19, 29, 2, 5, 346, 305],⟨areaIndex (0,8,9),true,(114717/1000000)⟩⟩, .regular ⟨.polynomial 9,[339, 41, 357, 21, 5, 42, 323],⟨areaIndex (1,3,7),true,(85631/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(85631/500000)⟩, ⟨areaIndex (0,8,9),true,(114717/1000000)⟩, ⟨areaIndex (2,7,8),true,(12237/125000)⟩,
   ⟨areaIndex (1,5,8),true,(33801/200000)⟩, ⟨areaIndex (0,2,5),true,(66661/250000)⟩, ⟨areaIndex (3,5,9),true,(54147/500000)⟩,
   ⟨areaIndex (1,3,9),true,(4403/31250)⟩, ⟨areaIndex (0,3,9),true,(22421/200000)⟩, ⟨areaIndex (2,7,9),true,(4089/40000)⟩,
   ⟨areaIndex (1,2,7),true,(185483/1000000)⟩, ⟨areaIndex (0,2,7),true,(16157/100000)⟩, ⟨areaIndex (0,1,9),true,(1982/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[384, 52, 42, 376, 382, 12, 337],⟨areaIndex (1,3,8),true,(63311/500000)⟩⟩, .regular ⟨.polynomial 10,[18, 339, 356, 4, 1, 349, 16],⟨areaIndex (3,5,8),true,(213913/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 360, 367, 10, 44, 342, 335],⟨areaIndex (5,7,9),true,(261093/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 42, 358],⟨areaIndex (0,2,3),true,(86547/200000)⟩⟩,
   .regular ⟨.polynomial 37,[380, 37, 2],⟨areaIndex (0,3,5),true,(435249/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 5, 360],⟨areaIndex (1,2,3),true,(89949/200000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 336, 27],⟨areaIndex (1,5,9),true,(310993/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 369, 31],⟨areaIndex (1,3,4),true,(390179/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 49, 346],⟨areaIndex (1,5,7),true,(420689/1000000)⟩⟩, .regular ⟨.polynomial 57,[364, 11, 43],⟨areaIndex (2,3,8),true,(168811/500000)⟩⟩,
   .regular ⟨.polynomial 58,[358, 12, 348],⟨areaIndex (2,5,7),true,(35487/125000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (1,2,5),true,(89949/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(89949/200000)⟩, ⟨areaIndex (2,5,7),true,(35487/125000)⟩, ⟨areaIndex (2,3,8),true,(168811/500000)⟩,
   ⟨areaIndex (1,5,7),true,(420689/1000000)⟩, ⟨areaIndex (1,3,4),true,(390179/1000000)⟩, ⟨areaIndex (1,5,9),true,(310993/500000)⟩,
   ⟨areaIndex (1,2,3),true,(89949/200000)⟩, ⟨areaIndex (0,3,5),true,(435249/1000000)⟩, ⟨areaIndex (0,2,3),true,(86547/200000)⟩,
   ⟨areaIndex (5,7,9),true,(261093/1000000)⟩, ⟨areaIndex (3,5,8),true,(213913/1000000)⟩, ⟨areaIndex (1,3,8),true,(63311/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[346, 10, 45, 388, 42, 12, 3],⟨areaIndex (1,7,8),true,(159331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[347, 11, 46, 389, 24, 19, 6],⟨areaIndex (1,8,9),true,(90841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[344, 22, 372, 23, 397, 10, 21],⟨areaIndex (0,3,7),true,(36031/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[345, 23, 373, 24, 346, 341],⟨areaIndex (1,5,7),false,(186349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[346, 24, 374, 25, 4, 340],⟨areaIndex (2,5,7),false,(118831/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[347, 25, 375, 26, 9, 30, 359],⟨areaIndex (3,4,7),true,(200021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[348, 26, 376, 27, 383, 40, 23],⟨areaIndex (3,5,7),true,(156691/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[349, 27, 377, 28, 18, 9, 50],⟨areaIndex (3,7,8),true,(29497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[349, 44, 382, 19, 402, 15, 394],⟨areaIndex (0,5,8),true,(1029/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[349, 19, 24, 20, 379, 361, 18],⟨areaIndex (7,8,9),true,(114497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 360, 9, 25, 28, 27, 362],⟨areaIndex (3,8,9),true,(25561/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[330, 4, 12, 378, 407, 406, 405],⟨areaIndex (0,1,7),true,(1871/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1871/15625)⟩, ⟨areaIndex (3,8,9),true,(25561/250000)⟩, ⟨areaIndex (7,8,9),true,(114497/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1029/8000)⟩, ⟨areaIndex (3,7,8),true,(29497/200000)⟩, ⟨areaIndex (3,5,7),true,(156691/500000)⟩,
   ⟨areaIndex (3,4,7),true,(200021/1000000)⟩, ⟨areaIndex (2,5,7),false,(118831/250000)⟩, ⟨areaIndex (1,5,7),false,(186349/250000)⟩,
   ⟨areaIndex (0,3,7),true,(36031/200000)⟩, ⟨areaIndex (1,8,9),true,(90841/500000)⟩, ⟨areaIndex (1,7,8),true,(159331/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[331, 5, 13, 379, 20, 28],⟨areaIndex (0,2,7),true,(162789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[332, 6, 14, 380, 19, 13],⟨areaIndex (1,2,7),true,(186887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[333, 7, 15, 381, 379, 47],⟨areaIndex (2,7,9),true,(20463/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[334, 8, 16, 382, 334],⟨areaIndex (3,5,7),false,(66263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 366, 30, 376, 16, 19],⟨areaIndex (1,5,8),true,(34061/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 367, 31, 377, 42, 373, 11],⟨areaIndex (3,4,8),true,(42781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 368, 32, 378, 51, 27],⟨areaIndex (5,8,9),true,(95387/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 369],⟨areaIndex (2,3,5),true,(149467/200000)⟩⟩,
   .regular ⟨.polynomial 19,[370, 10],⟨areaIndex (2,5,9),true,(714347/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 18, 388],⟨areaIndex (0,2,3),true,(54493/125000)⟩⟩,
   .regular ⟨.polynomial 21,[410, 13, 32],⟨areaIndex (0,3,5),true,(217769/500000)⟩⟩, .regular ⟨.polynomial 48,[14, 36, 4],⟨areaIndex (0,5,9),true,(108529/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(108529/250000)⟩, ⟨areaIndex (0,3,5),true,(217769/500000)⟩, ⟨areaIndex (0,2,3),true,(54493/125000)⟩,
   ⟨areaIndex (2,5,9),true,(714347/1000000)⟩, ⟨areaIndex (2,3,5),true,(149467/200000)⟩, ⟨areaIndex (5,8,9),true,(95387/500000)⟩,
   ⟨areaIndex (3,4,8),true,(42781/250000)⟩, ⟨areaIndex (1,5,8),true,(34061/200000)⟩, ⟨areaIndex (3,5,7),false,(66263/125000)⟩,
   ⟨areaIndex (2,7,9),true,(20463/200000)⟩, ⟨areaIndex (1,2,7),true,(186887/1000000)⟩, ⟨areaIndex (0,2,7),true,(162789/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[10, 36, 391],⟨areaIndex (1,2,3),true,(451149/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 395, 10],⟨areaIndex (1,2,9),true,(191101/500000)⟩⟩,
   .regular ⟨.polynomial 0,[368, 396, 11],⟨areaIndex (1,2,7),false,(342527/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 26, 377],⟨areaIndex (1,5,7),true,(105659/250000)⟩⟩,
   .regular ⟨.polynomial 24,[395, 391, 22],⟨areaIndex (2,3,4),true,(386021/1000000)⟩⟩, .regular ⟨.polynomial 25,[396, 43, 21],⟨areaIndex (2,3,8),true,(338381/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[426, 35, 424, 4, 373],⟨areaIndex (0,1,9),true,(127901/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 32, 47, 398, 350],⟨areaIndex (0,2,7),true,(163793/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 33, 32, 399, 351],⟨areaIndex (1,2,7),true,(187327/1000000)⟩⟩, .regular ⟨.polynomial 4,[400, 12, 398, 34, 352],⟨areaIndex (2,7,9),true,(20471/200000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 386, 31, 51, 18],⟨areaIndex (0,3,9),true,(113213/1000000)⟩⟩, .regular ⟨.polynomial 5,[412, 387, 47, 52, 19],⟨areaIndex (1,3,9),true,(17677/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(17677/125000)⟩, ⟨areaIndex (0,3,9),true,(113213/1000000)⟩, ⟨areaIndex (2,7,9),true,(20471/200000)⟩,
   ⟨areaIndex (1,2,7),true,(187327/1000000)⟩, ⟨areaIndex (0,2,7),true,(163793/1000000)⟩, ⟨areaIndex (0,1,9),true,(127901/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(338381/1000000)⟩, ⟨areaIndex (2,3,4),true,(386021/1000000)⟩, ⟨areaIndex (1,5,7),true,(105659/250000)⟩,
   ⟨areaIndex (1,2,7),false,(342527/1000000)⟩, ⟨areaIndex (1,2,9),true,(191101/500000)⟩, ⟨areaIndex (1,2,3),true,(451149/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[16, 390, 401, 392, 353],⟨areaIndex (3,5,9),true,(13549/125000)⟩⟩, .regular ⟨.polynomial 52,[431, 16, 13, 37, 375],⟨areaIndex (0,2,5),true,(269233/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 388, 10, 398, 33],⟨areaIndex (1,5,8),true,(85343/500000)⟩⟩, .regular ⟨.polynomial 55,[40, 37, 389, 13, 399, 409, 377],⟨areaIndex (2,7,8),true,(49269/500000)⟩⟩,
   .regular ⟨.polynomial 34,[428, 19, 29, 2, 5, 400, 359],⟨areaIndex (0,8,9),true,(28801/250000)⟩⟩, .regular ⟨.polynomial 9,[393, 41, 411, 21, 5, 42, 377],⟨areaIndex (1,3,7),true,(86031/500000)⟩⟩,
   .regular ⟨.polynomial 35,[438, 52, 42, 430, 436, 12, 391],⟨areaIndex (1,3,8),true,(127627/1000000)⟩⟩, .regular ⟨.polynomial 10,[18, 393, 410, 4, 1, 403, 16],⟨areaIndex (3,5,8),true,(3368/15625)⟩⟩,
   .regular ⟨.polynomial 11,[24, 414, 421, 10, 44, 396, 389],⟨areaIndex (5,7,9),true,(261863/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 42, 412],⟨areaIndex (0,2,3),true,(109237/250000)⟩⟩,
   .regular ⟨.polynomial 37,[434, 37, 2],⟨areaIndex (0,3,5),true,(437177/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 5, 414],⟨areaIndex (1,2,3),true,(452389/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(452389/1000000)⟩, ⟨areaIndex (0,3,5),true,(437177/1000000)⟩, ⟨areaIndex (0,2,3),true,(109237/250000)⟩,
   ⟨areaIndex (5,7,9),true,(261863/1000000)⟩, ⟨areaIndex (3,5,8),true,(3368/15625)⟩, ⟨areaIndex (1,3,8),true,(127627/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(86031/500000)⟩, ⟨areaIndex (0,8,9),true,(28801/250000)⟩, ⟨areaIndex (2,7,8),true,(49269/500000)⟩,
   ⟨areaIndex (1,5,8),true,(85343/500000)⟩, ⟨areaIndex (0,2,5),true,(269233/1000000)⟩, ⟨areaIndex (3,5,9),true,(13549/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[48, 390, 27],⟨areaIndex (1,5,9),true,(501/800)⟩⟩, .regular ⟨.polynomial 38,[6, 423, 31],⟨areaIndex (1,3,4),true,(391751/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 49, 400],⟨areaIndex (1,5,7),true,(423017/1000000)⟩⟩, .regular ⟨.polynomial 57,[418, 11, 43],⟨areaIndex (2,3,8),true,(339023/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[412, 12, 402],⟨areaIndex (2,5,7),true,(142269/500000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (1,2,5),true,(452389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[400, 10, 45, 442, 42, 12, 3],⟨areaIndex (1,7,8),true,(4993/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[401, 11, 46, 443, 24, 19, 6],⟨areaIndex (1,8,9),true,(45751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[398, 22, 426, 23, 451, 10, 21],⟨areaIndex (0,3,7),true,(36321/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[399, 23, 427, 24, 400, 395],⟨areaIndex (1,5,7),false,(745161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[400, 24, 428, 25, 4, 394],⟨areaIndex (2,5,7),false,(474499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[401, 25, 429, 26, 9, 30, 413],⟨areaIndex (3,4,7),true,(200521/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(200521/1000000)⟩, ⟨areaIndex (2,5,7),false,(474499/1000000)⟩, ⟨areaIndex (1,5,7),false,(745161/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(36321/200000)⟩, ⟨areaIndex (1,8,9),true,(45751/250000)⟩, ⟨areaIndex (1,7,8),true,(4993/31250)⟩,
   ⟨areaIndex (1,2,5),true,(452389/1000000)⟩, ⟨areaIndex (2,5,7),true,(142269/500000)⟩, ⟨areaIndex (2,3,8),true,(339023/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(423017/1000000)⟩, ⟨areaIndex (1,3,4),true,(391751/1000000)⟩, ⟨areaIndex (1,5,9),true,(501/800)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[402, 26, 430, 27, 437, 40, 23],⟨areaIndex (3,5,7),true,(9803/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[403, 27, 431, 28, 18, 9, 50],⟨areaIndex (3,7,8),true,(9251/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[403, 44, 436, 19, 456, 15, 448],⟨areaIndex (0,5,8),true,(64413/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[403, 19, 24, 20, 433, 415, 18],⟨areaIndex (7,8,9),true,(114767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 414, 9, 25, 28, 27, 416],⟨areaIndex (3,8,9),true,(51171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[384, 4, 12, 432, 461, 460, 459],⟨areaIndex (0,1,7),true,(23961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[385, 5, 13, 433, 20, 28],⟨areaIndex (0,2,7),true,(82341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[386, 6, 14, 434, 19, 13],⟨areaIndex (1,2,7),true,(94153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[387, 7, 15, 435, 433, 47],⟨areaIndex (2,7,9),true,(102421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[388, 8, 16, 436, 388],⟨areaIndex (3,5,7),false,(264731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[389, 9, 17, 437, 406, 33],⟨areaIndex (5,7,9),false,(14997/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 421, 31, 431, 17, 20],⟨areaIndex (1,5,8),true,(21447/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(21447/125000)⟩, ⟨areaIndex (5,7,9),false,(14997/31250)⟩, ⟨areaIndex (3,5,7),false,(264731/500000)⟩,
   ⟨areaIndex (2,7,9),true,(102421/1000000)⟩, ⟨areaIndex (1,2,7),true,(94153/500000)⟩, ⟨areaIndex (0,2,7),true,(82341/500000)⟩,
   ⟨areaIndex (0,1,7),true,(23961/200000)⟩, ⟨areaIndex (3,8,9),true,(51171/500000)⟩, ⟨areaIndex (7,8,9),true,(114767/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64413/500000)⟩, ⟨areaIndex (3,7,8),true,(9251/62500)⟩, ⟨areaIndex (3,5,7),true,(9803/31250)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 422, 32, 432, 43, 428, 12],⟨areaIndex (3,4,8),true,(10719/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 423, 33, 433, 52, 28],⟨areaIndex (5,8,9),true,(191333/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 424],⟨areaIndex (2,3,5),true,(373933/500000)⟩⟩, .regular ⟨.polynomial 19,[425, 11],⟨areaIndex (2,5,9),true,(714617/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 19, 443],⟨areaIndex (0,2,3),true,(439287/1000000)⟩⟩, .regular ⟨.polynomial 21,[465, 14, 33],⟨areaIndex (0,3,5),true,(218689/500000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 37, 4],⟨areaIndex (0,5,9),true,(435363/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 37, 446],⟨areaIndex (1,2,3),true,(56671/125000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 450, 11],⟨areaIndex (1,2,9),true,(383727/1000000)⟩⟩, .regular ⟨.polynomial 0,[423, 451, 12],⟨areaIndex (1,2,7),false,(342421/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 27, 432],⟨areaIndex (1,5,7),true,(13261/31250)⟩⟩, .regular ⟨.polynomial 24,[450, 446, 23],⟨areaIndex (2,3,4),true,(386521/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(386521/1000000)⟩, ⟨areaIndex (1,5,7),true,(13261/31250)⟩, ⟨areaIndex (1,2,7),false,(342421/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(383727/1000000)⟩, ⟨areaIndex (1,2,3),true,(56671/125000)⟩, ⟨areaIndex (0,5,9),true,(435363/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(218689/500000)⟩, ⟨areaIndex (0,2,3),true,(439287/1000000)⟩, ⟨areaIndex (2,5,9),true,(714617/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(373933/500000)⟩, ⟨areaIndex (5,8,9),true,(191333/1000000)⟩, ⟨areaIndex (3,4,8),true,(10719/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 25,[451, 44, 22],⟨areaIndex (2,3,8),true,(169777/500000)⟩⟩, .regular ⟨.polynomial 59,[481, 36, 479, 4, 428],⟨areaIndex (0,1,9),true,(64319/500000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 33, 48, 453, 405],⟨areaIndex (0,2,7),true,(20677/125000)⟩⟩, .regular ⟨.polynomial 26,[7, 34, 33, 454, 406],⟨areaIndex (1,2,7),true,(188613/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[455, 12, 453, 35, 407],⟨areaIndex (2,7,9),true,(102449/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 441, 32, 52, 19],⟨areaIndex (0,3,9),true,(114003/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 444, 455, 446, 407],⟨areaIndex (3,5,9),true,(108461/1000000)⟩⟩, .regular ⟨.polynomial 52,[485, 15, 12, 37, 429],⟨areaIndex (0,2,5),true,(13551/50000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 442, 9, 452, 33],⟨areaIndex (1,5,8),true,(171837/1000000)⟩⟩, .regular ⟨.polynomial 60,[44, 445, 463, 2, 22],⟨areaIndex (1,3,9),true,(71189/500000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 53, 18, 393, 13, 31, 432],⟨areaIndex (0,2,8),true,(22413/125000)⟩⟩, .regular ⟨.polynomial 55,[42, 39, 445, 14, 455, 465, 433],⟨areaIndex (2,7,8),true,(99191/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(99191/1000000)⟩, ⟨areaIndex (0,2,8),true,(22413/125000)⟩, ⟨areaIndex (1,3,9),true,(71189/500000)⟩,
   ⟨areaIndex (1,5,8),true,(171837/1000000)⟩, ⟨areaIndex (0,2,5),true,(13551/50000)⟩, ⟨areaIndex (3,5,9),true,(108461/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(114003/1000000)⟩, ⟨areaIndex (2,7,9),true,(102449/1000000)⟩, ⟨areaIndex (1,2,7),true,(188613/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20677/125000)⟩, ⟨areaIndex (0,1,9),true,(64319/500000)⟩, ⟨areaIndex (2,3,8),true,(169777/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[484, 20, 31, 4, 6, 456, 415],⟨areaIndex (0,8,9),true,(115543/1000000)⟩⟩, .regular ⟨.polynomial 9,[449, 43, 467, 22, 3, 44, 433],⟨areaIndex (1,3,7),true,(172811/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[494, 54, 44, 486, 492, 13, 447],⟨areaIndex (1,3,8),true,(64161/500000)⟩⟩, .regular ⟨.polynomial 10,[19, 449, 466, 6, 1, 459, 17],⟨areaIndex (3,5,8),true,(216737/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 470, 477, 11, 46, 452, 445],⟨areaIndex (5,7,9),true,(52479/200000)⟩⟩, .regular ⟨.polynomial 36,[14, 44, 468],⟨areaIndex (0,2,3),true,(440021/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[490, 39, 2],⟨areaIndex (0,3,5),true,(438563/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 5, 470],⟨areaIndex (1,2,3),true,(56803/125000)⟩⟩,
   .regular ⟨.polynomial 44,[50, 446, 28],⟨areaIndex (1,5,9),true,(157291/250000)⟩⟩, .regular ⟨.polynomial 38,[6, 479, 32],⟨areaIndex (1,3,4),true,(196413/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 51, 456],⟨areaIndex (1,5,7),true,(424613/1000000)⟩⟩, .regular ⟨.polynomial 57,[474, 11, 45],⟨areaIndex (2,3,8),true,(340207/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(340207/1000000)⟩, ⟨areaIndex (1,5,7),true,(424613/1000000)⟩, ⟨areaIndex (1,3,4),true,(196413/500000)⟩,
   ⟨areaIndex (1,5,9),true,(157291/250000)⟩, ⟨areaIndex (1,2,3),true,(56803/125000)⟩, ⟨areaIndex (0,3,5),true,(438563/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(440021/1000000)⟩, ⟨areaIndex (5,7,9),true,(52479/200000)⟩, ⟨areaIndex (3,5,8),true,(216737/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(64161/500000)⟩, ⟨areaIndex (1,3,7),true,(172811/1000000)⟩, ⟨areaIndex (0,8,9),true,(115543/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 58,[468, 12, 458],⟨areaIndex (2,5,7),true,(285191/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (1,2,5),true,(56803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[456, 10, 47, 498, 44, 12, 3],⟨areaIndex (1,7,8),true,(80057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[457, 11, 48, 499, 25, 17, 6],⟨areaIndex (1,8,9),true,(184009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[454, 23, 482, 24, 507, 10, 22],⟨areaIndex (0,3,7),true,(3653/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[455, 24, 483, 25, 412, 18, 16],⟨areaIndex (0,7,8),true,(60001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[456, 25, 484, 26, 457, 452],⟨areaIndex (1,5,7),false,(744991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[457, 26, 485, 27, 5, 451],⟨areaIndex (2,5,7),false,(473879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[458, 27, 486, 28, 10, 32, 470],⟨areaIndex (3,4,7),true,(40173/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[459, 28, 487, 29, 494, 42, 26],⟨areaIndex (3,5,7),true,(313919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[460, 29, 488, 30, 19, 10, 53],⟨areaIndex (3,7,8),true,(7421/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[460, 46, 493, 20, 513, 16, 505],⟨areaIndex (0,5,8),true,(12897/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12897/100000)⟩, ⟨areaIndex (3,7,8),true,(7421/50000)⟩, ⟨areaIndex (3,5,7),true,(313919/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(40173/200000)⟩, ⟨areaIndex (2,5,7),false,(473879/1000000)⟩, ⟨areaIndex (1,5,7),false,(744991/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(60001/500000)⟩, ⟨areaIndex (0,3,7),true,(3653/20000)⟩, ⟨areaIndex (1,8,9),true,(184009/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(80057/500000)⟩, ⟨areaIndex (1,2,5),true,(56803/125000)⟩, ⟨areaIndex (2,5,7),true,(285191/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[460, 20, 27, 21, 490, 472, 19],⟨areaIndex (7,8,9),true,(57477/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 471, 10, 28, 27, 30, 473],⟨areaIndex (3,8,9),true,(51243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[441, 4, 13, 489, 18, 12],⟨areaIndex (1,2,7),true,(4737/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[442, 5, 14, 490, 488, 47],⟨areaIndex (2,7,9),true,(25629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[443, 6, 15, 491, 443],⟨areaIndex (3,5,7),false,(528809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[444, 7, 16, 492, 461, 34],⟨areaIndex (5,7,9),false,(479171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[445, 26, 486, 18, 22, 16],⟨areaIndex (1,2,8),true,(54261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 477, 31, 487, 17, 20],⟨areaIndex (1,5,8),true,(172513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 478, 32, 488, 44, 484, 11],⟨areaIndex (3,4,8),true,(171773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 479, 33, 489, 53, 28],⟨areaIndex (5,8,9),true,(191741/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 480],⟨areaIndex (2,3,5),true,(74827/100000)⟩⟩, .regular ⟨.polynomial 19,[481, 10],⟨areaIndex (2,5,9),true,(178701/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(178701/250000)⟩, ⟨areaIndex (2,3,5),true,(74827/100000)⟩, ⟨areaIndex (5,8,9),true,(191741/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(171773/1000000)⟩, ⟨areaIndex (1,5,8),true,(172513/1000000)⟩, ⟨areaIndex (1,2,8),true,(54261/250000)⟩,
   ⟨areaIndex (5,7,9),false,(479171/1000000)⟩, ⟨areaIndex (3,5,7),false,(528809/1000000)⟩, ⟨areaIndex (2,7,9),true,(25629/250000)⟩,
   ⟨areaIndex (1,2,7),true,(4737/25000)⟩, ⟨areaIndex (3,8,9),true,(51243/500000)⟩, ⟨areaIndex (7,8,9),true,(57477/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 21,[520, 12, 32],⟨areaIndex (0,3,5),true,(438707/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 19, 483],⟨areaIndex (0,5,7),true,(85493/250000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 37, 4],⟨areaIndex (0,5,9),true,(218127/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 37, 502],⟨areaIndex (1,2,3),true,(455291/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 510, 498],⟨areaIndex (1,2,4),true,(100761/250000)⟩⟩, .regular ⟨.polynomial 0,[14, 507, 13],⟨areaIndex (1,2,9),true,(96249/250000)⟩⟩,
   .regular ⟨.polynomial 0,[480, 508, 14],⟨areaIndex (1,2,7),false,(171163/500000)⟩⟩, .regular ⟨.polynomial 41,[40, 513, 10],⟨areaIndex (1,3,4),true,(78619/200000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 29, 490],⟨areaIndex (1,5,7),true,(425627/1000000)⟩⟩, .regular ⟨.polynomial 24,[508, 504, 24],⟨areaIndex (2,3,4),true,(77373/200000)⟩⟩,
   .regular ⟨.polynomial 25,[509, 46, 23],⟨areaIndex (2,3,8),true,(340611/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 34, 33, 510, 462],⟨areaIndex (1,2,7),true,(189753/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(189753/1000000)⟩, ⟨areaIndex (2,3,8),true,(340611/1000000)⟩, ⟨areaIndex (2,3,4),true,(77373/200000)⟩,
   ⟨areaIndex (1,5,7),true,(425627/1000000)⟩, ⟨areaIndex (1,3,4),true,(78619/200000)⟩, ⟨areaIndex (1,2,7),false,(171163/500000)⟩,
   ⟨areaIndex (1,2,9),true,(96249/250000)⟩, ⟨areaIndex (1,2,4),true,(100761/250000)⟩, ⟨areaIndex (1,2,3),true,(455291/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(218127/500000)⟩, ⟨areaIndex (0,5,7),true,(85493/250000)⟩, ⟨areaIndex (0,3,5),true,(438707/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 4,[511, 12, 509, 35, 463],⟨areaIndex (2,7,9),true,(20507/200000)⟩⟩, .regular ⟨.polynomial 51,[12, 497, 32, 54, 20],⟨areaIndex (0,3,9),true,(14327/125000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 500, 511, 502, 463],⟨areaIndex (3,5,9),true,(108513/1000000)⟩⟩, .regular ⟨.polynomial 52,[541, 15, 12, 37, 485],⟨areaIndex (0,2,5),true,(136183/500000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 498, 7, 508, 32],⟨areaIndex (1,5,8),true,(21589/125000)⟩⟩, .regular ⟨.polynomial 54,[509, 48, 17, 499, 33],⟨areaIndex (5,8,9),true,(191777/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[45, 502, 520, 3, 24],⟨areaIndex (1,3,9),true,(35793/250000)⟩⟩, .regular ⟨.polynomial 7,[41, 54, 19, 450, 13, 31, 489],⟨areaIndex (0,2,8),true,(44987/250000)⟩⟩,
   .regular ⟨.polynomial 55,[43, 40, 502, 14, 512, 522, 490],⟨areaIndex (2,7,8),true,(9973/100000)⟩⟩, .regular ⟨.polynomial 34,[541, 21, 31, 5, 7, 513, 472],⟨areaIndex (0,8,9),true,(115821/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[506, 44, 524, 23, 3, 45, 490],⟨areaIndex (1,3,7),true,(21679/125000)⟩⟩, .regular ⟨.polynomial 35,[551, 55, 45, 543, 549, 12, 504],⟨areaIndex (1,3,8),true,(128867/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(128867/1000000)⟩, ⟨areaIndex (1,3,7),true,(21679/125000)⟩, ⟨areaIndex (0,8,9),true,(115821/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(9973/100000)⟩, ⟨areaIndex (0,2,8),true,(44987/250000)⟩, ⟨areaIndex (1,3,9),true,(35793/250000)⟩,
   ⟨areaIndex (5,8,9),true,(191777/1000000)⟩, ⟨areaIndex (1,5,8),true,(21589/125000)⟩, ⟨areaIndex (0,2,5),true,(136183/500000)⟩,
   ⟨areaIndex (3,5,9),true,(108513/1000000)⟩, ⟨areaIndex (0,3,9),true,(14327/125000)⟩, ⟨areaIndex (2,7,9),true,(20507/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 10,[20, 506, 523, 7, 1, 516, 17],⟨areaIndex (3,5,8),true,(108863/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 527, 17, 12, 20, 509, 502],⟨areaIndex (4,7,9),true,(34357/200000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 528, 535, 13, 48, 510, 503],⟨areaIndex (5,7,9),true,(8213/31250)⟩⟩, .regular ⟨.polynomial 37,[547, 39, 2],⟨areaIndex (0,3,5),true,(27481/62500)⟩⟩,
   .regular ⟨.polynomial 56,[40, 6, 10],⟨areaIndex (0,5,9),true,(54571/125000)⟩⟩, .regular ⟨.polynomial 12,[17, 6, 528],⟨areaIndex (1,2,3),true,(91237/200000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 532, 17],⟨areaIndex (1,2,9),true,(48161/125000)⟩⟩, .regular ⟨.polynomial 38,[7, 537, 34],⟨areaIndex (1,3,4),true,(9841/25000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 53, 514],⟨areaIndex (1,5,7),true,(212913/500000)⟩⟩, .regular ⟨.polynomial 57,[532, 12, 46],⟨areaIndex (2,3,8),true,(6823/20000)⟩⟩,
   .regular ⟨.polynomial 46,[529, 21, 8],⟨areaIndex (2,4,9),true,(9183/25000)⟩⟩, .regular ⟨.polynomial 58,[527, 14, 517],⟨areaIndex (2,5,7),true,(28573/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(28573/100000)⟩, ⟨areaIndex (2,4,9),true,(9183/25000)⟩, ⟨areaIndex (2,3,8),true,(6823/20000)⟩,
   ⟨areaIndex (1,5,7),true,(212913/500000)⟩, ⟨areaIndex (1,3,4),true,(9841/25000)⟩, ⟨areaIndex (1,2,9),true,(48161/125000)⟩,
   ⟨areaIndex (1,2,3),true,(91237/200000)⟩, ⟨areaIndex (0,5,9),true,(54571/125000)⟩, ⟨areaIndex (0,3,5),true,(27481/62500)⟩,
   ⟨areaIndex (5,7,9),true,(8213/31250)⟩, ⟨areaIndex (4,7,9),true,(34357/200000)⟩, ⟨areaIndex (3,5,8),true,(108863/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 61,[15, 23, 47],⟨areaIndex (2,8,9),true,(317219/1000000)⟩⟩, .regular ⟨.polynomial 15,[7],⟨areaIndex (1,2,5),true,(91237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[512, 25, 540, 26, 469, 18, 16],⟨areaIndex (0,7,8),true,(120241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[513, 26, 541, 27, 1, 507],⟨areaIndex (2,5,7),false,(473329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[514, 27, 542, 28, 8, 30, 526],⟨areaIndex (3,4,7),true,(201127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[515, 28, 543, 29, 550, 42, 26],⟨areaIndex (3,5,7),true,(157051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[514, 17, 25, 18, 544, 526, 15],⟨areaIndex (7,8,9),true,(57551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[494, 1, 7, 542, 13, 5],⟨areaIndex (1,2,7),true,(95243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[495, 19, 536, 10, 14, 6],⟨areaIndex (1,2,8),true,(5459/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 527, 24, 537, 7, 12],⟨areaIndex (1,5,8),true,(86649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 528, 25, 538, 36, 534, 5],⟨areaIndex (3,4,8),true,(171983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 529, 26, 539, 47, 20],⟨areaIndex (5,8,9),true,(192083/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(192083/1000000)⟩, ⟨areaIndex (3,4,8),true,(171983/1000000)⟩, ⟨areaIndex (1,5,8),true,(86649/500000)⟩,
   ⟨areaIndex (1,2,8),true,(5459/25000)⟩, ⟨areaIndex (1,2,7),true,(95243/500000)⟩, ⟨areaIndex (7,8,9),true,(57551/500000)⟩,
   ⟨areaIndex (3,5,7),true,(157051/500000)⟩, ⟨areaIndex (3,4,7),true,(201127/1000000)⟩, ⟨areaIndex (2,5,7),false,(473329/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120241/1000000)⟩, ⟨areaIndex (1,2,5),true,(91237/200000)⟩, ⟨areaIndex (2,8,9),true,(317219/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(27481/62500)⟩,
   ⟨areaIndex (0,3,5),false,(872633/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(85493/250000)⟩,
   ⟨areaIndex (0,5,9),true,(54571/125000)⟩, ⟨areaIndex (0,7,8),true,(120241/1000000)⟩, ⟨areaIndex (1,2,3),true,(91237/200000)⟩,
   ⟨areaIndex (1,2,5),true,(91237/200000)⟩, ⟨areaIndex (1,2,7),true,(95243/500000)⟩, ⟨areaIndex (1,2,8),true,(5459/25000)⟩,
   ⟨areaIndex (1,2,9),true,(48161/125000)⟩, ⟨areaIndex (1,3,7),true,(21679/125000)⟩, ⟨areaIndex (1,3,9),true,(35793/250000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(86649/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(77373/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(6823/20000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(9183/25000)⟩, ⟨areaIndex (2,5,7),true,(28573/100000)⟩, ⟨areaIndex (2,5,9),true,(178701/250000)⟩,
   ⟨areaIndex (2,8,9),true,(317219/1000000)⟩, ⟨areaIndex (3,4,8),true,(171983/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(8213/31250)⟩, ⟨areaIndex (5,8,9),true,(192083/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(57551/500000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmpStage0
