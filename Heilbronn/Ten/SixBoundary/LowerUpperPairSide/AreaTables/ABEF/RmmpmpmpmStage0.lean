module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((93/250),(440339/500000)), ((449719/1000000),(907/1000)), ((75939/500000),(440339/500000)), ((545333/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((160087/1000000),(47847/62500)), ((127601/1000000),(14923/25000)), ((308071/1000000),(907/1000)), ((66717/500000),(807987/1000000)), ((112577/200000),(1)), ((127601/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164010139/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(413825327/500000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩,
   ⟨areaIndex (0,3,9),false,(779399/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(440339/500000)⟩,
   ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,4),false,(166965141407/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (413825327/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,3,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 2 1 3 4 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 5 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 1 3 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 5 0 1 3 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 7 0 1 2 3

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 0 1 3 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 0 2 3 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 0 1 2 3

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 1 2 3

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 0 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 3 1 2 5 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 7 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 8 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 7 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 7 2 3 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 5 1 3 4 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 7 0 1 3 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 7 9 0 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,2,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,2,4) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,3,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (3,5,9) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 3 1 2 4 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 4 0 3 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 3 5 7 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (3,4,8,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (3,5,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,1,4,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (1,3,5) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 0 3 2 4 8 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 1 7 2 4 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 8 0 2 3 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 3 8 2 4 5 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 4 8 2 3 7 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 7 9 0 1 3 5

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,3,5,7)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (0,1,4) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (0,2,3) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (2,3,5) 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨0,1,3,4,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 55, 31],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 47, 58, 51, 10],⟨areaIndex (0,1,7),true,(100623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 31, 0, 35, 12],⟨areaIndex (1,3,7),true,(5547/50000)⟩⟩, .regular ⟨.polynomial 3,[61, 28, 56, 37, 10],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 1, 50, 0, 15],⟨areaIndex (2,3,7),true,(120861/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 30, 49, 1, 14],⟨areaIndex (1,3,9),true,(104489/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 20, 51, 3, 5],⟨areaIndex (1,3,8),true,(6737/62500)⟩⟩, .regular ⟨.polynomial 7,[60, 21, 52, 2, 6],⟨areaIndex (2,3,8),true,(341/3125)⟩⟩,
   .regular ⟨.polynomial 8,[41, 58, 27, 66, 37, 61, 16],⟨areaIndex (1,3,7),true,(132211/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 3, 46, 41, 48, 0, 20],⟨areaIndex (5,7,9),true,(1536/15625)⟩⟩,
   .regular ⟨.polynomial 10,[67, 33, 1, 61, 56, 46, 13],⟨areaIndex (0,1,7),true,(106467/1000000)⟩⟩, .regular ⟨.polynomial 11,[59, 34, 30, 62, 57, 35, 14],⟨areaIndex (0,4,7),true,(117209/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(117209/1000000)⟩, ⟨areaIndex (0,1,7),true,(106467/1000000)⟩, ⟨areaIndex (5,7,9),true,(1536/15625)⟩,
   ⟨areaIndex (1,3,7),true,(132211/1000000)⟩, ⟨areaIndex (2,3,8),true,(341/3125)⟩, ⟨areaIndex (1,3,8),true,(6737/62500)⟩,
   ⟨areaIndex (1,3,9),true,(104489/1000000)⟩, ⟨areaIndex (2,3,7),true,(120861/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5547/50000)⟩, ⟨areaIndex (0,1,7),true,(100623/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 55, 58, 42, 1, 32, 23],⟨areaIndex (4,5,7),true,(113617/1000000)⟩⟩, .regular ⟨.polynomial 13,[71, 32, 9, 1, 66, 42, 24],⟨areaIndex (2,4,7),true,(116811/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 26, 8, 56, 68, 32, 20],⟨areaIndex (1,4,8),true,(16071/125000)⟩⟩, .regular ⟨.polynomial 15,[68, 27, 40, 57, 64, 33, 21],⟨areaIndex (2,4,8),true,(63599/500000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 32, 12, 57, 73, 39, 25],⟨areaIndex (1,5,7),true,(111529/1000000)⟩⟩, .regular ⟨.polynomial 17,[75, 31, 13, 55, 70, 45, 28],⟨areaIndex (2,7,8),true,(18853/200000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 30, 66, 39, 70, 31, 22],⟨areaIndex (0,8,9),true,(120649/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 40, 43, 32, 45, 31, 23],⟨areaIndex (5,8,9),true,(59891/500000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 9, 11],⟨areaIndex (0,3,7),false,(641801/1000000)⟩⟩, .regular ⟨.polynomial 21,[32, 66, 14],⟨areaIndex (0,1,8),false,(679687/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 60, 50],⟨areaIndex (0,1,8),true,(292467/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 61, 5],⟨areaIndex (0,2,8),true,(56053/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(56053/200000)⟩, ⟨areaIndex (0,1,8),true,(292467/1000000)⟩, ⟨areaIndex (0,1,8),false,(679687/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(641801/1000000)⟩, ⟨areaIndex (5,8,9),true,(59891/500000)⟩, ⟨areaIndex (0,8,9),true,(120649/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(18853/200000)⟩, ⟨areaIndex (1,5,7),true,(111529/1000000)⟩, ⟨areaIndex (2,4,8),true,(63599/500000)⟩,
   ⟨areaIndex (1,4,8),true,(16071/125000)⟩, ⟨areaIndex (2,4,7),true,(116811/1000000)⟩, ⟨areaIndex (4,5,7),true,(113617/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[69, 5, 37],⟨areaIndex (0,3,9),true,(306649/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 9, 43],⟨areaIndex (2,3,4),true,(164659/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 49, 13],⟨areaIndex (2,4,5),true,(80857/250000)⟩⟩, .regular ⟨.polynomial 27,[50, 49, 17],⟨areaIndex (2,5,9),true,(17769/62500)⟩⟩,
   .regular ⟨.polynomial 28,[43, 41, 8],⟨areaIndex (3,5,9),true,(152891/500000)⟩⟩, .support 29 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [48, 8] ⟨areaIndex (0,3,4),true,(103963/1000000)⟩,
   .regular ⟨.polynomial 30,[26],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 31,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(335341/500000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,4),false,(169143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[45, 27, 79, 11, 83, 68, 59],⟨areaIndex (2,8,9),true,(11577/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[45, 64, 23, 24, 88, 31, 9],⟨areaIndex (2,3,7),true,(99787/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(99787/500000)⟩, ⟨areaIndex (2,8,9),true,(11577/100000)⟩, ⟨areaIndex (2,3,4),false,(169143/250000)⟩,
   ⟨areaIndex (2,4,5),false,(335341/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (0,3,4),true,(103963/1000000)⟩, ⟨areaIndex (3,5,9),true,(152891/500000)⟩, ⟨areaIndex (2,5,9),true,(17769/62500)⟩,
   ⟨areaIndex (2,4,5),true,(80857/250000)⟩, ⟨areaIndex (2,3,4),true,(164659/500000)⟩, ⟨areaIndex (0,3,9),true,(306649/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[14, 64, 74, 25, 85, 70, 1],⟨areaIndex (2,7,9),true,(3813/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[46, 1, 83, 87, 46],⟨areaIndex (0,3,7),false,(606711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[47, 2, 84, 88, 81, 11, 58],⟨areaIndex (4,5,7),true,(164489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[48, 31, 84, 15, 82, 12, 59],⟨areaIndex (4,5,8),true,(116829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[2, 54, 78, 85, 97, 31],⟨areaIndex (1,3,8),true,(63323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[3, 55, 79, 86, 94, 5],⟨areaIndex (2,3,8),true,(136971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 60, 26, 0, 77, 33, 71],⟨areaIndex (1,7,8),true,(100371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 59, 66, 7, 101, 100, 99],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[11, 5, 67, 30, 53, 14, 91],⟨areaIndex (0,3,7),false,(293673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 6, 68, 31, 13, 65],⟨areaIndex (3,5,7),false,(305183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 7, 69, 32, 71, 63, 17],⟨areaIndex (3,7,9),true,(155851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[49, 37, 10, 70, 31, 7, 59],⟨areaIndex (4,7,8),true,(49943/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49943/500000)⟩, ⟨areaIndex (3,7,9),true,(155851/1000000)⟩, ⟨areaIndex (3,5,7),false,(305183/500000)⟩,
   ⟨areaIndex (0,3,7),false,(293673/500000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,7,8),true,(100371/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(136971/1000000)⟩, ⟨areaIndex (1,3,8),true,(63323/500000)⟩, ⟨areaIndex (4,5,8),true,(116829/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(164489/1000000)⟩, ⟨areaIndex (0,3,7),false,(606711/1000000)⟩, ⟨areaIndex (2,7,9),true,(3813/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[49, 60, 61, 66, 94, 36, 85],⟨areaIndex (0,7,8),true,(121169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[50, 61, 62, 67, 13, 35, 12],⟨areaIndex (2,7,8),true,(128599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[51, 62, 63, 68, 66, 11, 40],⟨areaIndex (5,7,8),true,(131387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 65, 66, 76, 23, 14],⟨areaIndex (2,8,9),true,(126569/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 66],⟨areaIndex (0,1,3),true,(700221/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 67],⟨areaIndex (0,2,3),true,(728449/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 68],⟨areaIndex (2,3,5),true,(728449/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 92, 82],⟨areaIndex (0,1,9),true,(21289/62500)⟩⟩,
   .regular ⟨.polynomial 37,[106, 7, 6],⟨areaIndex (0,2,8),true,(21423/62500)⟩⟩, .regular ⟨.polynomial 38,[107, 94, 20],⟨areaIndex (0,2,9),true,(19251/62500)⟩⟩,
   .regular ⟨.polynomial 39,[103, 9, 72],⟨areaIndex (0,3,7),true,(307169/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 44, 77],⟨areaIndex (1,3,4),true,(174107/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(174107/500000)⟩, ⟨areaIndex (0,3,7),true,(307169/1000000)⟩, ⟨areaIndex (0,2,9),true,(19251/62500)⟩,
   ⟨areaIndex (0,2,8),true,(21423/62500)⟩, ⟨areaIndex (0,1,9),true,(21289/62500)⟩, ⟨areaIndex (2,3,5),true,(728449/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(728449/1000000)⟩, ⟨areaIndex (0,1,3),true,(700221/1000000)⟩, ⟨areaIndex (2,8,9),true,(126569/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(131387/1000000)⟩, ⟨areaIndex (2,7,8),true,(128599/1000000)⟩, ⟨areaIndex (0,7,8),true,(121169/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[89, 43, 21],⟨areaIndex (1,4,5),true,(184509/500000)⟩⟩, .regular ⟨.polynomial 42,[19, 45, 79],⟨areaIndex (2,3,4),true,(357169/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[48, 85, 23],⟨areaIndex (2,4,5),true,(3743/10000)⟩⟩, .regular ⟨.polynomial 44,[86, 26, 53],⟨areaIndex (2,5,9),true,(7833/25000)⟩⟩,
   .regular ⟨.polynomial 45,[82, 78, 16],⟨areaIndex (3,4,7),true,(142943/500000)⟩⟩, .regular ⟨.polynomial 46,[80, 79, 14],⟨areaIndex (3,5,7),true,(317387/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[124, 91, 12, 100, 73],⟨areaIndex (1,2,3),true,(55039/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 4, 118, 5, 35],⟨areaIndex (0,2,4),true,(168619/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 91, 119, 32, 36],⟨areaIndex (0,2,7),true,(19031/200000)⟩⟩, .regular ⟨.polynomial 5,[16, 94, 44, 2, 78],⟨areaIndex (1,3,9),true,(109949/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 90, 117, 8, 38],⟨areaIndex (0,3,4),true,(55657/500000)⟩⟩, .regular ⟨.polynomial 7,[17, 85, 116, 35, 26],⟨areaIndex (2,3,8),true,(73471/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(73471/500000)⟩, ⟨areaIndex (0,3,4),true,(55657/500000)⟩, ⟨areaIndex (1,3,9),true,(109949/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(19031/200000)⟩, ⟨areaIndex (0,2,4),true,(168619/500000)⟩, ⟨areaIndex (1,2,3),true,(55039/500000)⟩,
   ⟨areaIndex (3,5,7),true,(317387/1000000)⟩, ⟨areaIndex (3,4,7),true,(142943/500000)⟩, ⟨areaIndex (2,5,9),true,(7833/25000)⟩,
   ⟨areaIndex (2,4,5),true,(3743/10000)⟩, ⟨areaIndex (2,3,4),true,(357169/1000000)⟩, ⟨areaIndex (1,4,5),true,(184509/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[17, 89, 97, 92, 38],⟨areaIndex (3,5,9),true,(39147/125000)⟩⟩, .regular ⟨.polynomial 51,[124, 93, 116, 18, 40],⟨areaIndex (0,3,5),true,(56953/500000)⟩⟩,
   .regular ⟨.polynomial 52,[43, 15, 97, 21, 109, 0, 83],⟨areaIndex (1,5,7),true,(15027/125000)⟩⟩, .regular ⟨.polynomial 53,[13, 116, 95, 6, 12, 16, 43],⟨areaIndex (0,4,7),true,(173141/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 116, 96, 19, 13, 121, 44],⟨areaIndex (0,4,8),true,(110147/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 2, 97, 112, 22, 106, 44],⟨areaIndex (1,3,7),true,(88963/500000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 113, 14, 0, 103, 3, 46],⟨areaIndex (1,7,9),true,(52951/500000)⟩⟩, .regular ⟨.polynomial 57,[19, 102, 14, 48, 108, 24, 46],⟨areaIndex (1,3,7),true,(194249/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 103, 6, 115, 136, 44, 85],⟨areaIndex (0,2,7),true,(11953/125000)⟩⟩, .regular ⟨.polynomial 12,[1, 124, 22, 20, 37, 101, 92],⟨areaIndex (4,5,7),true,(165587/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[140, 17, 15, 6, 28, 111, 93],⟨areaIndex (2,4,7),true,(8049/62500)⟩⟩, .regular ⟨.polynomial 14,[30, 95, 13, 6, 27, 101, 89],⟨areaIndex (1,4,8),true,(69867/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(69867/500000)⟩, ⟨areaIndex (2,4,7),true,(8049/62500)⟩, ⟨areaIndex (4,5,7),true,(165587/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11953/125000)⟩, ⟨areaIndex (1,3,7),true,(194249/1000000)⟩, ⟨areaIndex (1,7,9),true,(52951/500000)⟩,
   ⟨areaIndex (1,3,7),true,(88963/500000)⟩, ⟨areaIndex (0,4,8),true,(110147/1000000)⟩, ⟨areaIndex (0,4,7),true,(173141/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(15027/125000)⟩, ⟨areaIndex (0,3,5),true,(56953/500000)⟩, ⟨areaIndex (3,5,9),true,(39147/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 59,[30, 44, 10, 68, 135, 102, 52],⟨areaIndex (0,4,8),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 15,[31, 97, 110, 0, 27, 103, 91],⟨areaIndex (2,4,8),true,(137913/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[31, 123, 12, 49, 137, 39, 95],⟨areaIndex (5,7,9),true,(21381/200000)⟩⟩, .regular ⟨.polynomial 18,[33, 99, 16, 35, 19, 100, 53],⟨areaIndex (0,8,9),true,(16731/100000)⟩⟩,
   .regular ⟨.polynomial 19,[108, 36, 25, 101, 33, 100, 54],⟨areaIndex (5,8,9),true,(168979/1000000)⟩⟩, .regular ⟨.polynomial 20,[100, 45, 9],⟨areaIndex (0,3,7),false,(265803/500000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 14, 7],⟨areaIndex (0,2,4),true,(397549/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 42, 41],⟨areaIndex (0,2,8),true,(21587/62500)⟩⟩,
   .regular ⟨.polynomial 62,[11, 129, 55],⟨areaIndex (0,2,9),true,(3883/12500)⟩⟩, .regular ⟨.polynomial 25,[21, 7, 111],⟨areaIndex (2,3,4),true,(75571/200000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 117, 12],⟨areaIndex (2,4,5),true,(387371/1000000)⟩⟩, .regular ⟨.polynomial 28,[110, 108, 6],⟨areaIndex (3,5,9),true,(354979/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(354979/1000000)⟩, ⟨areaIndex (2,4,5),true,(387371/1000000)⟩, ⟨areaIndex (2,3,4),true,(75571/200000)⟩,
   ⟨areaIndex (0,2,9),true,(3883/12500)⟩, ⟨areaIndex (0,2,8),true,(21587/62500)⟩, ⟨areaIndex (0,2,4),true,(397549/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(265803/500000)⟩, ⟨areaIndex (5,8,9),true,(168979/1000000)⟩, ⟨areaIndex (0,8,9),true,(16731/100000)⟩,
   ⟨areaIndex (5,7,9),true,(21381/200000)⟩, ⟨areaIndex (2,4,8),true,(137913/1000000)⟩, ⟨areaIndex (0,4,8),true,(5967/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 29 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [31, 6] ⟨areaIndex (0,3,4),true,(34331/250000)⟩, .regular ⟨.polynomial 30,[30],⟨areaIndex (1,2,5),true,(55039/500000)⟩⟩,
   .regular ⟨.polynomial 31,[43],⟨areaIndex (3,4,5),false,(271551/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,4,5),false,(124429/200000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(612629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[112, 21, 42, 57, 8, 135, 126],⟨areaIndex (2,7,9),true,(28203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[112, 131, 26, 58, 48, 35, 8],⟨areaIndex (2,3,7),true,(228561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[112, 0, 44, 22, 146, 8, 123],⟨areaIndex (4,5,7),true,(48387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[113, 32, 149, 12, 30, 49],⟨areaIndex (3,5,8),true,(18789/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[114, 33, 150, 13, 148, 10, 125],⟨areaIndex (4,5,8),true,(61721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[113, 4, 143, 25, 21, 20, 118],⟨areaIndex (4,7,8),true,(10437/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[17, 121, 58, 152, 54, 27],⟨areaIndex (1,3,8),true,(489/3125)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(489/3125)⟩, ⟨areaIndex (4,7,8),true,(10437/100000)⟩, ⟨areaIndex (4,5,8),true,(61721/500000)⟩,
   ⟨areaIndex (3,5,8),true,(18789/200000)⟩, ⟨areaIndex (4,5,7),true,(48387/250000)⟩, ⟨areaIndex (2,3,7),true,(228561/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(28203/200000)⟩, ⟨areaIndex (2,3,4),false,(612629/1000000)⟩, ⟨areaIndex (2,4,5),false,(124429/200000)⟩,
   ⟨areaIndex (3,4,5),false,(271551/1000000)⟩, ⟨areaIndex (1,2,5),true,(55039/500000)⟩, ⟨areaIndex (0,3,4),true,(34331/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[18, 122, 59, 153, 54, 5],⟨areaIndex (2,3,8),true,(8371/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[19, 123, 60, 154, 18, 8, 26],⟨areaIndex (2,4,8),false,(306203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[20, 124, 61, 155, 17, 135, 8],⟨areaIndex (2,8,9),true,(69737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 129, 25, 2, 146, 31, 140],⟨areaIndex (1,7,8),true,(7237/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[80, 46, 135, 9, 170, 59, 168],⟨areaIndex (0,1,7),true,(155261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[81, 47, 136, 10, 59, 164],⟨areaIndex (0,2,7),true,(98127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 137, 31, 13, 15],⟨areaIndex (3,4,7),false,(450449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 11, 138, 32, 140, 132, 19],⟨areaIndex (3,7,9),true,(175033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 9, 130, 134, 42, 159, 157],⟨areaIndex (0,5,8),true,(97843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[2, 10, 131, 135, 134, 1],⟨areaIndex (3,8,9),true,(93739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[119, 130, 0, 136, 15, 35, 16],⟨areaIndex (2,7,8),true,(143793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[120, 131, 1, 137, 53, 15, 32],⟨areaIndex (5,7,8),true,(146813/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(146813/1000000)⟩, ⟨areaIndex (2,7,8),true,(143793/1000000)⟩, ⟨areaIndex (3,8,9),true,(93739/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(97843/1000000)⟩, ⟨areaIndex (3,7,9),true,(175033/1000000)⟩, ⟨areaIndex (3,4,7),false,(450449/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(98127/1000000)⟩, ⟨areaIndex (0,1,7),true,(155261/1000000)⟩, ⟨areaIndex (1,7,8),true,(7237/62500)⟩,
   ⟨areaIndex (2,8,9),true,(69737/500000)⟩, ⟨areaIndex (2,4,8),false,(306203/1000000)⟩, ⟨areaIndex (2,3,8),true,(8371/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[120, 31, 2, 15, 61, 161, 157],⟨areaIndex (0,7,8),true,(137131/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 135],⟨areaIndex (0,1,3),true,(357821/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 136],⟨areaIndex (0,2,3),true,(743643/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 137],⟨areaIndex (2,3,5),true,(743643/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[135, 11, 44],⟨areaIndex (0,3,7),false,(530969/1000000)⟩⟩, .regular ⟨.polynomial 0,[136, 12, 66],⟨areaIndex (1,3,7),false,(418049/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 163, 47],⟨areaIndex (0,1,9),true,(354163/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 51, 44],⟨areaIndex (0,2,4),true,(100013/250000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 7, 9],⟨areaIndex (0,2,8),true,(379051/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 166, 27],⟨areaIndex (0,2,9),true,(166071/500000)⟩⟩,
   .regular ⟨.polynomial 39,[175, 9, 144],⟨areaIndex (0,3,7),true,(323131/1000000)⟩⟩, .regular ⟨.polynomial 64,[176, 43, 13],⟨areaIndex (0,3,9),true,(354049/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(354049/1000000)⟩, ⟨areaIndex (0,3,7),true,(323131/1000000)⟩, ⟨areaIndex (0,2,9),true,(166071/500000)⟩,
   ⟨areaIndex (0,2,8),true,(379051/1000000)⟩, ⟨areaIndex (0,2,4),true,(100013/250000)⟩, ⟨areaIndex (0,1,9),true,(354163/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(418049/1000000)⟩, ⟨areaIndex (0,3,7),false,(530969/1000000)⟩, ⟨areaIndex (2,3,5),true,(743643/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(743643/1000000)⟩, ⟨areaIndex (0,1,3),true,(357821/500000)⟩, ⟨areaIndex (0,7,8),true,(137131/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[24, 48, 150],⟨areaIndex (1,3,4),true,(194607/500000)⟩⟩, .regular ⟨.polynomial 42,[24, 47, 151],⟨areaIndex (2,3,4),true,(398333/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[51, 157, 30],⟨areaIndex (2,4,5),true,(103833/250000)⟩⟩, .regular ⟨.polynomial 44,[158, 33, 48],⟨areaIndex (2,5,9),true,(8523/25000)⟩⟩,
   .regular ⟨.polynomial 45,[154, 150, 29],⟨areaIndex (3,4,7),true,(29037/100000)⟩⟩, .regular ⟨.polynomial 46,[32, 151, 17],⟨areaIndex (3,5,7),true,(166879/500000)⟩⟩,
   .regular ⟨.polynomial 65,[33, 20, 49],⟨areaIndex (3,5,9),true,(356663/1000000)⟩⟩, .regular ⟨.polynomial 66,[72, 168, 174, 6, 13],⟨areaIndex (1,2,4),true,(111073/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[198, 165, 17, 174, 147],⟨areaIndex (1,2,3),true,(56057/500000)⟩⟩, .regular ⟨.polynomial 48,[18, 164, 192, 38, 109],⟨areaIndex (0,2,7),true,(19937/200000)⟩⟩,
   .regular ⟨.polynomial 5,[20, 167, 10, 1, 151],⟨areaIndex (1,3,9),true,(118147/1000000)⟩⟩, .regular ⟨.polynomial 6,[21, 157, 188, 63, 18],⟨areaIndex (1,3,8),true,(19921/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(19921/125000)⟩, ⟨areaIndex (1,3,9),true,(118147/1000000)⟩, ⟨areaIndex (0,2,7),true,(19937/200000)⟩,
   ⟨areaIndex (1,2,3),true,(56057/500000)⟩, ⟨areaIndex (1,2,4),true,(111073/1000000)⟩, ⟨areaIndex (3,5,9),true,(356663/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(166879/500000)⟩, ⟨areaIndex (3,4,7),true,(29037/100000)⟩, ⟨areaIndex (2,5,9),true,(8523/25000)⟩,
   ⟨areaIndex (2,4,5),true,(103833/250000)⟩, ⟨areaIndex (2,3,4),true,(398333/1000000)⟩, ⟨areaIndex (1,3,4),true,(194607/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[150, 43, 47, 169, 21],⟨areaIndex (3,4,9),false,(39057/62500)⟩⟩, .regular ⟨.polynomial 68,[71, 36, 190, 21, 154],⟨areaIndex (3,5,8),true,(9811/100000)⟩⟩,
   .regular ⟨.polynomial 7,[23, 160, 191, 43, 21],⟨areaIndex (2,3,8),true,(85141/500000)⟩⟩, .regular ⟨.polynomial 51,[198, 167, 190, 23, 47],⟨areaIndex (0,3,5),true,(125063/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 160, 37, 166, 38],⟨areaIndex (3,8,9),true,(94079/1000000)⟩⟩, .regular ⟨.polynomial 70,[9, 18, 178, 26, 184, 52, 160],⟨areaIndex (2,4,7),true,(66907/500000)⟩⟩,
   .regular ⟨.polynomial 52,[52, 19, 173, 28, 185, 2, 159],⟨areaIndex (1,5,7),true,(25299/200000)⟩⟩, .regular ⟨.polynomial 53,[17, 192, 171, 9, 16, 20, 119],⟨areaIndex (0,4,7),true,(24879/125000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 35, 172, 23, 17, 197, 120],⟨areaIndex (0,4,8),true,(124423/1000000)⟩⟩, .regular ⟨.polynomial 55,[19, 2, 173, 188, 29, 182, 53],⟨areaIndex (1,3,7),true,(206053/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 189, 18, 0, 179, 3, 122],⟨areaIndex (1,7,9),true,(126991/1000000)⟩⟩, .regular ⟨.polynomial 71,[24, 69, 169, 27, 200, 5, 54],⟨areaIndex (0,7,8),true,(30757/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(30757/200000)⟩, ⟨areaIndex (1,7,9),true,(126991/1000000)⟩, ⟨areaIndex (1,3,7),true,(206053/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(124423/1000000)⟩, ⟨areaIndex (0,4,7),true,(24879/125000)⟩, ⟨areaIndex (1,5,7),true,(25299/200000)⟩,
   ⟨areaIndex (2,4,7),true,(66907/500000)⟩, ⟨areaIndex (3,8,9),true,(94079/1000000)⟩, ⟨areaIndex (0,3,5),true,(125063/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(85141/500000)⟩, ⟨areaIndex (3,5,8),true,(9811/100000)⟩, ⟨areaIndex (3,4,9),false,(39057/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 72,[18, 70, 170, 21, 10, 6, 55],⟨areaIndex (5,7,8),true,(159613/1000000)⟩⟩, .regular ⟨.polynomial 57,[24, 180, 20, 59, 186, 33, 57],⟨areaIndex (1,3,7),true,(110359/500000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 181, 10, 193, 214, 55, 163],⟨areaIndex (0,2,7),true,(50433/500000)⟩⟩, .regular ⟨.polynomial 13,[217, 22, 18, 7, 36, 188, 170],⟨areaIndex (2,4,7),true,(841/6250)⟩⟩,
   .regular ⟨.polynomial 14,[38, 172, 17, 7, 33, 178, 166],⟨areaIndex (1,4,8),true,(9157/62500)⟩⟩, .regular ⟨.polynomial 59,[38, 55, 13, 75, 212, 179, 129],⟨areaIndex (0,4,8),true,(129761/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 174, 187, 0, 32, 180, 168],⟨areaIndex (2,4,8),true,(143849/1000000)⟩⟩, .regular ⟨.polynomial 60,[39, 200, 15, 61, 214, 47, 172],⟨areaIndex (5,7,9),true,(14327/125000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 176, 67, 53, 36, 15, 63],⟨areaIndex (0,8,9),true,(102793/500000)⟩⟩, .regular ⟨.polynomial 19,[185, 54, 30, 16, 41, 177, 64],⟨areaIndex (5,8,9),true,(98921/500000)⟩⟩,
   .regular ⟨.polynomial 20,[177, 53, 8],⟨areaIndex (0,3,7),false,(1009/2000)⟩⟩, .regular ⟨.polynomial 21,[178, 212, 23],⟨areaIndex (0,1,8),false,(628111/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(628111/1000000)⟩, ⟨areaIndex (0,3,7),false,(1009/2000)⟩, ⟨areaIndex (5,8,9),true,(98921/500000)⟩,
   ⟨areaIndex (0,8,9),true,(102793/500000)⟩, ⟨areaIndex (5,7,9),true,(14327/125000)⟩, ⟨areaIndex (2,4,8),true,(143849/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(129761/1000000)⟩, ⟨areaIndex (1,4,8),true,(9157/62500)⟩, ⟨areaIndex (2,4,7),true,(841/6250)⟩,
   ⟨areaIndex (0,2,7),true,(50433/500000)⟩, ⟨areaIndex (1,3,7),true,(110359/500000)⟩, ⟨areaIndex (5,7,8),true,(159613/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 61,[9, 16, 8],⟨areaIndex (0,2,4),true,(217229/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 13, 50],⟨areaIndex (0,2,8),true,(99611/250000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 207, 68],⟨areaIndex (0,2,9),true,(334881/1000000)⟩⟩, .regular ⟨.polynomial 73,[216, 15, 185],⟨areaIndex (0,3,7),true,(67957/200000)⟩⟩,
   .regular ⟨.polynomial 24,[217, 7, 23],⟨areaIndex (0,3,9),true,(78533/200000)⟩⟩, .regular ⟨.polynomial 25,[26, 10, 191],⟨areaIndex (2,3,4),true,(407131/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 197, 70],⟨areaIndex (2,4,5),true,(105277/250000)⟩⟩, .regular ⟨.polynomial 74,[193, 26, 187],⟨areaIndex (3,4,9),true,(280079/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[30, 190, 19],⟨areaIndex (3,5,7),true,(350723/1000000)⟩⟩, .regular ⟨.polynomial 28,[31, 28, 11],⟨areaIndex (3,5,9),true,(390031/1000000)⟩⟩,
   .support 29 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [41, 11] ⟨areaIndex (0,3,4),true,(147171/1000000)⟩, .regular ⟨.polynomial 30,[38],⟨areaIndex (1,2,5),true,(56057/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(56057/500000)⟩, ⟨areaIndex (0,3,4),true,(147171/1000000)⟩, ⟨areaIndex (3,5,9),true,(390031/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(350723/1000000)⟩, ⟨areaIndex (3,4,9),true,(280079/1000000)⟩, ⟨areaIndex (2,4,5),true,(105277/250000)⟩,
   ⟨areaIndex (2,3,4),true,(407131/1000000)⟩, ⟨areaIndex (0,3,9),true,(78533/200000)⟩, ⟨areaIndex (0,3,7),true,(67957/200000)⟩,
   ⟨areaIndex (0,2,9),true,(334881/1000000)⟩, ⟨areaIndex (0,2,8),true,(99611/250000)⟩, ⟨areaIndex (0,2,4),true,(217229/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[56],⟨areaIndex (3,4,5),false,(256357/1000000)⟩⟩, .regular ⟨.polynomial 32,[7],⟨areaIndex (2,4,5),false,(592869/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (2,3,4),false,(144723/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[194, 25, 11, 70, 12, 217, 208],⟨areaIndex (2,7,9),true,(76817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[194, 213, 32, 71, 11, 41, 8],⟨areaIndex (3,7,9),true,(44711/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[17, 73, 29, 72, 62, 44, 38],⟨areaIndex (2,3,7),true,(121457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[195, 0, 14, 27, 229, 11, 206],⟨areaIndex (4,5,7),true,(54243/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[196, 40, 232, 17, 39, 63],⟨areaIndex (3,5,8),true,(20117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[197, 41, 233, 18, 231, 13, 208],⟨areaIndex (4,5,8),true,(126931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[196, 5, 226, 30, 27, 26, 201],⟨areaIndex (4,7,8),true,(6747/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[23, 204, 34, 235, 68, 32],⟨areaIndex (1,3,8),true,(172609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[24, 205, 35, 236, 68, 5],⟨areaIndex (2,3,8),true,(90931/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(90931/500000)⟩, ⟨areaIndex (1,3,8),true,(172609/1000000)⟩, ⟨areaIndex (4,7,8),true,(6747/62500)⟩,
   ⟨areaIndex (4,5,8),true,(126931/1000000)⟩, ⟨areaIndex (3,5,8),true,(20117/200000)⟩, ⟨areaIndex (4,5,7),true,(54243/250000)⟩,
   ⟨areaIndex (2,3,7),true,(121457/500000)⟩, ⟨areaIndex (3,7,9),true,(44711/250000)⟩, ⟨areaIndex (2,7,9),true,(76817/500000)⟩,
   ⟨areaIndex (2,3,4),false,(144723/250000)⟩, ⟨areaIndex (2,4,5),false,(592869/1000000)⟩, ⟨areaIndex (3,4,5),false,(256357/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[25, 206, 36, 237, 23, 9, 32],⟨areaIndex (2,4,8),false,(65143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[26, 207, 37, 238, 22, 218, 9],⟨areaIndex (2,8,9),true,(29753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[27, 208, 38, 239, 21, 9],⟨areaIndex (3,8,9),true,(13169/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 213, 32, 3, 230, 37, 224],⟨areaIndex (1,7,8),true,(1949/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[164, 19, 219, 10, 254, 74, 252],⟨areaIndex (0,1,7),true,(156843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[165, 20, 220, 11, 74, 248],⟨areaIndex (0,2,7),true,(101157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[16, 11, 221, 38, 207, 19, 50],⟨areaIndex (0,3,7),false,(502643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 12, 222, 39, 16, 18],⟨areaIndex (3,4,7),false,(414881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 13, 223, 40, 225, 24, 22],⟨areaIndex (3,7,9),true,(189761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 11, 215, 219, 53, 244, 242],⟨areaIndex (0,5,8),true,(50671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[57, 214, 7, 220, 79, 33, 31],⟨areaIndex (0,2,8),true,(33/80)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[58, 215, 8, 221, 17, 43, 19],⟨areaIndex (2,7,8),true,(153523/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(153523/1000000)⟩, ⟨areaIndex (0,2,8),true,(33/80)⟩, ⟨areaIndex (0,5,8),true,(50671/500000)⟩,
   ⟨areaIndex (3,7,9),true,(189761/1000000)⟩, ⟨areaIndex (3,4,7),false,(414881/1000000)⟩, ⟨areaIndex (0,3,7),false,(502643/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101157/1000000)⟩, ⟨areaIndex (0,1,7),true,(156843/1000000)⟩, ⟨areaIndex (1,7,8),true,(1949/15625)⟩,
   ⟨areaIndex (3,8,9),true,(13169/125000)⟩, ⟨areaIndex (2,8,9),true,(29753/200000)⟩, ⟨areaIndex (2,4,8),false,(65143/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[59, 216, 9, 222, 27, 17, 40],⟨areaIndex (5,7,8),true,(167009/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 219],⟨areaIndex (0,1,3),true,(362293/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 220],⟨areaIndex (0,2,3),true,(753373/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 221],⟨areaIndex (2,3,5),true,(753373/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[219, 11, 36],⟨areaIndex (1,3,7),false,(383851/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 246, 54],⟨areaIndex (0,1,9),true,(188417/500000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 58, 50],⟨areaIndex (0,2,4),true,(434749/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 248, 27],⟨areaIndex (0,2,9),true,(347791/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[257, 47, 17],⟨areaIndex (0,3,9),true,(201969/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 52, 231],⟨areaIndex (1,3,4),true,(412121/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 51, 232],⟨areaIndex (2,3,4),true,(418711/1000000)⟩⟩, .regular ⟨.polynomial 43,[55, 238, 28],⟨areaIndex (2,4,5),true,(111133/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(111133/250000)⟩, ⟨areaIndex (2,3,4),true,(418711/1000000)⟩, ⟨areaIndex (1,3,4),true,(412121/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(201969/500000)⟩, ⟨areaIndex (0,2,9),true,(347791/1000000)⟩, ⟨areaIndex (0,2,4),true,(434749/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(188417/500000)⟩, ⟨areaIndex (1,3,7),false,(383851/1000000)⟩, ⟨areaIndex (2,3,5),true,(753373/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(753373/1000000)⟩, ⟨areaIndex (0,1,3),true,(362293/500000)⟩, ⟨areaIndex (5,7,8),true,(167009/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[234, 230, 26],⟨areaIndex (3,4,7),true,(4593/15625)⟩⟩, .regular ⟨.polynomial 46,[29, 231, 12],⟨areaIndex (3,5,7),true,(180297/500000)⟩⟩,
   .regular ⟨.polynomial 66,[77, 247, 253, 4, 9],⟨areaIndex (1,2,4),true,(31753/250000)⟩⟩, .regular ⟨.polynomial 3,[277, 244, 12, 253, 226],⟨areaIndex (1,2,3),true,(56709/500000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 243, 271, 34, 188],⟨areaIndex (0,2,7),true,(20431/200000)⟩⟩, .regular ⟨.polynomial 5,[15, 246, 8, 1, 230],⟨areaIndex (1,3,9),true,(62939/500000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 236, 267, 64, 23],⟨areaIndex (1,3,8),true,(87451/500000)⟩⟩, .regular ⟨.polynomial 67,[229, 40, 44, 248, 16],⟨areaIndex (3,4,9),false,(580723/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[76, 32, 269, 16, 233],⟨areaIndex (3,5,8),true,(103201/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 239, 270, 39, 26],⟨areaIndex (2,3,8),true,(92167/500000)⟩⟩,
   .regular ⟨.polynomial 51,[277, 246, 269, 18, 44],⟨areaIndex (0,3,5),true,(26553/200000)⟩⟩, .regular ⟨.polynomial 69,[1, 239, 33, 245, 34],⟨areaIndex (3,8,9),true,(23777/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(23777/200000)⟩, ⟨areaIndex (0,3,5),true,(26553/200000)⟩, ⟨areaIndex (2,3,8),true,(92167/500000)⟩,
   ⟨areaIndex (3,5,8),true,(103201/1000000)⟩, ⟨areaIndex (3,4,9),false,(580723/1000000)⟩, ⟨areaIndex (1,3,8),true,(87451/500000)⟩,
   ⟨areaIndex (1,3,9),true,(62939/500000)⟩, ⟨areaIndex (0,2,7),true,(20431/200000)⟩, ⟨areaIndex (1,2,3),true,(56709/500000)⟩,
   ⟨areaIndex (1,2,4),true,(31753/250000)⟩, ⟨areaIndex (3,5,7),true,(180297/500000)⟩, ⟨areaIndex (3,4,7),true,(4593/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 70,[9, 56, 257, 21, 263, 49, 239],⟨areaIndex (2,4,7),true,(72067/500000)⟩⟩, .regular ⟨.polynomial 52,[49, 57, 252, 23, 264, 2, 238],⟨areaIndex (1,5,7),true,(8189/62500)⟩⟩,
   .regular ⟨.polynomial 53,[15, 271, 250, 9, 14, 58, 198],⟨areaIndex (0,4,7),true,(10997/50000)⟩⟩, .regular ⟨.polynomial 54,[16, 29, 251, 28, 15, 276, 199],⟨areaIndex (0,4,8),true,(6733/50000)⟩⟩,
   .regular ⟨.polynomial 71,[60, 69, 246, 21, 277, 3, 49],⟨areaIndex (0,7,8),true,(177431/1000000)⟩⟩, .regular ⟨.polynomial 72,[15, 70, 247, 17, 8, 4, 50],⟨areaIndex (5,7,8),true,(93357/500000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 257, 17, 54, 263, 26, 52],⟨areaIndex (1,3,7),true,(238411/1000000)⟩⟩, .regular ⟨.polynomial 58,[29, 258, 8, 270, 291, 49, 240],⟨areaIndex (0,2,7),true,(10379/100000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 248, 14, 4, 26, 254, 242],⟨areaIndex (1,4,8),true,(38293/250000)⟩⟩, .regular ⟨.polynomial 59,[30, 48, 10, 74, 288, 255, 205],⟨areaIndex (0,4,8),true,(136023/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[31, 250, 263, 0, 26, 256, 244],⟨areaIndex (2,4,8),true,(18453/125000)⟩⟩, .regular ⟨.polynomial 60,[31, 276, 12, 55, 290, 38, 248],⟨areaIndex (5,7,9),true,(15027/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(15027/125000)⟩, ⟨areaIndex (2,4,8),true,(18453/125000)⟩, ⟨areaIndex (0,4,8),true,(136023/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(38293/250000)⟩, ⟨areaIndex (0,2,7),true,(10379/100000)⟩, ⟨areaIndex (1,3,7),true,(238411/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93357/500000)⟩, ⟨areaIndex (0,7,8),true,(177431/1000000)⟩, ⟨areaIndex (0,4,8),true,(6733/50000)⟩,
   ⟨areaIndex (0,4,7),true,(10997/50000)⟩, ⟨areaIndex (1,5,7),true,(8189/62500)⟩, ⟨areaIndex (2,4,7),true,(72067/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[260, 46, 24, 12, 32, 252, 57],⟨areaIndex (5,8,9),true,(236221/1000000)⟩⟩, .regular ⟨.polynomial 20,[44, 69, 6],⟨areaIndex (0,1,3),true,(735039/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[253, 45, 7],⟨areaIndex (0,3,7),false,(19409/40000)⟩⟩, .regular ⟨.polynomial 21,[254, 288, 20],⟨areaIndex (0,1,8),false,(612577/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[47, 13, 273],⟨areaIndex (0,1,4),true,(469783/1000000)⟩⟩, .regular ⟨.polynomial 61,[9, 14, 16],⟨areaIndex (0,2,4),true,(58483/125000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 13, 42],⟨areaIndex (0,2,8),true,(54343/125000)⟩⟩, .regular ⟨.polynomial 62,[11, 284, 63],⟨areaIndex (0,2,9),true,(43803/125000)⟩⟩,
   .regular ⟨.polynomial 73,[293, 15, 262],⟨areaIndex (0,3,7),true,(363431/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 10, 267],⟨areaIndex (2,3,4),true,(212479/500000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 273, 63],⟨areaIndex (2,4,5),true,(227053/500000)⟩⟩, .regular ⟨.polynomial 27,[274, 67, 11],⟨areaIndex (2,5,9),true,(7337/20000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7337/20000)⟩, ⟨areaIndex (2,4,5),true,(227053/500000)⟩, ⟨areaIndex (2,3,4),true,(212479/500000)⟩,
   ⟨areaIndex (0,3,7),true,(363431/1000000)⟩, ⟨areaIndex (0,2,9),true,(43803/125000)⟩, ⟨areaIndex (0,2,8),true,(54343/125000)⟩,
   ⟨areaIndex (0,2,4),true,(58483/125000)⟩, ⟨areaIndex (0,1,4),true,(469783/1000000)⟩, ⟨areaIndex (0,1,8),false,(612577/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(19409/40000)⟩, ⟨areaIndex (0,1,3),true,(735039/1000000)⟩, ⟨areaIndex (5,8,9),true,(236221/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 74,[270, 24, 264],⟨areaIndex (3,4,9),true,(60977/200000)⟩⟩, .regular ⟨.polynomial 75,[28, 267, 19],⟨areaIndex (3,5,7),true,(76583/200000)⟩⟩,
   .regular ⟨.polynomial 28,[29, 26, 13],⟨areaIndex (3,5,9),true,(458307/1000000)⟩⟩, .support 29 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [38, 12] ⟨areaIndex (0,3,4),true,(6181/40000)⟩,
   .regular ⟨.polynomial 30,[36],⟨areaIndex (1,2,5),true,(56709/500000)⟩⟩, .regular ⟨.polynomial 31,[49],⟨areaIndex (3,4,5),false,(246627/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (2,4,5),false,(287521/500000)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,4),false,(272947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[271, 25, 11, 63, 271],⟨areaIndex (0,1,7),false,(278637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, true⟩,[272, 26, 12, 64, 16, 5],⟨areaIndex (0,4,7),true,(55359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[273, 27, 13, 65, 14, 296, 287],⟨areaIndex (2,7,9),true,(162703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[19, 67, 30, 66, 56, 43, 37],⟨areaIndex (2,3,7),true,(130943/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(130943/500000)⟩, ⟨areaIndex (2,7,9),true,(162703/1000000)⟩, ⟨areaIndex (0,4,7),true,(55359/250000)⟩,
   ⟨areaIndex (0,1,7),false,(278637/1000000)⟩, ⟨areaIndex (2,3,4),false,(272947/500000)⟩, ⟨areaIndex (2,4,5),false,(287521/500000)⟩,
   ⟨areaIndex (3,4,5),false,(246627/1000000)⟩, ⟨areaIndex (1,2,5),true,(56709/500000)⟩, ⟨areaIndex (0,3,4),true,(6181/40000)⟩,
   ⟨areaIndex (3,5,9),true,(458307/1000000)⟩, ⟨areaIndex (3,5,7),true,(76583/200000)⟩, ⟨areaIndex (3,4,9),true,(60977/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[273, 0, 15, 28, 307, 13, 284],⟨areaIndex (4,5,7),true,(47787/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[274, 39, 310, 18, 38, 57],⟨areaIndex (3,5,8),true,(26281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[275, 40, 311, 19, 309, 15, 286],⟨areaIndex (4,5,8),true,(130343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[274, 4, 304, 31, 29, 28, 279],⟨areaIndex (4,7,8),true,(55203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[25, 282, 35, 313, 279, 7],⟨areaIndex (0,1,8),false,(149093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[26, 283, 36, 314, 27, 34],⟨areaIndex (1,3,8),true,(93287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[27, 284, 37, 315, 63, 6],⟨areaIndex (2,3,8),true,(48647/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[28, 285, 38, 316, 25, 11, 42],⟨areaIndex (2,4,8),false,(219341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 290, 33, 1, 307, 37, 301],⟨areaIndex (1,7,8),true,(66161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[241, 19, 296, 9, 331, 31, 329],⟨areaIndex (0,1,7),true,(9927/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[242, 20, 297, 10, 67, 325],⟨areaIndex (0,2,7),true,(1041/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[16, 10, 298, 46, 284, 19, 48],⟨areaIndex (0,3,7),false,(117543/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(117543/250000)⟩, ⟨areaIndex (0,2,7),true,(1041/10000)⟩, ⟨areaIndex (0,1,7),true,(9927/62500)⟩,
   ⟨areaIndex (1,7,8),true,(66161/500000)⟩, ⟨areaIndex (2,4,8),false,(219341/1000000)⟩, ⟨areaIndex (2,3,8),true,(48647/250000)⟩,
   ⟨areaIndex (1,3,8),true,(93287/500000)⟩, ⟨areaIndex (0,1,8),false,(149093/250000)⟩, ⟨areaIndex (4,7,8),true,(55203/500000)⟩,
   ⟨areaIndex (4,5,8),true,(130343/1000000)⟩, ⟨areaIndex (3,5,8),true,(26281/250000)⟩, ⟨areaIndex (4,5,7),true,(47787/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 299, 47, 16, 18],⟨areaIndex (3,4,7),false,(382597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 12, 300, 48, 245, 297],⟨areaIndex (3,5,7),false,(258967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 13, 301, 49, 303, 25, 23],⟨areaIndex (3,7,9),true,(218831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 14, 302, 50, 20],⟨areaIndex (4,5,7),false,(84477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 12, 294, 298, 53, 323, 321],⟨areaIndex (0,5,8),true,(52237/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[4, 13, 295, 299, 61, 62, 316],⟨areaIndex (1,2,8),true,(107159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[5, 14, 296, 300, 29, 3],⟨areaIndex (3,8,9),true,(63651/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[59, 295, 0, 301, 19, 54, 20],⟨areaIndex (2,7,8),true,(33193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[60, 296, 1, 302, 30, 19, 44],⟨areaIndex (5,7,8),true,(18831/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 0, 299, 19, 310, 33, 22],⟨areaIndex (2,8,9),true,(156319/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 300],⟨areaIndex (0,2,3),true,(153163/200000)⟩⟩, .regular ⟨.polynomial 35,[3, 301],⟨areaIndex (2,3,5),true,(153163/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(153163/200000)⟩, ⟨areaIndex (0,2,3),true,(153163/200000)⟩, ⟨areaIndex (2,8,9),true,(156319/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(18831/100000)⟩, ⟨areaIndex (2,7,8),true,(33193/200000)⟩, ⟨areaIndex (3,8,9),true,(63651/500000)⟩,
   ⟨areaIndex (1,2,8),true,(107159/1000000)⟩, ⟨areaIndex (0,5,8),true,(52237/500000)⟩, ⟨areaIndex (4,5,7),false,(84477/250000)⟩,
   ⟨areaIndex (3,7,9),true,(218831/1000000)⟩, ⟨areaIndex (3,5,7),false,(258967/500000)⟩, ⟨areaIndex (3,4,7),false,(382597/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 0,[14, 39, 53],⟨areaIndex (0,1,3),true,(380337/500000)⟩⟩, .regular ⟨.polynomial 0,[300, 15, 40],⟨areaIndex (1,3,7),false,(44777/125000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 28, 61],⟨areaIndex (0,2,4),true,(46967/100000)⟩⟩, .regular ⟨.polynomial 37,[16, 58, 7],⟨areaIndex (0,2,8),true,(55937/125000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 329, 29],⟨areaIndex (0,2,9),true,(359803/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 56, 311],⟨areaIndex (1,3,4),true,(216373/500000)⟩⟩,
   .regular ⟨.polynomial 77,[59, 64, 40],⟨areaIndex (1,3,5),true,(15047/20000)⟩⟩, .regular ⟨.polynomial 42,[24, 56, 313],⟨areaIndex (2,3,4),true,(108803/250000)⟩⟩,
   .regular ⟨.polynomial 43,[67, 319, 31],⟨areaIndex (2,4,5),true,(476069/1000000)⟩⟩, .regular ⟨.polynomial 44,[320, 34, 57],⟨areaIndex (2,5,9),true,(375919/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[316, 312, 30],⟨areaIndex (3,4,7),true,(148203/500000)⟩⟩, .regular ⟨.polynomial 46,[33, 313, 14],⟨areaIndex (3,5,7),true,(193217/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(193217/500000)⟩, ⟨areaIndex (3,4,7),true,(148203/500000)⟩, ⟨areaIndex (2,5,9),true,(375919/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(476069/1000000)⟩, ⟨areaIndex (2,3,4),true,(108803/250000)⟩, ⟨areaIndex (1,3,5),true,(15047/20000)⟩,
   ⟨areaIndex (1,3,4),true,(216373/500000)⟩, ⟨areaIndex (0,2,9),true,(359803/1000000)⟩, ⟨areaIndex (0,2,8),true,(55937/125000)⟩,
   ⟨areaIndex (0,2,4),true,(46967/100000)⟩, ⟨areaIndex (1,3,7),false,(44777/125000)⟩, ⟨areaIndex (0,1,3),true,(380337/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 78,[358, 73, 356, 13, 311],⟨areaIndex (0,2,5),true,(1483/15625)⟩⟩, .regular ⟨.polynomial 66,[81, 330, 336, 7, 11],⟨areaIndex (1,2,4),true,(28359/200000)⟩⟩,
   .regular ⟨.polynomial 3,[360, 327, 15, 336, 309],⟨areaIndex (1,2,3),true,(57543/500000)⟩⟩, .regular ⟨.polynomial 79,[7, 326, 15, 74, 44],⟨areaIndex (2,3,7),true,(4099/15625)⟩⟩,
   .regular ⟨.polynomial 80,[8, 6, 329, 7, 272],⟨areaIndex (2,4,9),true,(229193/1000000)⟩⟩, .regular ⟨.polynomial 6,[16, 319, 350, 70, 29],⟨areaIndex (1,3,8),true,(98809/500000)⟩⟩,
   .regular ⟨.polynomial 67,[312, 46, 50, 331, 19],⟨areaIndex (3,4,9),false,(134203/250000)⟩⟩, .regular ⟨.polynomial 68,[80, 36, 352, 19, 316],⟨areaIndex (3,5,8),true,(4317/40000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 322, 353, 4, 32],⟨areaIndex (2,3,8),true,(25421/125000)⟩⟩, .regular ⟨.polynomial 81,[12, 321, 4, 42, 37],⟨areaIndex (4,5,9),true,(338049/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 330, 353, 22, 51],⟨areaIndex (0,3,5),true,(139203/1000000)⟩⟩, .regular ⟨.polynomial 82,[62, 334, 352, 7, 33],⟨areaIndex (0,2,7),true,(56181/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(56181/500000)⟩, ⟨areaIndex (0,3,5),true,(139203/1000000)⟩, ⟨areaIndex (4,5,9),true,(338049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(25421/125000)⟩, ⟨areaIndex (3,5,8),true,(4317/40000)⟩, ⟨areaIndex (3,4,9),false,(134203/250000)⟩,
   ⟨areaIndex (1,3,8),true,(98809/500000)⟩, ⟨areaIndex (2,4,9),true,(229193/1000000)⟩, ⟨areaIndex (2,3,7),true,(4099/15625)⟩,
   ⟨areaIndex (1,2,3),true,(57543/500000)⟩, ⟨areaIndex (1,2,4),true,(28359/200000)⟩, ⟨areaIndex (0,2,5),true,(1483/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 69,[3, 324, 26, 330, 40],⟨areaIndex (3,8,9),true,(76253/500000)⟩⟩, .regular ⟨.polynomial 70,[11, 64, 342, 26, 348, 57, 324],⟨areaIndex (2,4,7),true,(77869/500000)⟩⟩,
   .regular ⟨.polynomial 52,[57, 65, 337, 25, 349, 3, 323],⟨areaIndex (1,5,7),true,(138897/1000000)⟩⟩, .regular ⟨.polynomial 83,[327, 28, 29, 59, 10, 360, 321],⟨areaIndex (2,4,8),true,(149719/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 357, 336, 4, 19, 67, 284],⟨areaIndex (0,4,7),true,(30863/125000)⟩⟩, .regular ⟨.polynomial 54,[21, 36, 337, 25, 20, 362, 285],⟨areaIndex (0,4,8),true,(36207/250000)⟩⟩,
   .regular ⟨.polynomial 84,[8, 353, 20, 347, 13, 3, 59],⟨areaIndex (1,7,9),true,(170827/1000000)⟩⟩, .regular ⟨.polynomial 85,[32, 46, 70, 37, 7, 13, 50],⟨areaIndex (2,3,7),true,(272453/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[71, 4, 334, 29, 365, 6, 60],⟨areaIndex (0,7,8),true,(103111/500000)⟩⟩, .regular ⟨.polynomial 72,[21, 5, 335, 24, 13, 7, 61],⟨areaIndex (5,7,8),true,(217879/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 345, 23, 65, 351, 34, 63],⟨areaIndex (1,3,7),true,(252301/1000000)⟩⟩, .regular ⟨.polynomial 86,[26, 337, 346, 341, 9, 15, 43],⟨areaIndex (2,3,8),true,(103181/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(103181/500000)⟩, ⟨areaIndex (1,3,7),true,(252301/1000000)⟩, ⟨areaIndex (5,7,8),true,(217879/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(103111/500000)⟩, ⟨areaIndex (2,3,7),true,(272453/1000000)⟩, ⟨areaIndex (1,7,9),true,(170827/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(36207/250000)⟩, ⟨areaIndex (0,4,7),true,(30863/125000)⟩, ⟨areaIndex (2,4,8),true,(149719/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(138897/1000000)⟩, ⟨areaIndex (2,4,7),true,(77869/500000)⟩, ⟨areaIndex (3,8,9),true,(76253/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 15,[37, 336, 349, 6, 31, 342, 330],⟨areaIndex (2,4,8),true,(151593/1000000)⟩⟩, .regular ⟨.polynomial 87,[5, 337, 62, 343, 350, 57, 53],⟨areaIndex (3,7,9),true,(57829/250000)⟩⟩,
   .regular ⟨.polynomial 88,[31, 363, 15, 7, 382, 0, 337],⟨areaIndex (5,7,9),true,(65453/500000)⟩⟩, .regular ⟨.polynomial 19,[347, 41, 30, 14, 39, 339, 67],⟨areaIndex (5,8,9),true,(18131/62500)⟩⟩,
   .regular ⟨.polynomial 20,[54, 79, 5],⟨areaIndex (0,1,3),true,(193641/250000)⟩⟩, .regular ⟨.polynomial 20,[340, 55, 6],⟨areaIndex (0,3,7),false,(234673/500000)⟩⟩,
   .regular ⟨.polynomial 21,[341, 375, 24],⟨areaIndex (0,1,8),false,(589861/1000000)⟩⟩, .regular ⟨.polynomial 76,[57, 14, 360],⟨areaIndex (0,1,4),true,(31171/62500)⟩⟩,
   .regular ⟨.polynomial 22,[58, 11, 59],⟨areaIndex (0,1,8),true,(15543/31250)⟩⟩, .regular ⟨.polynomial 61,[21, 16, 19],⟨areaIndex (0,2,4),true,(128751/250000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 371, 71],⟨areaIndex (0,2,9),true,(73613/200000)⟩⟩, .regular ⟨.polynomial 73,[380, 14, 349],⟨areaIndex (0,3,7),true,(196111/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(196111/500000)⟩, ⟨areaIndex (0,2,9),true,(73613/200000)⟩, ⟨areaIndex (0,2,4),true,(128751/250000)⟩,
   ⟨areaIndex (0,1,8),true,(15543/31250)⟩, ⟨areaIndex (0,1,4),true,(31171/62500)⟩, ⟨areaIndex (0,1,8),false,(589861/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(234673/500000)⟩, ⟨areaIndex (0,1,3),true,(193641/250000)⟩, ⟨areaIndex (5,8,9),true,(18131/62500)⟩,
   ⟨areaIndex (5,7,9),true,(65453/500000)⟩, ⟨areaIndex (3,7,9),true,(57829/250000)⟩, ⟨areaIndex (2,4,8),true,(151593/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 89,[13, 21, 36],⟨areaIndex (1,3,5),true,(24301/31250)⟩⟩, .regular ⟨.polynomial 25,[13, 12, 355],⟨areaIndex (2,3,4),true,(90191/200000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 361, 73],⟨areaIndex (2,4,5),true,(487673/1000000)⟩⟩, .regular ⟨.polynomial 27,[362, 76, 12],⟨areaIndex (2,5,9),true,(386609/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[358, 27, 352],⟨areaIndex (3,4,9),true,(169253/500000)⟩⟩, .regular ⟨.polynomial 75,[33, 355, 19],⟨areaIndex (3,5,7),true,(104701/250000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 29, 14],⟨areaIndex (3,5,9),true,(550527/1000000)⟩⟩, .support 29 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [44, 13] ⟨areaIndex (0,3,4),true,(5013/31250)⟩,
   .regular ⟨.polynomial 31,[56],⟨areaIndex (3,4,5),false,(46837/200000)⟩⟩, .regular ⟨.polynomial 32,[7],⟨areaIndex (2,4,5),false,(109809/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (2,3,4),false,(512327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, true⟩,[358, 24, 11, 73, 15, 3],⟨areaIndex (0,4,7),true,(251107/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(251107/1000000)⟩, ⟨areaIndex (2,3,4),false,(512327/1000000)⟩, ⟨areaIndex (2,4,5),false,(109809/200000)⟩,
   ⟨areaIndex (3,4,5),false,(46837/200000)⟩, ⟨areaIndex (0,3,4),true,(5013/31250)⟩, ⟨areaIndex (3,5,9),true,(550527/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(104701/250000)⟩, ⟨areaIndex (3,4,9),true,(169253/500000)⟩, ⟨areaIndex (2,5,9),true,(386609/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(487673/1000000)⟩, ⟨areaIndex (2,3,4),true,(90191/200000)⟩, ⟨areaIndex (1,3,5),true,(24301/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[359, 25, 12, 74, 13, 382, 373],⟨areaIndex (2,7,9),true,(171819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[360, 43, 394, 16, 38, 12],⟨areaIndex (3,5,8),true,(5669/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[19, 77, 29, 76, 63, 47, 26],⟨areaIndex (2,3,7),true,(7141/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[360, 0, 15, 39, 394, 12, 371],⟨areaIndex (4,5,7),true,(16571/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[22, 366, 31, 397, 65, 1],⟨areaIndex (2,3,8),true,(208343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,7, false⟩,[6, 371, 28, 0, 39, 54],⟨areaIndex (4,7,8),true,(57987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[322, 12, 377, 3, 412, 25, 410],⟨areaIndex (0,1,7),true,(40721/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 3, 378, 41, 21, 54],⟨areaIndex (0,2,7),true,(22831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[10, 4, 379, 42, 365, 12, 45],⟨areaIndex (0,3,7),false,(212609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 5, 380, 43, 19, 69],⟨areaIndex (2,3,7),true,(29361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[12, 6, 381, 44, 12],⟨areaIndex (2,4,7),false,(190909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[13, 7, 382, 45, 13],⟨areaIndex (2,5,7),false,(128171/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(128171/1000000)⟩, ⟨areaIndex (2,4,7),false,(190909/1000000)⟩, ⟨areaIndex (2,3,7),true,(29361/100000)⟩,
   ⟨areaIndex (0,3,7),false,(212609/500000)⟩, ⟨areaIndex (0,2,7),true,(22831/200000)⟩, ⟨areaIndex (0,1,7),true,(40721/250000)⟩,
   ⟨areaIndex (4,7,8),true,(57987/500000)⟩, ⟨areaIndex (2,3,8),true,(208343/1000000)⟩, ⟨areaIndex (4,5,7),true,(16571/62500)⟩,
   ⟨areaIndex (2,3,7),true,(7141/25000)⟩, ⟨areaIndex (3,5,8),true,(5669/50000)⟩, ⟨areaIndex (2,7,9),true,(171819/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 8, 383, 46, 13, 15],⟨areaIndex (3,4,7),false,(346651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 9, 384, 47, 329, 381],⟨areaIndex (3,5,7),false,(480343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 10, 385, 48, 387, 21, 19],⟨areaIndex (3,7,9),true,(264363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[17, 11, 386, 49, 17],⟨areaIndex (4,5,7),false,(300307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 10, 378, 382, 23, 1],⟨areaIndex (3,8,9),true,(80869/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[58, 377, 0, 383, 77, 26, 25],⟨areaIndex (2,5,8),true,(241377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[59, 378, 1, 384, 8, 52, 17],⟨areaIndex (2,7,8),true,(182409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[60, 379, 2, 385, 25, 15, 40],⟨areaIndex (5,7,8),true,(8849/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 382, 18, 80, 10],⟨areaIndex (2,3,8),true,(108787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[7, 1, 383, 19, 337, 9],⟨areaIndex (2,5,8),false,(13689/25000)⟩⟩,
   .regular ⟨.polynomial 0,[381, 15, 34],⟨areaIndex (1,3,7),false,(325373/1000000)⟩⟩, .regular ⟨.polynomial 90,[16, 23, 400],⟨areaIndex (0,1,4),true,(506991/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(506991/1000000)⟩, ⟨areaIndex (1,3,7),false,(325373/1000000)⟩, ⟨areaIndex (2,5,8),false,(13689/25000)⟩,
   ⟨areaIndex (2,3,8),true,(108787/500000)⟩, ⟨areaIndex (5,7,8),true,(8849/40000)⟩, ⟨areaIndex (2,7,8),true,(182409/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(241377/500000)⟩, ⟨areaIndex (3,8,9),true,(80869/500000)⟩, ⟨areaIndex (4,5,7),false,(300307/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(264363/1000000)⟩, ⟨areaIndex (3,5,7),false,(480343/1000000)⟩, ⟨areaIndex (3,4,7),false,(346651/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 91,[16, 36, 14],⟨areaIndex (0,2,3),true,(799987/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 52, 6],⟨areaIndex (0,2,8),true,(251393/500000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 419, 388],⟨areaIndex (0,7,8),false,(119609/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 50, 393],⟨areaIndex (2,3,4),true,(462167/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[7, 10, 26],⟨areaIndex (2,3,5),true,(203427/250000)⟩⟩, .regular ⟨.polynomial 45,[395, 391, 23],⟨areaIndex (3,4,7),true,(150987/500000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 392, 10],⟨areaIndex (3,5,7),true,(85521/200000)⟩⟩, .regular ⟨.polynomial 78,[437, 68, 435, 6, 390],⟨areaIndex (0,2,5),true,(99201/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[8, 44, 25, 36, 391],⟨areaIndex (0,4,7),true,(127761/500000)⟩⟩, .regular ⟨.polynomial 94,[1, 14, 7, 404, 11],⟨areaIndex (0,2,7),true,(59221/500000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 405, 5, 68, 36],⟨areaIndex (2,3,7),true,(154547/500000)⟩⟩, .regular ⟨.polynomial 95,[72, 5, 47, 403, 21],⟨areaIndex (0,3,4),true,(3269/20000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3269/20000)⟩, ⟨areaIndex (2,3,7),true,(154547/500000)⟩, ⟨areaIndex (0,2,7),true,(59221/500000)⟩,
   ⟨areaIndex (0,4,7),true,(127761/500000)⟩, ⟨areaIndex (0,2,5),true,(99201/1000000)⟩, ⟨areaIndex (3,5,7),true,(85521/200000)⟩,
   ⟨areaIndex (3,4,7),true,(150987/500000)⟩, ⟨areaIndex (2,3,5),true,(203427/250000)⟩, ⟨areaIndex (2,3,4),true,(462167/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(119609/500000)⟩, ⟨areaIndex (0,2,8),true,(251393/500000)⟩, ⟨areaIndex (0,2,3),true,(799987/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 96,[0, 398, 429, 6, 27],⟨areaIndex (3,4,8),true,(101793/1000000)⟩⟩, .regular ⟨.polynomial 97,[71, 0, 60, 7, 38],⟨areaIndex (4,7,8),true,(60147/500000)⟩⟩,
   .regular ⟨.polynomial 98,[4, 415, 5, 421, 27],⟨areaIndex (0,1,7),true,(182173/1000000)⟩⟩, .regular ⟨.polynomial 99,[0, 9, 51, 416, 16],⟨areaIndex (0,4,7),true,(281179/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[52, 411, 429, 5, 26],⟨areaIndex (0,2,7),true,(67891/500000)⟩⟩, .regular ⟨.polynomial 100,[0, 403, 53, 22, 14],⟨areaIndex (2,3,7),true,(70373/200000)⟩⟩,
   .regular ⟨.polynomial 101,[54, 4, 2, 404, 15],⟨areaIndex (3,4,7),true,(306547/1000000)⟩⟩, .regular ⟨.polynomial 102,[426, 0, 420, 1, 32],⟨areaIndex (1,3,7),true,(16037/50000)⟩⟩,
   .regular ⟨.polynomial 102,[21, 33, 427, 1, 421],⟨areaIndex (2,3,7),false,(180687/500000)⟩⟩, .regular ⟨.polynomial 103,[428, 14, 1, 416, 0],⟨areaIndex (1,5,7),true,(192587/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[423, 15, 0, 3, 30],⟨areaIndex (1,3,7),true,(32901/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(32901/100000)⟩, ⟨areaIndex (1,5,7),true,(192587/1000000)⟩, ⟨areaIndex (2,3,7),false,(180687/500000)⟩,
   ⟨areaIndex (1,3,7),true,(16037/50000)⟩, ⟨areaIndex (3,4,7),true,(306547/1000000)⟩, ⟨areaIndex (2,3,7),true,(70373/200000)⟩,
   ⟨areaIndex (0,2,7),true,(67891/500000)⟩, ⟨areaIndex (0,4,7),true,(281179/1000000)⟩, ⟨areaIndex (0,1,7),true,(182173/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(60147/500000)⟩, ⟨areaIndex (3,4,8),true,(101793/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 24)
    (index := areaIndex (1,3,7)) (low := (32901/100000))
    (high := (325373/1000000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmpmStage0
