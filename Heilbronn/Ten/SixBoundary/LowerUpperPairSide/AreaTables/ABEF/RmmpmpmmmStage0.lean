module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmmmStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164010139/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(413825327/500000000)⟩, ⟨areaIndex (1,4,9),false,(424061/500000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(424061/500000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩, ⟨areaIndex (0,3,4),false,(301453909111/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,9),false,(13025735846659/15700000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(75939/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (301453909111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (13025735846659/15700000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 1 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 2 1 3 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 8 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 0 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 8 0 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 5 0 2 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 2 3 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 1 2 3

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 8 9 0 2 3 4

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 8 9 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,3,4)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,4,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 7 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 3 0 2 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 7 0 2 3 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 1 3 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 7 0 1 3 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 8 0 1 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 9 0 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,1,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,4,5)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (3,4,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,4,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (3,4,9) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (2,5,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 7 2 4 8 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,5,7,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 4 0 3 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,3,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨3,4,7,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 8 9 1 2 3 4

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 58, 36],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 50, 36],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 51, 29],⟨areaIndex (0,2,8),false,(142657/200000)⟩⟩, .regular ⟨.polynomial 3,[9, 39, 35],⟨areaIndex (3,4,7),false,(331061/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 39, 22],⟨areaIndex (1,4,8),false,(331061/500000)⟩⟩, .regular ⟨.polynomial 5,[65, 38, 64, 43, 10],⟨areaIndex (0,1,4),true,(8619/50000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 40, 45, 44, 10],⟨areaIndex (1,2,3),true,(106693/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 37, 42, 39, 2],⟨areaIndex (1,3,7),true,(5527/50000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 0, 58, 1, 19],⟨areaIndex (2,3,7),true,(15117/125000)⟩⟩, .regular ⟨.polynomial 9,[69, 29, 60, 47, 14],⟨areaIndex (0,3,4),true,(130933/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 24, 59, 1, 9],⟨areaIndex (2,3,8),true,(10913/100000)⟩⟩, .regular ⟨.polynomial 11,[4, 28, 49, 37, 14],⟨areaIndex (1,3,9),true,(28487/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(28487/250000)⟩, ⟨areaIndex (2,3,8),true,(10913/100000)⟩, ⟨areaIndex (0,3,4),true,(130933/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(15117/125000)⟩, ⟨areaIndex (1,3,7),true,(5527/50000)⟩, ⟨areaIndex (1,2,3),true,(106693/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(8619/50000)⟩, ⟨areaIndex (1,4,8),false,(331061/500000)⟩, ⟨areaIndex (3,4,7),false,(331061/500000)⟩,
   ⟨areaIndex (0,2,8),false,(142657/200000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 26, 4, 30, 8],⟨areaIndex (1,3,8),true,(113003/1000000)⟩⟩, .regular ⟨.polynomial 13,[29, 74, 36, 73, 4, 72, 15],⟨areaIndex (0,1,7),true,(105381/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 75, 44, 70, 1, 67, 11],⟨areaIndex (1,3,7),true,(3667/31250)⟩⟩, .regular ⟨.polynomial 15,[53, 61, 35, 72, 48, 64, 20],⟨areaIndex (0,4,8),true,(1658/15625)⟩⟩,
   .regular ⟨.polynomial 16,[63, 4, 59, 53, 61, 1, 27],⟨areaIndex (5,7,9),true,(97733/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 47, 67, 57, 70, 4, 15],⟨areaIndex (2,3,7),true,(14543/100000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 41, 37, 72, 68, 43, 20],⟨areaIndex (0,4,7),true,(3003/25000)⟩⟩, .regular ⟨.polynomial 19,[1, 67, 69, 44, 72, 39, 28],⟨areaIndex (4,5,7),true,(6951/62500)⟩⟩,
   .regular ⟨.polynomial 20,[76, 32, 46, 4, 72, 38, 27],⟨areaIndex (2,4,8),true,(64381/500000)⟩⟩, .regular ⟨.polynomial 21,[82, 35, 14, 65, 77, 51, 32],⟨areaIndex (2,7,8),true,(18879/200000)⟩⟩,
   .regular ⟨.polynomial 22,[78, 34, 12, 43, 77, 35, 25],⟨areaIndex (0,8,9),true,(31011/250000)⟩⟩, .regular ⟨.polynomial 23,[43, 44, 48, 36, 51, 35, 26],⟨areaIndex (5,8,9),true,(59891/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(59891/500000)⟩, ⟨areaIndex (0,8,9),true,(31011/250000)⟩, ⟨areaIndex (2,7,8),true,(18879/200000)⟩,
   ⟨areaIndex (2,4,8),true,(64381/500000)⟩, ⟨areaIndex (4,5,7),true,(6951/62500)⟩, ⟨areaIndex (0,4,7),true,(3003/25000)⟩,
   ⟨areaIndex (2,3,7),true,(14543/100000)⟩, ⟨areaIndex (5,7,9),true,(97733/1000000)⟩, ⟨areaIndex (0,4,8),true,(1658/15625)⟩,
   ⟨areaIndex (1,3,7),true,(3667/31250)⟩, ⟨areaIndex (0,1,7),true,(105381/1000000)⟩, ⟨areaIndex (1,3,8),true,(113003/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[35, 32, 62],⟨areaIndex (0,1,4),false,(394693/500000)⟩⟩, .regular ⟨.polynomial 25,[36, 74, 12],⟨areaIndex (0,1,8),false,(168619/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 70, 56],⟨areaIndex (0,1,8),true,(291381/1000000)⟩⟩, .regular ⟨.polynomial 27,[80, 8, 51],⟨areaIndex (0,2,4),true,(7653/25000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 72, 6],⟨areaIndex (0,2,8),true,(56079/200000)⟩⟩, .regular ⟨.polynomial 29,[78, 6, 42],⟨areaIndex (0,3,9),true,(77511/250000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 9, 48],⟨areaIndex (2,3,4),true,(82723/250000)⟩⟩, .regular ⟨.polynomial 31,[55, 54, 11],⟨areaIndex (2,4,5),true,(4644/15625)⟩⟩,
   .regular ⟨.polynomial 32,[55, 54, 15],⟨areaIndex (2,5,9),true,(283733/1000000)⟩⟩, .regular ⟨.polynomial 33,[48, 46, 9],⟨areaIndex (3,5,9),true,(152891/500000)⟩⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(106693/1000000)⟩⟩, .regular ⟨.polynomial 35,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(106693/1000000)⟩, ⟨areaIndex (3,5,9),true,(152891/500000)⟩,
   ⟨areaIndex (2,5,9),true,(283733/1000000)⟩, ⟨areaIndex (2,4,5),true,(4644/15625)⟩, ⟨areaIndex (2,3,4),true,(82723/250000)⟩,
   ⟨areaIndex (0,3,9),true,(77511/250000)⟩, ⟨areaIndex (0,2,8),true,(56079/200000)⟩, ⟨areaIndex (0,2,4),true,(7653/25000)⟩,
   ⟨areaIndex (0,1,8),true,(291381/1000000)⟩, ⟨areaIndex (0,1,8),false,(168619/250000)⟩, ⟨areaIndex (0,1,4),false,(394693/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(167277/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,3,4),false,(10981/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[50, 26, 88, 12, 33, 45],⟨areaIndex (1,4,8),false,(313783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[51, 27, 89, 13, 94, 5, 4],⟨areaIndex (2,5,8),false,(671587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[52, 28, 90, 14, 93, 80, 67],⟨areaIndex (2,8,9),true,(116871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 72, 86, 28, 98, 35, 31],⟨areaIndex (2,3,7),true,(94027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[17, 73, 87, 29, 95, 82, 1],⟨areaIndex (2,7,9),true,(15297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[54, 73, 87, 30, 28, 75, 56],⟨areaIndex (4,7,8),true,(115319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[54, 2, 95, 98, 54],⟨areaIndex (0,3,7),false,(618231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[55, 3, 96, 99, 94, 14, 66],⟨areaIndex (4,5,7),true,(156357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[56, 36, 96, 18, 95, 15, 67],⟨areaIndex (4,5,8),true,(114119/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(114119/1000000)⟩, ⟨areaIndex (4,5,7),true,(156357/1000000)⟩, ⟨areaIndex (0,3,7),false,(618231/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(115319/1000000)⟩, ⟨areaIndex (2,7,9),true,(15297/125000)⟩, ⟨areaIndex (2,3,7),true,(94027/500000)⟩,
   ⟨areaIndex (2,8,9),true,(116871/1000000)⟩, ⟨areaIndex (2,5,8),false,(671587/1000000)⟩, ⟨areaIndex (1,4,8),false,(313783/500000)⟩,
   ⟨areaIndex (2,3,4),false,(10981/15625)⟩, ⟨areaIndex (2,4,5),false,(167277/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[2, 62, 92, 97, 108, 33],⟨areaIndex (1,3,8),true,(122049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[3, 63, 93, 98, 105, 6],⟨areaIndex (2,3,8),true,(66343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[10, 5, 80, 82, 88, 1],⟨areaIndex (1,3,7),true,(120931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 67, 74, 8, 112, 111, 110],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[16, 68, 75, 9, 61, 103],⟨areaIndex (0,3,7),false,(601339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[17, 69, 76, 10, 14, 16],⟨areaIndex (3,4,7),false,(68557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[18, 70, 77, 11, 18],⟨areaIndex (3,5,7),false,(312973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 8, 78, 79, 81, 72, 21],⟨areaIndex (3,7,9),true,(148427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 11, 70, 74, 94, 5],⟨areaIndex (1,3,8),true,(27637/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[58, 69, 70, 75, 113, 29, 109],⟨areaIndex (0,2,8),true,(169123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[59, 70, 71, 76, 108, 39, 101],⟨areaIndex (0,7,8),true,(121559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[60, 71, 72, 77, 16, 83, 15],⟨areaIndex (2,7,8),true,(54837/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(54837/500000)⟩, ⟨areaIndex (0,7,8),true,(121559/1000000)⟩, ⟨areaIndex (0,2,8),true,(169123/500000)⟩,
   ⟨areaIndex (1,3,8),true,(27637/200000)⟩, ⟨areaIndex (3,7,9),true,(148427/1000000)⟩, ⟨areaIndex (3,5,7),false,(312973/500000)⟩,
   ⟨areaIndex (3,4,7),false,(68557/125000)⟩, ⟨areaIndex (0,3,7),false,(601339/1000000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (1,3,7),true,(120931/1000000)⟩, ⟨areaIndex (2,3,8),true,(66343/500000)⟩, ⟨areaIndex (1,3,8),true,(122049/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[61, 72, 73, 78, 76, 13, 43],⟨areaIndex (5,7,8),true,(129879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 0, 75, 76, 87, 28, 17],⟨areaIndex (2,8,9),true,(62851/500000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 76],⟨areaIndex (0,2,3),true,(177381/250000)⟩⟩, .regular ⟨.polynomial 38,[3, 77],⟨areaIndex (2,3,5),true,(177381/250000)⟩⟩,
   .regular ⟨.polynomial 1,[75, 113, 7],⟨areaIndex (0,1,8),false,(324647/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 6, 95],⟨areaIndex (0,1,8),true,(369183/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[119, 109, 22],⟨areaIndex (0,2,9),true,(38547/125000)⟩⟩, .regular ⟨.polynomial 41,[116, 8, 81],⟨areaIndex (0,3,7),true,(307559/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[100, 98, 23],⟨areaIndex (1,4,8),true,(301319/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 48, 87],⟨areaIndex (2,3,4),true,(22153/62500)⟩⟩,
   .regular ⟨.polynomial 44,[94, 93, 23],⟨areaIndex (2,4,5),true,(342357/1000000)⟩⟩, .regular ⟨.polynomial 45,[86, 85, 10],⟨areaIndex (3,5,7),true,(315879/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(315879/1000000)⟩, ⟨areaIndex (2,4,5),true,(342357/1000000)⟩, ⟨areaIndex (2,3,4),true,(22153/62500)⟩,
   ⟨areaIndex (1,4,8),true,(301319/1000000)⟩, ⟨areaIndex (0,3,7),true,(307559/1000000)⟩, ⟨areaIndex (0,2,9),true,(38547/125000)⟩,
   ⟨areaIndex (0,1,8),true,(369183/1000000)⟩, ⟨areaIndex (0,1,8),false,(324647/500000)⟩, ⟨areaIndex (2,3,5),true,(177381/250000)⟩,
   ⟨areaIndex (0,2,3),true,(177381/250000)⟩, ⟨areaIndex (2,8,9),true,(62851/500000)⟩, ⟨areaIndex (5,7,8),true,(129879/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[132, 120, 131, 62, 47],⟨areaIndex (0,3,5),true,(97187/1000000)⟩⟩, .regular ⟨.polynomial 47,[133, 103, 21, 16, 8],⟨areaIndex (1,3,7),true,(13231/100000)⟩⟩,
   .regular ⟨.polynomial 6,[116, 62, 113, 112, 78],⟨areaIndex (1,2,3),true,(7099/62500)⟩⟩, .regular ⟨.polynomial 9,[135, 95, 2, 113, 80],⟨areaIndex (0,3,4),true,(3347/25000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 19, 125, 114, 87],⟨areaIndex (3,4,8),true,(47157/500000)⟩⟩, .regular ⟨.polynomial 10,[14, 91, 126, 34, 24],⟨areaIndex (2,3,8),true,(69407/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 95, 116, 104, 39],⟨areaIndex (1,3,9),true,(136929/1000000)⟩⟩, .regular ⟨.polynomial 12,[117, 93, 5, 2, 25],⟨areaIndex (1,3,8),true,(140431/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[134, 100, 128, 16, 42],⟨areaIndex (0,3,5),true,(111543/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 128, 101, 134, 10, 13, 45],⟨areaIndex (0,4,7),true,(16197/100000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 142, 130, 7, 136, 120, 87],⟨areaIndex (0,2,4),true,(317181/1000000)⟩⟩, .regular ⟨.polynomial 52,[109, 31, 53, 124, 16, 9, 92],⟨areaIndex (1,7,9),true,(5839/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(5839/62500)⟩, ⟨areaIndex (0,2,4),true,(317181/1000000)⟩, ⟨areaIndex (0,4,7),true,(16197/100000)⟩,
   ⟨areaIndex (0,3,5),true,(111543/1000000)⟩, ⟨areaIndex (1,3,8),true,(140431/1000000)⟩, ⟨areaIndex (1,3,9),true,(136929/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(69407/500000)⟩, ⟨areaIndex (3,4,8),true,(47157/500000)⟩, ⟨areaIndex (0,3,4),true,(3347/25000)⟩,
   ⟨areaIndex (1,2,3),true,(7099/62500)⟩, ⟨areaIndex (1,3,7),true,(13231/100000)⟩, ⟨areaIndex (0,3,5),true,(97187/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[98, 49, 114, 20, 4, 107, 43],⟨areaIndex (1,3,7),true,(66237/500000)⟩⟩, .regular ⟨.polynomial 54,[145, 108, 4, 126, 144, 42, 90],⟨areaIndex (0,2,7),true,(2929/31250)⟩⟩,
   .regular ⟨.polynomial 55,[146, 38, 5, 17, 145, 9, 91],⟨areaIndex (0,4,8),true,(123321/1000000)⟩⟩, .regular ⟨.polynomial 20,[24, 99, 113, 0, 20, 10, 94],⟨areaIndex (2,4,8),true,(136693/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 131, 7, 44, 142, 32, 97],⟨areaIndex (5,7,9),true,(3247/31250)⟩⟩, .regular ⟨.polynomial 22,[26, 101, 13, 27, 6, 102, 50],⟨areaIndex (0,8,9),true,(15981/100000)⟩⟩,
   .regular ⟨.polynomial 23,[110, 28, 19, 103, 26, 102, 51],⟨areaIndex (5,8,9),true,(15583/100000)⟩⟩, .regular ⟨.polynomial 57,[102, 39, 6],⟨areaIndex (0,3,7),false,(593381/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[103, 141, 12],⟨areaIndex (0,1,8),false,(80881/125000)⟩⟩, .regular ⟨.polynomial 27,[7, 11, 117],⟨areaIndex (0,2,4),true,(174349/500000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 137, 50],⟨areaIndex (0,2,9),true,(19319/62500)⟩⟩, .regular ⟨.polynomial 29,[144, 5, 108],⟨areaIndex (0,3,9),true,(34581/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(34581/100000)⟩, ⟨areaIndex (0,2,9),true,(19319/62500)⟩, ⟨areaIndex (0,2,4),true,(174349/500000)⟩,
   ⟨areaIndex (0,1,8),false,(80881/125000)⟩, ⟨areaIndex (0,3,7),false,(593381/1000000)⟩, ⟨areaIndex (5,8,9),true,(15583/100000)⟩,
   ⟨areaIndex (0,8,9),true,(15981/100000)⟩, ⟨areaIndex (5,7,9),true,(3247/31250)⟩, ⟨areaIndex (2,4,8),true,(136693/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(123321/1000000)⟩, ⟨areaIndex (0,2,7),true,(2929/31250)⟩, ⟨areaIndex (1,3,7),true,(66237/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[134, 101, 59],⟨areaIndex (1,4,5),false,(149469/250000)⟩⟩, .regular ⟨.polynomial 30,[19, 9, 20],⟨areaIndex (2,3,4),true,(369821/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[121, 54, 9],⟨areaIndex (2,5,9),true,(3991/12500)⟩⟩, .regular ⟨.polynomial 60,[22, 113, 54],⟨areaIndex (3,4,7),true,(302633/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 113, 112],⟨areaIndex (3,4,9),true,(140157/500000)⟩⟩, .regular ⟨.polynomial 33,[116, 114, 10],⟨areaIndex (3,5,9),true,(34183/100000)⟩⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(7099/62500)⟩⟩, .regular ⟨.polynomial 35,[39],⟨areaIndex (3,4,5),false,(72619/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(630179/1000000)⟩⟩, .regular ⟨.polynomial 36,[34],⟨areaIndex (2,3,4),false,(657643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[117, 26, 155, 40, 160, 3, 70],⟨areaIndex (2,5,8),false,(159927/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[118, 27, 156, 41, 12, 146, 133],⟨areaIndex (2,8,9),true,(127467/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(127467/1000000)⟩, ⟨areaIndex (2,5,8),false,(159927/250000)⟩, ⟨areaIndex (2,3,4),false,(657643/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(630179/1000000)⟩, ⟨areaIndex (3,4,5),false,(72619/250000)⟩, ⟨areaIndex (1,2,5),true,(7099/62500)⟩,
   ⟨areaIndex (3,5,9),true,(34183/100000)⟩, ⟨areaIndex (3,4,9),true,(140157/500000)⟩, ⟨areaIndex (3,4,7),true,(302633/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3991/12500)⟩, ⟨areaIndex (2,3,4),true,(369821/1000000)⟩, ⟨areaIndex (1,4,5),false,(149469/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[119, 28, 157, 42, 32, 146],⟨areaIndex (3,4,8),true,(1479/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,3, false⟩,[16, 139, 50, 57, 169, 29],⟨areaIndex (1,3,7),true,(66653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[17, 140, 51, 58, 47, 35, 32],⟨areaIndex (2,3,7),true,(205267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[18, 141, 52, 59, 16, 150, 3],⟨areaIndex (2,7,9),true,(132297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[122, 28, 155, 60, 25, 43, 124],⟨areaIndex (4,7,8),true,(23953/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[122, 2, 45, 27, 161, 42, 133],⟨areaIndex (4,5,7),true,(178281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[123, 36, 163, 56, 162, 43, 134],⟨areaIndex (4,5,8),true,(118787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[23, 129, 56, 164, 52, 4],⟨areaIndex (2,3,8),true,(71687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[122, 16, 148, 6, 175, 35, 164],⟨areaIndex (0,5,7),true,(95033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[81, 45, 140, 6, 54, 171],⟨areaIndex (0,2,7),true,(46899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[82, 46, 141, 7, 127, 37],⟨areaIndex (0,3,7),false,(578311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[83, 47, 142, 8, 83],⟨areaIndex (3,5,7),false,(608733/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(608733/1000000)⟩, ⟨areaIndex (0,3,7),false,(578311/1000000)⟩, ⟨areaIndex (0,2,7),true,(46899/500000)⟩,
   ⟨areaIndex (0,5,7),true,(95033/1000000)⟩, ⟨areaIndex (2,3,8),true,(71687/500000)⟩, ⟨areaIndex (4,5,8),true,(118787/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(178281/1000000)⟩, ⟨areaIndex (4,7,8),true,(23953/200000)⟩, ⟨areaIndex (2,7,9),true,(132297/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(205267/1000000)⟩, ⟨areaIndex (1,3,7),true,(66653/500000)⟩, ⟨areaIndex (3,4,8),true,(1479/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 6, 143, 144, 14, 16],⟨areaIndex (3,4,7),false,(101281/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 7, 144, 145, 147, 20, 19],⟨areaIndex (3,7,9),true,(39341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 9, 136, 13, 160, 12],⟨areaIndex (1,3,8),true,(9523/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[124, 135, 136, 14, 60, 29, 28],⟨areaIndex (0,2,8),true,(92017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[125, 136, 137, 15, 13, 148, 12],⟨areaIndex (2,7,8),true,(28351/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[126, 137, 138, 16, 53, 11, 36],⟨areaIndex (5,7,8),true,(35569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 0, 140, 141, 152, 27, 14],⟨areaIndex (2,8,9),true,(133573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[127, 36, 140, 142, 59, 10, 170],⟨areaIndex (0,7,8),true,(67001/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 142],⟨areaIndex (0,2,3),true,(356627/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 143],⟨areaIndex (2,3,5),true,(356627/500000)⟩⟩,
   .regular ⟨.polynomial 1,[141, 179, 7],⟨areaIndex (0,1,8),false,(635111/1000000)⟩⟩, .regular ⟨.polynomial 39,[79, 3, 161],⟨areaIndex (0,1,8),true,(190813/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(190813/500000)⟩, ⟨areaIndex (0,1,8),false,(635111/1000000)⟩, ⟨areaIndex (2,3,5),true,(356627/500000)⟩,
   ⟨areaIndex (0,2,3),true,(356627/500000)⟩, ⟨areaIndex (0,7,8),true,(67001/500000)⟩, ⟨areaIndex (2,8,9),true,(133573/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(35569/250000)⟩, ⟨areaIndex (2,7,8),true,(28351/250000)⟩, ⟨areaIndex (0,2,8),true,(92017/250000)⟩,
   ⟨areaIndex (1,3,8),true,(9523/62500)⟩, ⟨areaIndex (3,7,9),true,(39341/250000)⟩, ⟨areaIndex (3,4,7),false,(101281/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[14, 175, 20],⟨areaIndex (0,2,9),true,(63819/200000)⟩⟩, .regular ⟨.polynomial 41,[182, 5, 147],⟨areaIndex (0,3,7),true,(160001/500000)⟩⟩,
   .regular ⟨.polynomial 42,[166, 164, 21],⟨areaIndex (1,4,8),true,(61153/200000)⟩⟩, .regular ⟨.polynomial 43,[19, 47, 26],⟨areaIndex (2,3,4),true,(374723/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[160, 159, 22],⟨areaIndex (2,4,5),true,(364281/1000000)⟩⟩, .regular ⟨.polynomial 62,[28, 150, 149],⟨areaIndex (3,4,9),true,(17541/62500)⟩⟩,
   .regular ⟨.polynomial 45,[153, 152, 12],⟨areaIndex (3,5,7),true,(82069/250000)⟩⟩, .regular ⟨.polynomial 47,[199, 169, 87, 16, 8],⟨areaIndex (1,3,7),true,(69359/500000)⟩⟩,
   .regular ⟨.polynomial 6,[182, 61, 179, 178, 144],⟨areaIndex (1,2,3),true,(15143/125000)⟩⟩, .regular ⟨.polynomial 63,[12, 164, 195, 30, 105],⟨areaIndex (0,2,7),true,(94181/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[202, 162, 61, 180, 147],⟨areaIndex (0,3,4),true,(71993/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 20, 192, 181, 154],⟨areaIndex (3,4,8),true,(4911/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4911/50000)⟩, ⟨areaIndex (0,3,4),true,(71993/500000)⟩, ⟨areaIndex (0,2,7),true,(94181/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15143/125000)⟩, ⟨areaIndex (1,3,7),true,(69359/500000)⟩, ⟨areaIndex (3,5,7),true,(82069/250000)⟩,
   ⟨areaIndex (3,4,9),true,(17541/62500)⟩, ⟨areaIndex (2,4,5),true,(364281/1000000)⟩, ⟨areaIndex (2,3,4),true,(374723/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(61153/200000)⟩, ⟨areaIndex (0,3,7),true,(160001/500000)⟩, ⟨areaIndex (0,2,9),true,(63819/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[15, 158, 193, 33, 25],⟨areaIndex (2,3,8),true,(14771/100000)⟩⟩, .regular ⟨.polynomial 11,[4, 7, 183, 171, 39],⟨areaIndex (1,3,9),true,(1873/12500)⟩⟩,
   .regular ⟨.polynomial 12,[184, 160, 6, 2, 25],⟨areaIndex (1,3,8),true,(38589/250000)⟩⟩, .regular ⟨.polynomial 64,[206, 167, 195, 184, 50],⟨areaIndex (0,3,5),true,(61209/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 31, 168, 6, 11, 14, 112],⟨areaIndex (0,4,7),true,(88721/500000)⟩⟩, .regular ⟨.polynomial 52,[175, 97, 53, 190, 16, 9, 158],⟨areaIndex (1,7,9),true,(50487/500000)⟩⟩,
   .regular ⟨.polynomial 53,[164, 47, 180, 20, 3, 173, 43],⟨areaIndex (1,3,7),true,(35661/250000)⟩⟩, .regular ⟨.polynomial 54,[211, 174, 3, 192, 210, 40, 156],⟨areaIndex (0,2,7),true,(48189/500000)⟩⟩,
   .regular ⟨.polynomial 55,[212, 37, 4, 17, 211, 8, 157],⟨areaIndex (0,4,8),true,(32713/250000)⟩⟩, .regular ⟨.polynomial 20,[24, 165, 179, 0, 20, 9, 160],⟨areaIndex (2,4,8),true,(140933/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 197, 6, 42, 208, 32, 163],⟨areaIndex (5,7,9),true,(27011/250000)⟩⟩, .regular ⟨.polynomial 23,[175, 28, 18, 168, 25, 167, 49],⟨areaIndex (5,8,9),true,(171267/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(171267/1000000)⟩, ⟨areaIndex (5,7,9),true,(27011/250000)⟩, ⟨areaIndex (2,4,8),true,(140933/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(32713/250000)⟩, ⟨areaIndex (0,2,7),true,(48189/500000)⟩, ⟨areaIndex (1,3,7),true,(35661/250000)⟩,
   ⟨areaIndex (1,7,9),true,(50487/500000)⟩, ⟨areaIndex (0,4,7),true,(88721/500000)⟩, ⟨areaIndex (0,3,5),true,(61209/500000)⟩,
   ⟨areaIndex (1,3,8),true,(38589/250000)⟩, ⟨areaIndex (1,3,9),true,(1873/12500)⟩, ⟨areaIndex (2,3,8),true,(14771/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[167, 205, 9],⟨areaIndex (0,1,8),false,(633123/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 8, 181],⟨areaIndex (0,2,4),true,(18341/50000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 201, 46],⟨areaIndex (0,2,9),true,(12867/40000)⟩⟩, .regular ⟨.polynomial 59,[197, 164, 55],⟨areaIndex (1,4,5),false,(36397/62500)⟩⟩,
   .regular ⟨.polynomial 30,[15, 6, 16],⟨areaIndex (2,3,4),true,(386863/1000000)⟩⟩, .regular ⟨.polynomial 32,[184, 49, 6],⟨areaIndex (2,5,9),true,(333341/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 176, 49],⟨areaIndex (3,4,7),true,(62197/200000)⟩⟩, .regular ⟨.polynomial 61,[19, 176, 175],⟨areaIndex (3,4,9),true,(14211/50000)⟩⟩,
   .regular ⟨.polynomial 33,[179, 177, 8],⟨areaIndex (3,5,9),true,(357267/1000000)⟩⟩, .regular ⟨.polynomial 34,[24],⟨areaIndex (1,2,5),true,(15143/125000)⟩⟩,
   .regular ⟨.polynomial 35,[36],⟨areaIndex (3,4,5),false,(143373/500000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(613137/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(613137/1000000)⟩, ⟨areaIndex (3,4,5),false,(143373/500000)⟩, ⟨areaIndex (1,2,5),true,(15143/125000)⟩,
   ⟨areaIndex (3,5,9),true,(357267/1000000)⟩, ⟨areaIndex (3,4,9),true,(14211/50000)⟩, ⟨areaIndex (3,4,7),true,(62197/200000)⟩,
   ⟨areaIndex (2,5,9),true,(333341/1000000)⟩, ⟨areaIndex (2,3,4),true,(386863/1000000)⟩, ⟨areaIndex (1,4,5),false,(36397/62500)⟩,
   ⟨areaIndex (0,2,9),true,(12867/40000)⟩, ⟨areaIndex (0,2,4),true,(18341/50000)⟩, ⟨areaIndex (0,1,8),false,(633123/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[31],⟨areaIndex (2,3,4),false,(635719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[180, 22, 218, 37, 223, 3, 133],⟨areaIndex (2,5,8),false,(311547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[181, 23, 219, 38, 27, 208],⟨areaIndex (3,4,8),true,(19709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[182, 24, 220, 39, 23, 208],⟨areaIndex (3,5,8),true,(23691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[15, 202, 44, 120, 43, 31, 27],⟨areaIndex (2,3,7),true,(214607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[16, 203, 45, 121, 14, 212, 46],⟨areaIndex (2,7,9),true,(136499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[184, 24, 217, 122, 21, 39, 186],⟨areaIndex (4,7,8),true,(7591/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[184, 2, 41, 23, 223, 38, 195],⟨areaIndex (4,5,7),true,(47383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[185, 31, 225, 52, 224, 39, 196],⟨areaIndex (4,5,8),true,(60527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[58, 191, 49, 226, 48, 4],⟨areaIndex (2,3,8),true,(37303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[59, 192, 50, 227, 20, 9, 202],⟨areaIndex (2,4,8),false,(35731/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[185, 16, 211, 28, 238, 31, 227],⟨areaIndex (0,5,7),true,(3849/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(3849/40000)⟩, ⟨areaIndex (2,4,8),false,(35731/100000)⟩, ⟨areaIndex (2,3,8),true,(37303/250000)⟩,
   ⟨areaIndex (4,5,8),true,(60527/500000)⟩, ⟨areaIndex (4,5,7),true,(47383/250000)⟩, ⟨areaIndex (4,7,8),true,(7591/62500)⟩,
   ⟨areaIndex (2,7,9),true,(136499/1000000)⟩, ⟨areaIndex (2,3,7),true,(214607/1000000)⟩, ⟨areaIndex (3,5,8),true,(23691/250000)⟩,
   ⟨areaIndex (3,4,8),true,(19709/200000)⟩, ⟨areaIndex (2,5,8),false,(311547/500000)⟩, ⟨areaIndex (2,3,4),false,(635719/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[144, 41, 203, 7, 189, 32],⟨areaIndex (0,3,7),false,(565329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[145, 42, 204, 8, 145],⟨areaIndex (3,5,7),false,(599393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 6, 205, 206, 13, 15],⟨areaIndex (3,4,7),false,(243181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 7, 206, 207, 209, 19, 18],⟨areaIndex (3,7,9),true,(162087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 9, 198, 13, 222, 33],⟨areaIndex (1,3,8),true,(32321/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[186, 197, 198, 14, 56, 27, 26],⟨areaIndex (0,2,8),true,(190099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[187, 198, 199, 15, 13, 210, 12],⟨areaIndex (2,7,8),true,(7217/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[188, 199, 200, 16, 48, 11, 32],⟨areaIndex (5,7,8),true,(37119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 0, 202, 16, 214, 26, 14],⟨areaIndex (2,8,9),true,(137167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[189, 33, 202, 17, 55, 9, 232],⟨areaIndex (0,7,8),true,(70387/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 204],⟨areaIndex (0,2,3),true,(357661/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 205],⟨areaIndex (2,3,5),true,(357661/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(357661/500000)⟩, ⟨areaIndex (0,2,3),true,(357661/500000)⟩, ⟨areaIndex (0,7,8),true,(70387/500000)⟩,
   ⟨areaIndex (2,8,9),true,(137167/1000000)⟩, ⟨areaIndex (5,7,8),true,(37119/250000)⟩, ⟨areaIndex (2,7,8),true,(7217/62500)⟩,
   ⟨areaIndex (0,2,8),true,(190099/500000)⟩, ⟨areaIndex (1,3,8),true,(32321/200000)⟩, ⟨areaIndex (3,7,9),true,(162087/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(243181/500000)⟩, ⟨areaIndex (3,5,7),false,(599393/1000000)⟩, ⟨areaIndex (0,3,7),false,(565329/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 1,[203, 241, 7],⟨areaIndex (0,1,8),false,(312937/500000)⟩⟩, .regular ⟨.polynomial 39,[141, 3, 223],⟨areaIndex (0,1,8),true,(194199/500000)⟩⟩,
   .regular ⟨.polynomial 40,[42, 237, 20],⟨areaIndex (0,2,9),true,(325877/1000000)⟩⟩, .regular ⟨.polynomial 41,[244, 5, 209],⟨areaIndex (0,3,7),true,(163387/500000)⟩⟩,
   .regular ⟨.polynomial 42,[228, 226, 21],⟨areaIndex (1,4,8),true,(4804/15625)⟩⟩, .regular ⟨.polynomial 43,[19, 43, 26],⟨areaIndex (2,3,4),true,(38869/100000)⟩⟩,
   .regular ⟨.polynomial 44,[222, 221, 22],⟨areaIndex (2,4,5),true,(93883/250000)⟩⟩, .regular ⟨.polynomial 65,[222, 25, 44],⟨areaIndex (2,5,9),true,(337543/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 213, 212],⟨areaIndex (3,4,9),true,(56909/200000)⟩⟩, .regular ⟨.polynomial 47,[261, 231, 149, 16, 8],⟨areaIndex (1,3,7),true,(143047/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[244, 56, 241, 240, 206],⟨areaIndex (1,2,3),true,(125391/1000000)⟩⟩, .regular ⟨.polynomial 66,[5, 3, 229, 4, 167],⟨areaIndex (2,4,9),true,(183157/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(183157/1000000)⟩, ⟨areaIndex (1,2,3),true,(125391/1000000)⟩, ⟨areaIndex (1,3,7),true,(143047/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(56909/200000)⟩, ⟨areaIndex (2,5,9),true,(337543/1000000)⟩, ⟨areaIndex (2,4,5),true,(93883/250000)⟩,
   ⟨areaIndex (2,3,4),true,(38869/100000)⟩, ⟨areaIndex (1,4,8),true,(4804/15625)⟩, ⟨areaIndex (0,3,7),true,(163387/500000)⟩,
   ⟨areaIndex (0,2,9),true,(325877/1000000)⟩, ⟨areaIndex (0,1,8),true,(194199/500000)⟩, ⟨areaIndex (0,1,8),false,(312937/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[264, 224, 56, 242, 209],⟨areaIndex (0,3,4),true,(151641/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 20, 254, 243, 216],⟨areaIndex (3,4,8),true,(20227/200000)⟩⟩,
   .regular ⟨.polynomial 67,[58, 21, 255, 243, 217],⟨areaIndex (3,5,8),true,(23943/250000)⟩⟩, .regular ⟨.polynomial 68,[214, 38, 2, 233, 16],⟨areaIndex (3,4,9),false,(672951/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 222, 257, 35, 27],⟨areaIndex (2,3,8),true,(76489/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 8, 247, 235, 40],⟨areaIndex (1,3,9),true,(3153/20000)⟩⟩,
   .regular ⟨.polynomial 12,[248, 224, 8, 4, 27],⟨areaIndex (1,3,8),true,(162449/1000000)⟩⟩, .regular ⟨.polynomial 64,[270, 231, 259, 248, 51],⟨areaIndex (0,3,5),true,(125681/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 32, 232, 60, 13, 16, 176],⟨areaIndex (0,4,7),true,(37283/200000)⟩⟩, .regular ⟨.polynomial 69,[225, 254, 24, 245, 9, 243, 34],⟨areaIndex (1,7,9),true,(107579/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[228, 48, 244, 22, 3, 237, 44],⟨areaIndex (1,3,7),true,(149093/1000000)⟩⟩, .regular ⟨.polynomial 54,[275, 238, 3, 256, 274, 42, 220],⟨areaIndex (0,2,7),true,(48783/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(48783/500000)⟩, ⟨areaIndex (1,3,7),true,(149093/1000000)⟩, ⟨areaIndex (1,7,9),true,(107579/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(37283/200000)⟩, ⟨areaIndex (0,3,5),true,(125681/1000000)⟩, ⟨areaIndex (1,3,8),true,(162449/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3153/20000)⟩, ⟨areaIndex (2,3,8),true,(76489/500000)⟩, ⟨areaIndex (3,4,9),false,(672951/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23943/250000)⟩, ⟨areaIndex (3,4,8),true,(20227/200000)⟩, ⟨areaIndex (0,3,4),true,(151641/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[276, 39, 4, 19, 275, 10, 221],⟨areaIndex (0,4,8),true,(2679/20000)⟩⟩, .regular ⟨.polynomial 20,[26, 229, 243, 0, 22, 11, 224],⟨areaIndex (2,4,8),true,(143623/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 261, 6, 44, 272, 34, 227],⟨areaIndex (5,7,9),true,(54907/500000)⟩⟩, .regular ⟨.polynomial 23,[239, 30, 20, 232, 27, 231, 50],⟨areaIndex (5,8,9),true,(2807/15625)⟩⟩,
   .regular ⟨.polynomial 25,[231, 269, 9],⟨areaIndex (0,1,8),false,(62503/100000)⟩⟩, .regular ⟨.polynomial 27,[5, 8, 245],⟨areaIndex (0,2,4),true,(376981/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 265, 48],⟨areaIndex (0,2,9),true,(65413/200000)⟩⟩, .regular ⟨.polynomial 59,[261, 228, 56],⟨areaIndex (1,4,5),false,(289311/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 6, 18],⟨areaIndex (2,3,4),true,(49717/125000)⟩⟩, .regular ⟨.polynomial 60,[19, 239, 50],⟨areaIndex (3,4,7),true,(315591/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 239, 238],⟨areaIndex (3,4,9),true,(57427/200000)⟩⟩, .regular ⟨.polynomial 70,[20, 241, 39],⟨areaIndex (3,5,7),true,(10539/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(10539/31250)⟩, ⟨areaIndex (3,4,9),true,(57427/200000)⟩, ⟨areaIndex (3,4,7),true,(315591/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(49717/125000)⟩, ⟨areaIndex (1,4,5),false,(289311/500000)⟩, ⟨areaIndex (0,2,9),true,(65413/200000)⟩,
   ⟨areaIndex (0,2,4),true,(376981/1000000)⟩, ⟨areaIndex (0,1,8),false,(62503/100000)⟩, ⟨areaIndex (5,8,9),true,(2807/15625)⟩,
   ⟨areaIndex (5,7,9),true,(54907/500000)⟩, ⟨areaIndex (2,4,8),true,(143623/1000000)⟩, ⟨areaIndex (0,4,8),true,(2679/20000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[21, 241, 8],⟨areaIndex (3,5,9),true,(18421/50000)⟩⟩, .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(125391/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[38],⟨areaIndex (3,4,5),false,(142339/500000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(75283/125000)⟩⟩,
   .regular ⟨.polynomial 36,[33],⟨areaIndex (2,3,4),false,(156117/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[244, 22, 282, 39, 287, 3, 197],⟨areaIndex (2,5,8),false,(306727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[245, 23, 283, 40, 29, 272],⟨areaIndex (3,4,8),true,(101281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[246, 24, 284, 41, 23, 272],⟨areaIndex (3,5,8),true,(96491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[15, 266, 46, 184, 45, 33, 27],⟨areaIndex (2,3,7),true,(219993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[16, 267, 47, 185, 14, 276, 48],⟨areaIndex (2,7,9),true,(138753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[248, 24, 281, 186, 21, 41, 250],⟨areaIndex (4,7,8),true,(30587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[248, 2, 43, 23, 287, 40, 259],⟨areaIndex (4,5,7),true,(12229/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(12229/62500)⟩, ⟨areaIndex (4,7,8),true,(30587/250000)⟩, ⟨areaIndex (2,7,9),true,(138753/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(219993/1000000)⟩, ⟨areaIndex (3,5,8),true,(96491/1000000)⟩, ⟨areaIndex (3,4,8),true,(101281/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(306727/500000)⟩, ⟨areaIndex (2,3,4),false,(156117/250000)⟩, ⟨areaIndex (2,4,5),false,(75283/125000)⟩,
   ⟨areaIndex (3,4,5),false,(142339/500000)⟩, ⟨areaIndex (1,2,5),true,(125391/1000000)⟩, ⟨areaIndex (3,5,9),true,(18421/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[249, 31, 289, 54, 288, 41, 260],⟨areaIndex (4,5,8),true,(61109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[60, 255, 51, 290, 50, 4],⟨areaIndex (2,3,8),true,(19233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[61, 256, 52, 291, 20, 9, 266],⟨areaIndex (2,4,8),false,(5339/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[62, 257, 53, 292, 20, 269, 5],⟨areaIndex (2,8,9),true,(139031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[250, 18, 276, 29, 303, 32, 292],⟨areaIndex (0,5,7),true,(96583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[209, 17, 268, 8, 254, 33],⟨areaIndex (0,3,7),false,(55847/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 6, 269, 270, 13, 15],⟨areaIndex (3,4,7),false,(47557/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 7, 270, 271, 273, 20, 18],⟨areaIndex (3,7,9),true,(165507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 9, 262, 13, 286, 33],⟨areaIndex (1,3,8),true,(167467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[41, 261, 262, 14, 58, 27, 26],⟨areaIndex (0,2,8),true,(387619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[42, 262, 263, 15, 13, 274, 12],⟨areaIndex (2,7,8),true,(29359/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[43, 263, 264, 16, 23, 11, 32],⟨areaIndex (5,7,8),true,(38277/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(38277/250000)⟩, ⟨areaIndex (2,7,8),true,(29359/250000)⟩, ⟨areaIndex (0,2,8),true,(387619/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(167467/1000000)⟩, ⟨areaIndex (3,7,9),true,(165507/1000000)⟩, ⟨areaIndex (3,4,7),false,(47557/100000)⟩,
   ⟨areaIndex (0,3,7),false,(55847/100000)⟩, ⟨areaIndex (0,5,7),true,(96583/1000000)⟩, ⟨areaIndex (2,8,9),true,(139031/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(5339/15625)⟩, ⟨areaIndex (2,3,8),true,(19233/125000)⟩, ⟨areaIndex (4,5,8),true,(61109/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[252, 32, 265, 16, 56, 7, 295],⟨areaIndex (0,7,8),true,(144619/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 267],⟨areaIndex (0,2,3),true,(358643/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 268],⟨areaIndex (2,3,5),true,(358643/500000)⟩⟩, .regular ⟨.polynomial 40,[39, 298, 17],⟨areaIndex (0,2,9),true,(329319/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[305, 3, 270],⟨areaIndex (0,3,7),true,(330619/1000000)⟩⟩, .regular ⟨.polynomial 42,[289, 287, 18],⟨areaIndex (1,4,8),true,(77087/250000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 40, 23],⟨areaIndex (2,3,4),true,(24923/62500)⟩⟩, .regular ⟨.polynomial 44,[283, 282, 19],⟨areaIndex (2,4,5),true,(11927/31250)⟩⟩,
   .regular ⟨.polynomial 65,[283, 22, 41],⟨areaIndex (2,5,9),true,(341567/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 274, 273],⟨areaIndex (3,4,9),true,(287281/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[304, 52, 301, 300, 266],⟨areaIndex (1,2,3),true,(3199/25000)⟩⟩, .regular ⟨.polynomial 66,[4, 2, 289, 3, 227],⟨areaIndex (2,4,9),true,(94653/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(94653/500000)⟩, ⟨areaIndex (1,2,3),true,(3199/25000)⟩, ⟨areaIndex (3,4,9),true,(287281/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(341567/1000000)⟩, ⟨areaIndex (2,4,5),true,(11927/31250)⟩, ⟨areaIndex (2,3,4),true,(24923/62500)⟩,
   ⟨areaIndex (1,4,8),true,(77087/250000)⟩, ⟨areaIndex (0,3,7),true,(330619/1000000)⟩, ⟨areaIndex (0,2,9),true,(329319/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(358643/500000)⟩, ⟨areaIndex (0,2,3),true,(358643/500000)⟩, ⟨areaIndex (0,7,8),true,(144619/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 9,[324, 284, 52, 302, 269],⟨areaIndex (0,3,4),true,(76969/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 16, 314, 303, 276],⟨areaIndex (3,4,8),true,(51291/500000)⟩⟩,
   .regular ⟨.polynomial 67,[54, 17, 315, 303, 277],⟨areaIndex (3,5,8),true,(97207/1000000)⟩⟩, .regular ⟨.polynomial 68,[274, 34, 2, 293, 13],⟨areaIndex (3,4,9),false,(131717/200000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 282, 317, 31, 22],⟨areaIndex (2,3,8),true,(156081/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 7, 307, 295, 36],⟨areaIndex (1,3,9),true,(81111/500000)⟩⟩,
   .regular ⟨.polynomial 12,[308, 284, 55, 4, 23],⟨areaIndex (1,3,8),true,(83937/500000)⟩⟩, .regular ⟨.polynomial 64,[330, 291, 319, 308, 47],⟨areaIndex (0,3,5),true,(126491/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 27, 292, 56, 12, 15, 236],⟨areaIndex (0,4,7),true,(191591/1000000)⟩⟩, .regular ⟨.polynomial 69,[285, 314, 29, 305, 9, 303, 30],⟨areaIndex (1,7,9),true,(28669/250000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 56, 288, 52, 323, 298, 41],⟨areaIndex (0,7,8),true,(9127/62500)⟩⟩, .regular ⟨.polynomial 53,[289, 45, 305, 20, 4, 298, 41],⟨areaIndex (1,3,7),true,(383/2500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(383/2500)⟩, ⟨areaIndex (0,7,8),true,(9127/62500)⟩, ⟨areaIndex (1,7,9),true,(28669/250000)⟩,
   ⟨areaIndex (0,4,7),true,(191591/1000000)⟩, ⟨areaIndex (0,3,5),true,(126491/1000000)⟩, ⟨areaIndex (1,3,8),true,(83937/500000)⟩,
   ⟨areaIndex (1,3,9),true,(81111/500000)⟩, ⟨areaIndex (2,3,8),true,(156081/1000000)⟩, ⟨areaIndex (3,4,9),false,(131717/200000)⟩,
   ⟨areaIndex (3,5,8),true,(97207/1000000)⟩, ⟨areaIndex (3,4,8),true,(51291/500000)⟩, ⟨areaIndex (0,3,4),true,(76969/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[336, 299, 4, 317, 335, 39, 281],⟨areaIndex (0,2,7),true,(98151/1000000)⟩⟩, .regular ⟨.polynomial 55,[337, 36, 5, 19, 336, 11, 282],⟨areaIndex (0,4,8),true,(135273/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 290, 304, 0, 22, 12, 285],⟨areaIndex (2,4,8),true,(145073/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 322, 7, 41, 333, 31, 288],⟨areaIndex (5,7,9),true,(110811/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[300, 36, 20, 293, 25, 292, 47],⟨areaIndex (5,8,9),true,(11523/62500)⟩⟩, .regular ⟨.polynomial 25,[292, 330, 10],⟨areaIndex (0,1,8),false,(123921/200000)⟩⟩,
   .regular ⟨.polynomial 26,[230, 7, 312],⟨areaIndex (0,1,8),true,(49207/125000)⟩⟩, .regular ⟨.polynomial 27,[6, 10, 307],⟨areaIndex (0,2,4),true,(191371/500000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 327, 46],⟨areaIndex (0,2,9),true,(20619/62500)⟩⟩, .regular ⟨.polynomial 72,[334, 10, 299],⟨areaIndex (0,3,7),true,(5188/15625)⟩⟩,
   .regular ⟨.polynomial 59,[324, 291, 55],⟨areaIndex (1,4,5),false,(288277/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 8, 21],⟨areaIndex (2,3,4),true,(50467/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(50467/125000)⟩, ⟨areaIndex (1,4,5),false,(288277/500000)⟩, ⟨areaIndex (0,3,7),true,(5188/15625)⟩,
   ⟨areaIndex (0,2,9),true,(20619/62500)⟩, ⟨areaIndex (0,2,4),true,(191371/500000)⟩, ⟨areaIndex (0,1,8),true,(49207/125000)⟩,
   ⟨areaIndex (0,1,8),false,(123921/200000)⟩, ⟨areaIndex (5,8,9),true,(11523/62500)⟩, ⟨areaIndex (5,7,9),true,(110811/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(145073/1000000)⟩, ⟨areaIndex (0,4,8),true,(135273/1000000)⟩, ⟨areaIndex (0,2,7),true,(98151/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 60,[22, 302, 49],⟨areaIndex (3,4,7),true,(31793/100000)⟩⟩, .regular ⟨.polynomial 61,[23, 302, 301],⟨areaIndex (3,4,9),true,(144291/500000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 304, 38],⟨areaIndex (3,5,7),true,(68663/200000)⟩⟩, .regular ⟨.polynomial 33,[24, 304, 10],⟨areaIndex (3,5,9),true,(14983/40000)⟩⟩,
   .regular ⟨.polynomial 34,[29],⟨areaIndex (1,2,5),true,(3199/25000)⟩⟩, .regular ⟨.polynomial 35,[38],⟨areaIndex (3,4,5),false,(141357/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(74533/125000)⟩⟩, .regular ⟨.polynomial 36,[35],⟨areaIndex (2,3,4),false,(19323/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[307, 25, 345, 13, 12, 338, 0],⟨areaIndex (2,4,8),false,(20793/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[308, 26, 346, 14, 351, 4, 261],⟨areaIndex (2,5,8),false,(607021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[309, 27, 347, 15, 33, 336],⟨areaIndex (3,4,8),true,(102653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[310, 28, 348, 16, 27, 336],⟨areaIndex (3,5,8),true,(4871/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(4871/50000)⟩, ⟨areaIndex (3,4,8),true,(102653/1000000)⟩, ⟨areaIndex (2,5,8),false,(607021/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(20793/62500)⟩, ⟨areaIndex (2,3,4),false,(19323/31250)⟩, ⟨areaIndex (2,4,5),false,(74533/125000)⟩,
   ⟨areaIndex (3,4,5),false,(141357/500000)⟩, ⟨areaIndex (1,2,5),true,(3199/25000)⟩, ⟨areaIndex (3,5,9),true,(14983/40000)⟩,
   ⟨areaIndex (3,5,7),true,(68663/200000)⟩, ⟨areaIndex (3,4,9),true,(144291/500000)⟩, ⟨areaIndex (3,4,7),true,(31793/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[18, 330, 25, 248, 46, 37, 31],⟨areaIndex (2,3,7),true,(27929/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[19, 331, 26, 249, 16, 340, 57],⟨areaIndex (2,7,9),true,(28009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[312, 28, 345, 250, 24, 44, 314],⟨areaIndex (4,7,8),true,(61491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[312, 2, 17, 26, 351, 43, 323],⟨areaIndex (4,5,7),true,(199579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[313, 35, 353, 54, 352, 44, 324],⟨areaIndex (4,5,8),true,(30713/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[59, 319, 30, 354, 51, 4],⟨areaIndex (2,3,8),true,(78327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[60, 320, 31, 355, 21, 332, 4],⟨areaIndex (2,8,9),true,(28057/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[313, 18, 339, 31, 366, 35, 355],⟨areaIndex (0,5,7),true,(3021/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[272, 17, 331, 7, 317, 36],⟨areaIndex (0,3,7),false,(34649/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 5, 332, 333, 13, 15],⟨areaIndex (3,4,7),false,(469547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 6, 333, 334, 336, 20, 18],⟨areaIndex (3,7,9),true,(83711/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 8, 325, 12, 349, 35],⟨areaIndex (1,3,8),true,(42737/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(42737/250000)⟩, ⟨areaIndex (3,7,9),true,(83711/500000)⟩, ⟨areaIndex (3,4,7),false,(469547/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(34649/62500)⟩, ⟨areaIndex (0,5,7),true,(3021/31250)⟩, ⟨areaIndex (2,8,9),true,(28057/200000)⟩,
   ⟨areaIndex (2,3,8),true,(78327/500000)⟩, ⟨areaIndex (4,5,8),true,(30713/250000)⟩, ⟨areaIndex (4,5,7),true,(199579/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(61491/500000)⟩, ⟨areaIndex (2,7,9),true,(28009/200000)⟩, ⟨areaIndex (2,3,7),true,(27929/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[2, 9, 326, 13, 22, 1],⟨areaIndex (3,8,9),true,(93759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[45, 325, 0, 14, 59, 29, 28],⟨areaIndex (0,2,8),true,(392129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[46, 326, 1, 15, 13, 338, 12],⟨areaIndex (2,7,8),true,(118751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[47, 327, 2, 16, 24, 11, 35],⟨areaIndex (5,7,8),true,(3907/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[316, 35, 3, 16, 30, 8, 359],⟨areaIndex (0,7,8),true,(3679/25000)⟩⟩, .regular ⟨.polynomial 37,[2, 331],⟨areaIndex (0,2,3),true,(718601/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 332],⟨areaIndex (2,3,5),true,(718601/1000000)⟩⟩, .regular ⟨.polynomial 40,[42, 362, 17],⟨areaIndex (0,2,9),true,(82799/250000)⟩⟩,
   .regular ⟨.polynomial 41,[369, 3, 334],⟨areaIndex (0,3,7),true,(8329/25000)⟩⟩, .regular ⟨.polynomial 42,[353, 351, 18],⟨areaIndex (1,4,8),true,(154491/500000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 43, 23],⟨areaIndex (2,3,4),true,(20219/50000)⟩⟩, .regular ⟨.polynomial 44,[347, 346, 19],⟨areaIndex (2,4,5),true,(385579/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(385579/1000000)⟩, ⟨areaIndex (2,3,4),true,(20219/50000)⟩, ⟨areaIndex (1,4,8),true,(154491/500000)⟩,
   ⟨areaIndex (0,3,7),true,(8329/25000)⟩, ⟨areaIndex (0,2,9),true,(82799/250000)⟩, ⟨areaIndex (2,3,5),true,(718601/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(718601/1000000)⟩, ⟨areaIndex (0,7,8),true,(3679/25000)⟩, ⟨areaIndex (5,7,8),true,(3907/25000)⟩,
   ⟨areaIndex (2,7,8),true,(118751/1000000)⟩, ⟨areaIndex (0,2,8),true,(392129/1000000)⟩, ⟨areaIndex (3,8,9),true,(93759/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 65,[347, 22, 44],⟨areaIndex (2,5,9),true,(21491/62500)⟩⟩, .regular ⟨.polynomial 62,[26, 12, 337],⟨areaIndex (3,4,9),true,(72353/250000)⟩⟩,
   .regular ⟨.polynomial 6,[368, 56, 365, 364, 330],⟨areaIndex (1,2,3),true,(16183/125000)⟩⟩, .regular ⟨.polynomial 66,[4, 2, 353, 3, 291],⟨areaIndex (2,4,9),true,(192841/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[388, 348, 56, 366, 333],⟨areaIndex (0,3,4),true,(154509/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 17, 378, 367, 340],⟨areaIndex (3,4,8),true,(103301/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[58, 18, 379, 367, 341],⟨areaIndex (3,5,8),true,(48931/500000)⟩⟩, .regular ⟨.polynomial 68,[338, 35, 2, 357, 13],⟨areaIndex (3,4,9),false,(130131/200000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 346, 381, 31, 23],⟨areaIndex (2,3,8),true,(158029/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 7, 371, 359, 37],⟨areaIndex (1,3,9),true,(6599/40000)⟩⟩,
   .regular ⟨.polynomial 12,[372, 348, 58, 4, 24],⟨areaIndex (1,3,8),true,(4279/25000)⟩⟩, .regular ⟨.polynomial 73,[5, 24, 9, 349, 25],⟨areaIndex (3,8,9),true,(47077/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(47077/500000)⟩, ⟨areaIndex (1,3,8),true,(4279/25000)⟩, ⟨areaIndex (1,3,9),true,(6599/40000)⟩,
   ⟨areaIndex (2,3,8),true,(158029/1000000)⟩, ⟨areaIndex (3,4,9),false,(130131/200000)⟩, ⟨areaIndex (3,5,8),true,(48931/500000)⟩,
   ⟨areaIndex (3,4,8),true,(103301/1000000)⟩, ⟨areaIndex (0,3,4),true,(154509/1000000)⟩, ⟨areaIndex (2,4,9),true,(192841/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16183/125000)⟩, ⟨areaIndex (3,4,9),true,(72353/250000)⟩, ⟨areaIndex (2,5,9),true,(21491/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 64,[395, 356, 384, 373, 49],⟨areaIndex (0,3,5),true,(25389/200000)⟩⟩, .regular ⟨.polynomial 50,[14, 29, 357, 60, 13, 16, 301],⟨areaIndex (0,4,7),true,(38959/200000)⟩⟩,
   .regular ⟨.polynomial 69,[350, 379, 31, 370, 10, 368, 41],⟨areaIndex (1,7,9),true,(119119/1000000)⟩⟩, .regular ⟨.polynomial 71,[18, 60, 353, 55, 388, 363, 43],⟨areaIndex (0,7,8),true,(74859/500000)⟩⟩,
   .regular ⟨.polynomial 53,[354, 47, 370, 21, 5, 363, 42],⟨areaIndex (1,3,7),true,(77961/500000)⟩⟩, .regular ⟨.polynomial 54,[401, 364, 4, 382, 400, 40, 346],⟨areaIndex (0,2,7),true,(49259/500000)⟩⟩,
   .regular ⟨.polynomial 55,[402, 37, 5, 20, 401, 12, 347],⟨areaIndex (0,4,8),true,(136011/1000000)⟩⟩, .regular ⟨.polynomial 20,[25, 355, 369, 0, 23, 13, 350],⟨areaIndex (2,4,8),true,(145871/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 387, 7, 42, 398, 33, 353],⟨areaIndex (5,7,9),true,(111397/1000000)⟩⟩, .regular ⟨.polynomial 23,[365, 38, 21, 9, 26, 357, 49],⟨areaIndex (5,8,9),true,(187891/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[357, 395, 11],⟨areaIndex (0,1,8),false,(616319/1000000)⟩⟩, .regular ⟨.polynomial 26,[295, 7, 377],⟨areaIndex (0,1,8),true,(198671/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(198671/500000)⟩, ⟨areaIndex (0,1,8),false,(616319/1000000)⟩, ⟨areaIndex (5,8,9),true,(187891/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(111397/1000000)⟩, ⟨areaIndex (2,4,8),true,(145871/1000000)⟩, ⟨areaIndex (0,4,8),true,(136011/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(49259/500000)⟩, ⟨areaIndex (1,3,7),true,(77961/500000)⟩, ⟨areaIndex (0,7,8),true,(74859/500000)⟩,
   ⟨areaIndex (1,7,9),true,(119119/1000000)⟩, ⟨areaIndex (0,4,7),true,(38959/200000)⟩, ⟨areaIndex (0,3,5),true,(25389/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 27,[6, 10, 372],⟨areaIndex (0,2,4),true,(386313/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 392, 47],⟨areaIndex (0,2,9),true,(331563/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[399, 10, 364],⟨areaIndex (0,3,7),true,(167859/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 7, 21],⟨areaIndex (2,3,4),true,(407201/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[22, 366, 49],⟨areaIndex (3,4,7),true,(319283/1000000)⟩⟩, .regular ⟨.polynomial 61,[23, 17, 365],⟨areaIndex (3,4,9),true,(58091/200000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 368, 38],⟨areaIndex (3,5,7),true,(173571/500000)⟩⟩, .regular ⟨.polynomial 33,[24, 19, 9],⟨areaIndex (3,5,9),true,(379907/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29],⟨areaIndex (1,2,5),true,(16183/125000)⟩⟩, .regular ⟨.polynomial 35,[38],⟨areaIndex (3,4,5),false,(281399/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(592799/1000000)⟩⟩, .regular ⟨.polynomial 36,[35],⟨areaIndex (2,3,4),false,(614421/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(614421/1000000)⟩, ⟨areaIndex (2,4,5),false,(592799/1000000)⟩, ⟨areaIndex (3,4,5),false,(281399/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(16183/125000)⟩, ⟨areaIndex (3,5,9),true,(379907/1000000)⟩, ⟨areaIndex (3,5,7),true,(173571/500000)⟩,
   ⟨areaIndex (3,4,9),true,(58091/200000)⟩, ⟨areaIndex (3,4,7),true,(319283/1000000)⟩, ⟨areaIndex (2,3,4),true,(407201/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(167859/500000)⟩, ⟨areaIndex (0,2,9),true,(331563/1000000)⟩, ⟨areaIndex (0,2,4),true,(386313/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[371, 25, 409, 12, 11, 402, 0],⟨areaIndex (2,4,8),false,(325517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[372, 26, 410, 13, 415, 4, 325],⟨areaIndex (2,5,8),false,(60313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[373, 27, 411, 14, 33, 400],⟨areaIndex (3,4,8),true,(103339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 393, 23, 311, 45, 36, 30],⟨areaIndex (2,3,7),true,(28191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[17, 394, 24, 312, 14, 403, 57],⟨areaIndex (2,7,9),true,(140861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[375, 26, 408, 313, 22, 43, 377],⟨areaIndex (4,7,8),true,(24677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[375, 2, 15, 24, 414, 42, 386],⟨areaIndex (4,5,7),true,(12639/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[376, 34, 416, 53, 415, 43, 387],⟨areaIndex (4,5,8),true,(123257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[59, 382, 28, 417, 50, 4],⟨areaIndex (2,3,8),true,(158381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[60, 383, 29, 418, 19, 395, 4],⟨areaIndex (2,8,9),true,(17631/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[376, 17, 402, 29, 429, 33, 418],⟨areaIndex (0,5,7),true,(48361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[335, 16, 394, 7, 380, 34],⟨areaIndex (0,3,7),false,(551901/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(551901/1000000)⟩, ⟨areaIndex (0,5,7),true,(48361/500000)⟩, ⟨areaIndex (2,8,9),true,(17631/125000)⟩,
   ⟨areaIndex (2,3,8),true,(158381/1000000)⟩, ⟨areaIndex (4,5,8),true,(123257/1000000)⟩, ⟨areaIndex (4,5,7),true,(12639/62500)⟩,
   ⟨areaIndex (4,7,8),true,(24677/200000)⟩, ⟨areaIndex (2,7,9),true,(140861/1000000)⟩, ⟨areaIndex (2,3,7),true,(28191/125000)⟩,
   ⟨areaIndex (3,4,8),true,(103339/1000000)⟩, ⟨areaIndex (2,5,8),false,(60313/100000)⟩, ⟨areaIndex (2,4,8),false,(325517/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 5, 395, 396, 12, 14],⟨areaIndex (3,4,7),false,(58223/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 6, 396, 397, 399, 19, 17],⟨areaIndex (3,7,9),true,(42247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 8, 388, 11, 412, 33],⟨areaIndex (1,3,8),true,(173159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[2, 9, 389, 12, 21, 1],⟨areaIndex (3,8,9),true,(23871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[44, 388, 0, 13, 58, 27, 26],⟨areaIndex (0,2,8),true,(197459/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 389, 1, 14, 13, 401, 12],⟨areaIndex (2,7,8),true,(14943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[46, 390, 2, 15, 23, 11, 33],⟨areaIndex (5,7,8),true,(158421/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 393],⟨areaIndex (0,2,3),true,(359697/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 394],⟨areaIndex (2,3,5),true,(359697/500000)⟩⟩, .regular ⟨.polynomial 40,[39, 424, 16],⟨areaIndex (0,2,9),true,(332379/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[414, 412, 16],⟨areaIndex (1,4,8),true,(61877/200000)⟩⟩, .regular ⟨.polynomial 43,[14, 39, 20],⟨areaIndex (2,3,4),true,(407591/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(407591/1000000)⟩, ⟨areaIndex (1,4,8),true,(61877/200000)⟩, ⟨areaIndex (0,2,9),true,(332379/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(359697/500000)⟩, ⟨areaIndex (0,2,3),true,(359697/500000)⟩, ⟨areaIndex (5,7,8),true,(158421/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(14943/125000)⟩, ⟨areaIndex (0,2,8),true,(197459/500000)⟩, ⟨areaIndex (3,8,9),true,(23871/250000)⟩,
   ⟨areaIndex (1,3,8),true,(173159/1000000)⟩, ⟨areaIndex (3,7,9),true,(42247/250000)⟩, ⟨areaIndex (3,4,7),false,(58223/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[408, 407, 17],⟨areaIndex (2,4,5),true,(6066/15625)⟩⟩, .regular ⟨.polynomial 65,[408, 20, 40],⟨areaIndex (2,5,9),true,(172629/500000)⟩⟩,
   .regular ⟨.polynomial 62,[23, 10, 398],⟨areaIndex (3,4,9),true,(291823/1000000)⟩⟩, .regular ⟨.polynomial 6,[429, 53, 426, 425, 391],⟨areaIndex (1,2,3),true,(13037/100000)⟩⟩,
   .regular ⟨.polynomial 66,[4, 2, 414, 3, 352],⟨areaIndex (2,4,9),true,(2437/12500)⟩⟩, .regular ⟨.polynomial 9,[449, 409, 52, 427, 394],⟨areaIndex (0,3,4),true,(38707/250000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 15, 439, 428, 401],⟨areaIndex (3,4,8),true,(12969/125000)⟩⟩, .regular ⟨.polynomial 67,[54, 16, 440, 428, 402],⟨areaIndex (3,5,8),true,(24567/250000)⟩⟩,
   .regular ⟨.polynomial 68,[399, 32, 2, 418, 12],⟨areaIndex (3,4,9),false,(129131/200000)⟩⟩, .regular ⟨.polynomial 10,[13, 407, 442, 29, 21],⟨areaIndex (2,3,8),true,(159227/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 7, 432, 420, 34],⟨areaIndex (1,3,9),true,(33393/200000)⟩⟩, .regular ⟨.polynomial 12,[433, 409, 54, 4, 22],⟨areaIndex (1,3,8),true,(173297/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(173297/1000000)⟩, ⟨areaIndex (1,3,9),true,(33393/200000)⟩, ⟨areaIndex (2,3,8),true,(159227/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(129131/200000)⟩, ⟨areaIndex (3,5,8),true,(24567/250000)⟩, ⟨areaIndex (3,4,8),true,(12969/125000)⟩,
   ⟨areaIndex (0,3,4),true,(38707/250000)⟩, ⟨areaIndex (2,4,9),true,(2437/12500)⟩, ⟨areaIndex (1,2,3),true,(13037/100000)⟩,
   ⟨areaIndex (3,4,9),true,(291823/1000000)⟩, ⟨areaIndex (2,5,9),true,(172629/500000)⟩, ⟨areaIndex (2,4,5),true,(6066/15625)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 73,[5, 22, 9, 410, 23],⟨areaIndex (3,8,9),true,(95907/1000000)⟩⟩, .regular ⟨.polynomial 49,[451, 417, 445, 16, 38],⟨areaIndex (0,3,5),true,(2549/20000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 27, 418, 56, 13, 47, 362],⟨areaIndex (0,4,7),true,(12329/62500)⟩⟩, .regular ⟨.polynomial 69,[411, 440, 29, 431, 10, 429, 38],⟨areaIndex (1,7,9),true,(122567/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[49, 56, 414, 51, 449, 424, 40],⟨areaIndex (0,7,8),true,(152253/1000000)⟩⟩, .regular ⟨.polynomial 53,[415, 44, 431, 20, 5, 424, 39],⟨areaIndex (1,3,7),true,(157611/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[462, 425, 4, 443, 461, 38, 407],⟨areaIndex (0,2,7),true,(98763/1000000)⟩⟩, .regular ⟨.polynomial 55,[463, 35, 5, 20, 462, 12, 408],⟨areaIndex (0,4,8),true,(136549/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 416, 430, 0, 22, 13, 411],⟨areaIndex (2,4,8),true,(146379/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 448, 7, 40, 459, 31, 414],⟨areaIndex (5,7,9),true,(22367/200000)⟩⟩,
   .regular ⟨.polynomial 23,[426, 36, 21, 9, 25, 418, 46],⟨areaIndex (5,8,9),true,(190837/1000000)⟩⟩, .regular ⟨.polynomial 25,[418, 456, 11],⟨areaIndex (0,1,8),false,(307091/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(307091/500000)⟩, ⟨areaIndex (5,8,9),true,(190837/1000000)⟩, ⟨areaIndex (5,7,9),true,(22367/200000)⟩,
   ⟨areaIndex (2,4,8),true,(146379/1000000)⟩, ⟨areaIndex (0,4,8),true,(136549/1000000)⟩, ⟨areaIndex (0,2,7),true,(98763/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(157611/1000000)⟩, ⟨areaIndex (0,7,8),true,(152253/1000000)⟩, ⟨areaIndex (1,7,9),true,(122567/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(12329/62500)⟩, ⟨areaIndex (0,3,5),true,(2549/20000)⟩, ⟨areaIndex (3,8,9),true,(95907/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 26,[356, 7, 438],⟨areaIndex (0,1,8),true,(399877/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 10, 433],⟨areaIndex (0,2,4),true,(389027/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 453, 45],⟨areaIndex (0,2,9),true,(20789/62500)⟩⟩, .regular ⟨.polynomial 72,[460, 10, 425],⟨areaIndex (0,3,7),true,(338253/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 7, 21],⟨areaIndex (2,3,4),true,(204679/500000)⟩⟩, .regular ⟨.polynomial 60,[22, 427, 47],⟨areaIndex (3,4,7),true,(320137/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 17, 426],⟨areaIndex (3,4,9),true,(292659/1000000)⟩⟩, .regular ⟨.polynomial 70,[23, 429, 36],⟨areaIndex (3,5,7),true,(349689/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 19, 9],⟨areaIndex (3,5,9),true,(96253/250000)⟩⟩, .regular ⟨.polynomial 34,[29],⟨areaIndex (1,2,5),true,(13037/100000)⟩⟩,
   .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(140303/500000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(295321/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(295321/500000)⟩, ⟨areaIndex (3,4,5),false,(140303/500000)⟩, ⟨areaIndex (1,2,5),true,(13037/100000)⟩,
   ⟨areaIndex (3,5,9),true,(96253/250000)⟩, ⟨areaIndex (3,5,7),true,(349689/1000000)⟩, ⟨areaIndex (3,4,9),true,(292659/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(320137/1000000)⟩, ⟨areaIndex (2,3,4),true,(204679/500000)⟩, ⟨areaIndex (0,3,7),true,(338253/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(20789/62500)⟩, ⟨areaIndex (0,2,4),true,(389027/1000000)⟩, ⟨areaIndex (0,1,8),true,(399877/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[35],⟨areaIndex (2,3,4),false,(9559/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[432, 25, 470, 12, 11, 463, 0],⟨areaIndex (2,4,8),false,(320709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[433, 26, 471, 13, 476, 4, 386],⟨areaIndex (2,5,8),false,(600607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[434, 27, 472, 14, 33, 461],⟨areaIndex (3,4,8),true,(3243/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 454, 23, 372, 44, 36, 30],⟨areaIndex (2,3,7),true,(9073/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[17, 455, 24, 373, 14, 464, 55],⟨areaIndex (2,7,9),true,(7069/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[436, 26, 469, 374, 22, 43, 438],⟨areaIndex (4,7,8),true,(15461/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[436, 2, 15, 24, 475, 42, 447],⟨areaIndex (4,5,7),true,(51011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[437, 34, 477, 51, 476, 43, 448],⟨areaIndex (4,5,8),true,(12353/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[57, 443, 28, 478, 49, 4],⟨areaIndex (2,3,8),true,(31889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[58, 444, 29, 479, 19, 456, 4],⟨areaIndex (2,8,9),true,(141531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[437, 17, 463, 29, 490, 33, 479],⟨areaIndex (0,5,7),true,(96777/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(96777/1000000)⟩, ⟨areaIndex (2,8,9),true,(141531/1000000)⟩, ⟨areaIndex (2,3,8),true,(31889/200000)⟩,
   ⟨areaIndex (4,5,8),true,(12353/100000)⟩, ⟨areaIndex (4,5,7),true,(51011/250000)⟩, ⟨areaIndex (4,7,8),true,(15461/125000)⟩,
   ⟨areaIndex (2,7,9),true,(7069/50000)⟩, ⟨areaIndex (2,3,7),true,(9073/40000)⟩, ⟨areaIndex (3,4,8),true,(3243/31250)⟩,
   ⟨areaIndex (2,5,8),false,(600607/1000000)⟩, ⟨areaIndex (2,4,8),false,(320709/1000000)⟩, ⟨areaIndex (2,3,4),false,(9559/15625)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[396, 16, 455, 7, 441, 34],⟨areaIndex (0,3,7),false,(550307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 5, 456, 457, 12, 14],⟨areaIndex (3,4,7),false,(57913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 6, 457, 458, 460, 19, 17],⟨areaIndex (3,7,9),true,(10651/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 8, 449, 11, 473, 33],⟨areaIndex (1,3,8),true,(174611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[2, 9, 450, 12, 21, 1],⟨areaIndex (3,8,9),true,(96917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[44, 449, 0, 13, 57, 27, 26],⟨areaIndex (0,2,8),true,(248/625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 450, 1, 14, 13, 462, 12],⟨areaIndex (2,7,8),true,(30013/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[46, 451, 2, 15, 23, 11, 33],⟨areaIndex (5,7,8),true,(2499/15625)⟩⟩,
   .regular ⟨.polynomial 37,[1, 454],⟨areaIndex (0,2,3),true,(359951/500000)⟩⟩, .regular ⟨.polynomial 38,[2, 455],⟨areaIndex (2,3,5),true,(359951/500000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 485, 16],⟨areaIndex (0,2,9),true,(333143/1000000)⟩⟩, .regular ⟨.polynomial 42,[475, 473, 16],⟨areaIndex (1,4,8),true,(38711/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(38711/125000)⟩, ⟨areaIndex (0,2,9),true,(333143/1000000)⟩, ⟨areaIndex (2,3,5),true,(359951/500000)⟩,
   ⟨areaIndex (0,2,3),true,(359951/500000)⟩, ⟨areaIndex (5,7,8),true,(2499/15625)⟩, ⟨areaIndex (2,7,8),true,(30013/250000)⟩,
   ⟨areaIndex (0,2,8),true,(248/625)⟩, ⟨areaIndex (3,8,9),true,(96917/1000000)⟩, ⟨areaIndex (1,3,8),true,(174611/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(10651/62500)⟩, ⟨areaIndex (3,4,7),false,(57913/125000)⟩, ⟨areaIndex (0,3,7),false,(550307/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 43,[14, 39, 20],⟨areaIndex (2,3,4),true,(256/625)⟩⟩, .regular ⟨.polynomial 44,[469, 468, 17],⟨areaIndex (2,4,5),true,(97511/250000)⟩⟩,
   .regular ⟨.polynomial 65,[469, 20, 40],⟨areaIndex (2,5,9),true,(69243/200000)⟩⟩, .regular ⟨.polynomial 62,[23, 10, 459],⟨areaIndex (3,4,9),true,(293693/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[490, 53, 487, 486, 452],⟨areaIndex (1,2,3),true,(5241/40000)⟩⟩, .regular ⟨.polynomial 66,[4, 2, 475, 3, 413],⟨areaIndex (2,4,9),true,(196343/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[510, 470, 52, 488, 455],⟨areaIndex (0,3,4),true,(9699/62500)⟩⟩, .regular ⟨.polynomial 48,[0, 15, 500, 489, 462],⟨areaIndex (3,4,8),true,(52039/500000)⟩⟩,
   .regular ⟨.polynomial 67,[54, 16, 501, 489, 463],⟨areaIndex (3,5,8),true,(49289/500000)⟩⟩, .regular ⟨.polynomial 68,[460, 32, 2, 479, 12],⟨areaIndex (3,4,9),false,(64229/100000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 468, 503, 29, 21],⟨areaIndex (2,3,8),true,(159993/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 7, 493, 481, 34],⟨areaIndex (1,3,9),true,(421/2500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(421/2500)⟩, ⟨areaIndex (2,3,8),true,(159993/1000000)⟩, ⟨areaIndex (3,4,9),false,(64229/100000)⟩,
   ⟨areaIndex (3,5,8),true,(49289/500000)⟩, ⟨areaIndex (3,4,8),true,(52039/500000)⟩, ⟨areaIndex (0,3,4),true,(9699/62500)⟩,
   ⟨areaIndex (2,4,9),true,(196343/1000000)⟩, ⟨areaIndex (1,2,3),true,(5241/40000)⟩, ⟨areaIndex (3,4,9),true,(293693/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(69243/200000)⟩, ⟨areaIndex (2,4,5),true,(97511/250000)⟩, ⟨areaIndex (2,3,4),true,(256/625)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 12,[494, 470, 54, 4, 22],⟨areaIndex (1,3,8),true,(87357/500000)⟩⟩, .regular ⟨.polynomial 73,[5, 22, 9, 471, 23],⟨areaIndex (3,8,9),true,(24309/250000)⟩⟩,
   .regular ⟨.polynomial 49,[512, 478, 506, 16, 38],⟨areaIndex (0,3,5),true,(31999/250000)⟩⟩, .regular ⟨.polynomial 50,[14, 27, 479, 56, 13, 47, 423],⟨areaIndex (0,4,7),true,(49823/250000)⟩⟩,
   .regular ⟨.polynomial 69,[472, 501, 29, 492, 10, 490, 38],⟨areaIndex (1,7,9),true,(24989/200000)⟩⟩, .regular ⟨.polynomial 71,[49, 56, 475, 51, 510, 485, 40],⟨areaIndex (0,7,8),true,(154209/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[476, 44, 492, 20, 5, 485, 39],⟨areaIndex (1,3,7),true,(19839/125000)⟩⟩, .regular ⟨.polynomial 54,[523, 486, 4, 504, 522, 38, 468],⟨areaIndex (0,2,7),true,(98937/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[524, 35, 5, 20, 523, 12, 469],⟨areaIndex (0,4,8),true,(68491/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 477, 491, 0, 22, 13, 472],⟨areaIndex (2,4,8),true,(36683/250000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 509, 7, 40, 520, 31, 475],⟨areaIndex (5,7,9),true,(22439/200000)⟩⟩, .regular ⟨.polynomial 23,[487, 36, 21, 9, 25, 479, 46],⟨areaIndex (5,8,9),true,(38589/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(38589/200000)⟩, ⟨areaIndex (5,7,9),true,(22439/200000)⟩, ⟨areaIndex (2,4,8),true,(36683/250000)⟩,
   ⟨areaIndex (0,4,8),true,(68491/500000)⟩, ⟨areaIndex (0,2,7),true,(98937/1000000)⟩, ⟨areaIndex (1,3,7),true,(19839/125000)⟩,
   ⟨areaIndex (0,7,8),true,(154209/1000000)⟩, ⟨areaIndex (1,7,9),true,(24989/200000)⟩, ⟨areaIndex (0,4,7),true,(49823/250000)⟩,
   ⟨areaIndex (0,3,5),true,(31999/250000)⟩, ⟨areaIndex (3,8,9),true,(24309/250000)⟩, ⟨areaIndex (1,3,8),true,(87357/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 25,[479, 517, 11],⟨areaIndex (0,1,8),false,(122553/200000)⟩⟩, .regular ⟨.polynomial 26,[417, 7, 499],⟨areaIndex (0,1,8),true,(401833/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 10, 494],⟨areaIndex (0,2,4),true,(391229/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 514, 45],⟨areaIndex (0,2,9),true,(333317/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[521, 10, 486],⟨areaIndex (0,3,7),true,(340209/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 7, 21],⟨areaIndex (2,3,4),true,(410803/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[22, 488, 47],⟨areaIndex (3,4,7),true,(160383/500000)⟩⟩, .regular ⟨.polynomial 61,[23, 17, 487],⟨areaIndex (3,4,9),true,(147157/500000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 490, 36],⟨areaIndex (3,5,7),true,(175757/500000)⟩⟩, .regular ⟨.polynomial 33,[24, 19, 9],⟨areaIndex (3,5,9),true,(388759/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29],⟨areaIndex (1,2,5),true,(5241/40000)⟩⟩, .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(140049/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(140049/500000)⟩, ⟨areaIndex (1,2,5),true,(5241/40000)⟩, ⟨areaIndex (3,5,9),true,(388759/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(175757/500000)⟩, ⟨areaIndex (3,4,9),true,(147157/500000)⟩, ⟨areaIndex (3,4,7),true,(160383/500000)⟩,
   ⟨areaIndex (2,3,4),true,(410803/1000000)⟩, ⟨areaIndex (0,3,7),true,(340209/1000000)⟩, ⟨areaIndex (0,2,9),true,(333317/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(391229/1000000)⟩, ⟨areaIndex (0,1,8),true,(401833/1000000)⟩, ⟨areaIndex (0,1,8),false,(122553/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(589197/1000000)⟩⟩, .regular ⟨.polynomial 36,[35],⟨areaIndex (2,3,4),false,(152489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[493, 25, 531, 12, 11, 524, 0],⟨areaIndex (2,4,8),false,(63479/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[494, 26, 532, 13, 537, 4, 447],⟨areaIndex (2,5,8),false,(598929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[495, 27, 533, 14, 33, 522],⟨areaIndex (3,4,8),true,(3253/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 515, 23, 433, 44, 36, 30],⟨areaIndex (2,3,7),true,(227709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[17, 516, 24, 434, 14, 525, 55],⟨areaIndex (2,7,9),true,(141719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[497, 26, 530, 435, 22, 43, 499],⟨areaIndex (4,7,8),true,(15489/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[497, 2, 15, 24, 536, 42, 508],⟨areaIndex (4,5,7),true,(102687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[498, 34, 538, 51, 537, 43, 509],⟨areaIndex (4,5,8),true,(61859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[57, 504, 28, 539, 49, 4],⟨areaIndex (2,3,8),true,(160143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[58, 505, 29, 540, 19, 517, 4],⟨areaIndex (2,8,9),true,(70923/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(70923/500000)⟩, ⟨areaIndex (2,3,8),true,(160143/1000000)⟩, ⟨areaIndex (4,5,8),true,(61859/500000)⟩,
   ⟨areaIndex (4,5,7),true,(102687/500000)⟩, ⟨areaIndex (4,7,8),true,(15489/125000)⟩, ⟨areaIndex (2,7,9),true,(141719/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(227709/1000000)⟩, ⟨areaIndex (3,4,8),true,(3253/31250)⟩, ⟨areaIndex (2,5,8),false,(598929/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(63479/200000)⟩, ⟨areaIndex (2,3,4),false,(152489/250000)⟩, ⟨areaIndex (2,4,5),false,(589197/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[498, 17, 524, 29, 551, 33, 540],⟨areaIndex (0,5,7),true,(96837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[457, 16, 516, 7, 502, 34],⟨areaIndex (0,3,7),false,(54917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 5, 517, 518, 12, 14],⟨areaIndex (3,4,7),false,(230807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 6, 518, 519, 521, 19, 17],⟨areaIndex (3,7,9),true,(85729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 8, 510, 11, 534, 33],⟨areaIndex (1,3,8),true,(21951/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[2, 9, 511, 12, 21, 1],⟨areaIndex (3,8,9),true,(97959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[44, 510, 0, 13, 57, 27, 26],⟨areaIndex (0,2,8),true,(99531/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 511, 1, 14, 13, 523, 12],⟨areaIndex (2,7,8),true,(120401/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 514],⟨areaIndex (0,2,3),true,(720251/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 515],⟨areaIndex (2,3,5),true,(720251/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 545, 15],⟨areaIndex (0,2,9),true,(41707/125000)⟩⟩, .regular ⟨.polynomial 42,[535, 533, 15],⟨areaIndex (1,4,8),true,(38739/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(38739/125000)⟩, ⟨areaIndex (0,2,9),true,(41707/125000)⟩, ⟨areaIndex (2,3,5),true,(720251/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(720251/1000000)⟩, ⟨areaIndex (2,7,8),true,(120401/1000000)⟩, ⟨areaIndex (0,2,8),true,(99531/250000)⟩,
   ⟨areaIndex (3,8,9),true,(97959/1000000)⟩, ⟨areaIndex (1,3,8),true,(21951/125000)⟩, ⟨areaIndex (3,7,9),true,(85729/500000)⟩,
   ⟨areaIndex (3,4,7),false,(230807/500000)⟩, ⟨areaIndex (0,3,7),false,(54917/100000)⟩, ⟨areaIndex (0,5,7),true,(96837/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 43,[13, 38, 19],⟨areaIndex (2,3,4),true,(410971/1000000)⟩⟩, .regular ⟨.polynomial 44,[529, 528, 16],⟨areaIndex (2,4,5),true,(195687/500000)⟩⟩,
   .regular ⟨.polynomial 65,[529, 19, 39],⟨areaIndex (2,5,9),true,(173457/500000)⟩⟩, .regular ⟨.polynomial 62,[22, 9, 519],⟨areaIndex (3,4,9),true,(59011/200000)⟩⟩,
   .regular ⟨.polynomial 6,[550, 52, 547, 546, 512],⟨areaIndex (1,2,3),true,(131497/1000000)⟩⟩, .regular ⟨.polynomial 66,[4, 2, 535, 3, 473],⟨areaIndex (2,4,9),true,(4933/25000)⟩⟩,
   .regular ⟨.polynomial 9,[570, 530, 51, 548, 515],⟨areaIndex (0,3,4),true,(9723/62500)⟩⟩, .regular ⟨.polynomial 48,[0, 14, 560, 549, 522],⟨areaIndex (3,4,8),true,(10433/100000)⟩⟩,
   .regular ⟨.polynomial 67,[53, 15, 561, 549, 523],⟨areaIndex (3,5,8),true,(98831/1000000)⟩⟩, .regular ⟨.polynomial 68,[520, 31, 2, 539, 12],⟨areaIndex (3,4,9),false,(15999/25000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 528, 563, 28, 20],⟨areaIndex (2,3,8),true,(160533/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 7, 553, 541, 33],⟨areaIndex (1,3,9),true,(169423/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(169423/1000000)⟩, ⟨areaIndex (2,3,8),true,(160533/1000000)⟩, ⟨areaIndex (3,4,9),false,(15999/25000)⟩,
   ⟨areaIndex (3,5,8),true,(98831/1000000)⟩, ⟨areaIndex (3,4,8),true,(10433/100000)⟩, ⟨areaIndex (0,3,4),true,(9723/62500)⟩,
   ⟨areaIndex (2,4,9),true,(4933/25000)⟩, ⟨areaIndex (1,2,3),true,(131497/1000000)⟩, ⟨areaIndex (3,4,9),true,(59011/200000)⟩,
   ⟨areaIndex (2,5,9),true,(173457/500000)⟩, ⟨areaIndex (2,4,5),true,(195687/500000)⟩, ⟨areaIndex (2,3,4),true,(410971/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 12,[554, 530, 53, 4, 21],⟨areaIndex (1,3,8),true,(21961/125000)⟩⟩, .regular ⟨.polynomial 73,[5, 21, 9, 531, 22],⟨areaIndex (3,8,9),true,(19639/200000)⟩⟩,
   .regular ⟨.polynomial 49,[572, 538, 566, 16, 37],⟨areaIndex (0,3,5),true,(25673/200000)⟩⟩, .regular ⟨.polynomial 50,[14, 26, 539, 55, 13, 46, 483],⟨areaIndex (0,4,7),true,(200823/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[532, 561, 28, 552, 10, 550, 37],⟨areaIndex (1,7,9),true,(126629/1000000)⟩⟩, .regular ⟨.polynomial 71,[48, 55, 535, 50, 570, 545, 39],⟨areaIndex (0,7,8),true,(155671/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[536, 43, 552, 20, 5, 545, 38],⟨areaIndex (1,3,7),true,(19933/125000)⟩⟩, .regular ⟨.polynomial 54,[583, 546, 4, 564, 582, 37, 528],⟨areaIndex (0,2,7),true,(6191/62500)⟩⟩,
   .regular ⟨.polynomial 55,[584, 34, 5, 20, 583, 12, 529],⟨areaIndex (0,4,8),true,(137283/1000000)⟩⟩, .regular ⟨.polynomial 20,[24, 537, 551, 0, 22, 13, 532],⟨areaIndex (2,4,8),true,(73493/500000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 569, 7, 39, 580, 30, 535],⟨areaIndex (5,7,9),true,(22489/200000)⟩⟩, .regular ⟨.polynomial 23,[547, 35, 21, 9, 25, 539, 45],⟨areaIndex (5,8,9),true,(3889/20000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(3889/20000)⟩, ⟨areaIndex (5,7,9),true,(22489/200000)⟩, ⟨areaIndex (2,4,8),true,(73493/500000)⟩,
   ⟨areaIndex (0,4,8),true,(137283/1000000)⟩, ⟨areaIndex (0,2,7),true,(6191/62500)⟩, ⟨areaIndex (1,3,7),true,(19933/125000)⟩,
   ⟨areaIndex (0,7,8),true,(155671/1000000)⟩, ⟨areaIndex (1,7,9),true,(126629/1000000)⟩, ⟨areaIndex (0,4,7),true,(200823/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(25673/200000)⟩, ⟨areaIndex (3,8,9),true,(19639/200000)⟩, ⟨areaIndex (1,3,8),true,(21961/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 25,[539, 577, 11],⟨areaIndex (0,1,8),false,(611791/1000000)⟩⟩, .regular ⟨.polynomial 26,[477, 7, 559],⟨areaIndex (0,1,8),true,(80659/200000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 10, 554],⟨areaIndex (0,2,4),true,(392879/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 574, 44],⟨areaIndex (0,2,9),true,(13351/40000)⟩⟩,
   .regular ⟨.polynomial 72,[581, 10, 546],⟨areaIndex (0,3,7),true,(341671/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 7, 21],⟨areaIndex (2,3,4),true,(411849/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 16, 546],⟨areaIndex (3,4,9),true,(11821/40000)⟩⟩, .regular ⟨.polynomial 33,[22, 17, 7],⟨areaIndex (3,5,9),true,(97869/250000)⟩⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(131497/1000000)⟩⟩, .regular ⟨.polynomial 35,[35],⟨areaIndex (3,4,5),false,(279749/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(588151/1000000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (2,3,4),false,(304313/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(304313/500000)⟩, ⟨areaIndex (2,4,5),false,(588151/1000000)⟩, ⟨areaIndex (3,4,5),false,(279749/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(131497/1000000)⟩, ⟨areaIndex (3,5,9),true,(97869/250000)⟩, ⟨areaIndex (3,4,9),true,(11821/40000)⟩,
   ⟨areaIndex (2,3,4),true,(411849/1000000)⟩, ⟨areaIndex (0,3,7),true,(341671/1000000)⟩, ⟨areaIndex (0,2,9),true,(13351/40000)⟩,
   ⟨areaIndex (0,2,4),true,(392879/1000000)⟩, ⟨areaIndex (0,1,8),true,(80659/200000)⟩, ⟨areaIndex (0,1,8),false,(611791/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[551, 23, 589, 10, 9, 582, 0],⟨areaIndex (2,4,8),false,(157517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[552, 24, 590, 11, 595, 4, 505],⟨areaIndex (2,5,8),false,(597773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[553, 25, 591, 12, 31, 580],⟨areaIndex (3,4,8),true,(13043/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[14, 573, 21, 491, 42, 34, 28],⟨areaIndex (2,3,7),true,(228333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[15, 574, 22, 492, 12, 583, 52],⟨areaIndex (2,7,9),true,(70973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[555, 24, 588, 493, 20, 41, 557],⟨areaIndex (4,7,8),true,(124073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[555, 2, 13, 22, 594, 40, 566],⟨areaIndex (4,5,7),true,(206363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[556, 32, 596, 48, 595, 41, 567],⟨areaIndex (4,5,8),true,(7741/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[54, 562, 26, 597, 47, 4],⟨areaIndex (2,3,8),true,(160639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[55, 563, 27, 598, 17, 575, 4],⟨areaIndex (2,8,9),true,(142063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 3, 573, 574, 10, 12],⟨areaIndex (3,4,7),false,(230193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 4, 574, 575, 577, 16, 15],⟨areaIndex (3,7,9),true,(172219/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(172219/1000000)⟩, ⟨areaIndex (3,4,7),false,(230193/500000)⟩, ⟨areaIndex (2,8,9),true,(142063/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(160639/1000000)⟩, ⟨areaIndex (4,5,8),true,(7741/62500)⟩, ⟨areaIndex (4,5,7),true,(206363/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(124073/1000000)⟩, ⟨areaIndex (2,7,9),true,(70973/500000)⟩, ⟨areaIndex (2,3,7),true,(228333/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(13043/125000)⟩, ⟨areaIndex (2,5,8),false,(597773/1000000)⟩, ⟨areaIndex (2,4,8),false,(157517/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 6, 566, 9, 590, 29],⟨areaIndex (1,3,8),true,(44083/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[2, 7, 567, 10, 18, 1],⟨areaIndex (3,8,9),true,(98729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[40, 566, 0, 11, 10, 578, 9],⟨areaIndex (2,7,8),true,(120647/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 569],⟨areaIndex (0,2,3),true,(720497/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 570],⟨areaIndex (2,3,5),true,(720497/1000000)⟩⟩, .regular ⟨.polynomial 40,[33, 600, 12],⟨areaIndex (0,2,9),true,(167001/500000)⟩⟩,
   .regular ⟨.polynomial 42,[590, 588, 12],⟨areaIndex (1,4,8),true,(310073/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 33, 16],⟨areaIndex (2,3,4),true,(411969/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[584, 583, 13],⟨areaIndex (2,4,5),true,(392363/1000000)⟩⟩, .regular ⟨.polynomial 65,[584, 16, 34],⟨areaIndex (2,5,9),true,(347391/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 8, 574],⟨areaIndex (3,4,9),true,(296073/1000000)⟩⟩, .regular ⟨.polynomial 6,[605, 47, 602, 601, 567],⟨areaIndex (1,2,3),true,(131833/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(131833/1000000)⟩, ⟨areaIndex (3,4,9),true,(296073/1000000)⟩, ⟨areaIndex (2,5,9),true,(347391/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(392363/1000000)⟩, ⟨areaIndex (2,3,4),true,(411969/1000000)⟩, ⟨areaIndex (1,4,8),true,(310073/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(167001/500000)⟩, ⟨areaIndex (2,3,5),true,(720497/1000000)⟩, ⟨areaIndex (0,2,3),true,(720497/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(120647/1000000)⟩, ⟨areaIndex (3,8,9),true,(98729/1000000)⟩, ⟨areaIndex (1,3,8),true,(44083/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 66,[4, 2, 590, 3, 528],⟨areaIndex (2,4,9),true,(198019/1000000)⟩⟩, .regular ⟨.polynomial 9,[625, 585, 46, 603, 570],⟨areaIndex (0,3,4),true,(38957/250000)⟩⟩,
   .regular ⟨.polynomial 74,[577, 15, 0, 43, 604],⟨areaIndex (0,3,7),false,(548287/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 14, 616, 605, 578],⟨areaIndex (3,4,8),true,(10451/100000)⟩⟩,
   .regular ⟨.polynomial 67,[49, 15, 617, 605, 579],⟨areaIndex (3,5,8),true,(9901/100000)⟩⟩, .regular ⟨.polynomial 10,[13, 583, 618, 25, 2],⟨areaIndex (2,3,8),true,(160939/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[608, 584, 47, 2, 19],⟨areaIndex (1,3,8),true,(17639/100000)⟩⟩, .regular ⟨.polynomial 73,[3, 19, 8, 585, 20],⟨areaIndex (3,8,9),true,(49451/500000)⟩⟩,
   .regular ⟨.polynomial 49,[626, 592, 620, 15, 33],⟨areaIndex (0,3,5),true,(16079/125000)⟩⟩, .regular ⟨.polynomial 69,[585, 614, 23, 605, 8, 603, 32],⟨areaIndex (1,7,9),true,(15981/125000)⟩⟩,
   .regular ⟨.polynomial 71,[41, 48, 588, 43, 623, 598, 34],⟨areaIndex (0,7,8),true,(78379/500000)⟩⟩, .regular ⟨.polynomial 53,[589, 38, 605, 18, 4, 598, 33],⟨areaIndex (1,3,7),true,(159993/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(159993/1000000)⟩, ⟨areaIndex (0,7,8),true,(78379/500000)⟩, ⟨areaIndex (1,7,9),true,(15981/125000)⟩,
   ⟨areaIndex (0,3,5),true,(16079/125000)⟩, ⟨areaIndex (3,8,9),true,(49451/500000)⟩, ⟨areaIndex (1,3,8),true,(17639/100000)⟩,
   ⟨areaIndex (2,3,8),true,(160939/1000000)⟩, ⟨areaIndex (3,5,8),true,(9901/100000)⟩, ⟨areaIndex (3,4,8),true,(10451/100000)⟩,
   ⟨areaIndex (0,3,7),false,(548287/1000000)⟩, ⟨areaIndex (0,3,4),true,(38957/250000)⟩, ⟨areaIndex (2,4,9),true,(198019/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 54,[636, 599, 3, 617, 635, 32, 581],⟨areaIndex (0,2,7),true,(4957/50000)⟩⟩, .regular ⟨.polynomial 55,[637, 29, 4, 18, 636, 9, 582],⟨areaIndex (0,4,8),true,(68751/500000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 590, 604, 0, 20, 10, 585],⟨areaIndex (2,4,8),true,(29433/200000)⟩⟩, .regular ⟨.polynomial 22,[23, 591, 13, 29, 48, 7, 39],⟨areaIndex (0,8,9),true,(210309/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 592, 618, 30, 622, 8, 40],⟨areaIndex (1,8,9),true,(14217/62500)⟩⟩, .regular ⟨.polynomial 23,[601, 31, 20, 9, 24, 593, 41],⟨areaIndex (5,8,9),true,(195561/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[593, 631, 11],⟨areaIndex (0,1,8),false,(611089/1000000)⟩⟩, .regular ⟨.polynomial 26,[531, 8, 613],⟨areaIndex (0,1,8),true,(202191/500000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 627, 39],⟨areaIndex (0,2,9),true,(167043/500000)⟩⟩, .regular ⟨.polynomial 72,[634, 10, 599],⟨areaIndex (0,3,7),true,(171379/500000)⟩⟩,
   .regular ⟨.polynomial 29,[635, 6, 14],⟨areaIndex (0,3,9),true,(402211/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 8, 19],⟨areaIndex (2,3,4),true,(206307/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(206307/500000)⟩, ⟨areaIndex (0,3,9),true,(402211/1000000)⟩, ⟨areaIndex (0,3,7),true,(171379/500000)⟩,
   ⟨areaIndex (0,2,9),true,(167043/500000)⟩, ⟨areaIndex (0,1,8),true,(202191/500000)⟩, ⟨areaIndex (0,1,8),false,(611089/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(195561/1000000)⟩, ⟨areaIndex (1,8,9),true,(14217/62500)⟩, ⟨areaIndex (0,8,9),true,(210309/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(29433/200000)⟩, ⟨areaIndex (0,4,8),true,(68751/500000)⟩, ⟨areaIndex (0,2,7),true,(4957/50000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 60,[20, 602, 42],⟨areaIndex (3,4,7),true,(321583/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 17, 601],⟨areaIndex (3,4,9),true,(74103/250000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 18, 8],⟨areaIndex (3,5,9),true,(393473/1000000)⟩⟩, .regular ⟨.polynomial 35,[34],⟨areaIndex (3,4,5),false,(279503/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(293693/500000)⟩⟩, .regular ⟨.polynomial 36,[32],⟨areaIndex (2,3,4),false,(607637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[605, 23, 643, 10, 28, 632],⟨areaIndex (3,4,8),true,(104521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[12, 625, 20, 543, 39, 31, 25],⟨areaIndex (2,3,7),true,(14299/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[13, 626, 21, 544, 11, 635, 46],⟨areaIndex (2,7,9),true,(17763/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[607, 23, 640, 545, 19, 38, 609],⟨areaIndex (4,7,8),true,(12419/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[607, 2, 12, 21, 646, 37, 618],⟨areaIndex (4,5,7),true,(2071/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[32, 613, 24, 648, 43, 3],⟨areaIndex (2,3,8),true,(20127/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(20127/125000)⟩, ⟨areaIndex (4,5,7),true,(2071/10000)⟩, ⟨areaIndex (4,7,8),true,(12419/100000)⟩,
   ⟨areaIndex (2,7,9),true,(17763/125000)⟩, ⟨areaIndex (2,3,7),true,(14299/62500)⟩, ⟨areaIndex (3,4,8),true,(104521/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(607637/1000000)⟩, ⟨areaIndex (2,4,5),false,(293693/500000)⟩, ⟨areaIndex (3,4,5),false,(279503/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(393473/1000000)⟩, ⟨areaIndex (3,4,9),true,(74103/250000)⟩, ⟨areaIndex (3,4,7),true,(321583/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[33, 614, 25, 649, 15, 626, 3],⟨areaIndex (2,8,9),true,(142221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[607, 12, 633, 25, 660, 28, 649],⟨areaIndex (0,5,7),true,(96907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 3, 625, 626, 8, 10],⟨areaIndex (3,4,7),false,(229739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 4, 626, 627, 629, 13, 12],⟨areaIndex (3,7,9),true,(172779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 6, 618, 9, 40, 646, 645],⟨areaIndex (1,2,8),true,(141143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 7, 619, 10, 643, 29],⟨areaIndex (1,3,8),true,(88431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[3, 8, 620, 11, 3],⟨areaIndex (3,4,8),false,(15143/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[4, 9, 621, 12, 17, 3],⟨areaIndex (3,8,9),true,(49649/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(49649/500000)⟩, ⟨areaIndex (3,4,8),false,(15143/62500)⟩, ⟨areaIndex (1,3,8),true,(88431/500000)⟩,
   ⟨areaIndex (1,2,8),true,(141143/1000000)⟩, ⟨areaIndex (3,7,9),true,(172779/1000000)⟩, ⟨areaIndex (3,4,7),false,(229739/500000)⟩,
   ⟨areaIndex (0,5,7),true,(96907/1000000)⟩, ⟨areaIndex (2,8,9),true,(142221/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (0,1,8),true,(202191/500000)⟩, ⟨areaIndex (0,2,3),true,(720497/1000000)⟩, ⟨areaIndex (0,3,7),true,(171379/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(402211/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(96907/1000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(141143/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(159993/1000000)⟩, ⟨areaIndex (1,3,8),true,(88431/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(310073/1000000)⟩, ⟨areaIndex (1,8,9),true,(14217/62500)⟩, ⟨areaIndex (2,3,4),false,(607637/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14299/62500)⟩, ⟨areaIndex (2,3,8),true,(20127/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(392363/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(142221/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(279503/1000000)⟩, ⟨areaIndex (3,4,7),false,(229739/500000)⟩, ⟨areaIndex (3,4,8),false,(15143/62500)⟩,
   ⟨areaIndex (3,5,9),true,(393473/1000000)⟩, ⟨areaIndex (3,8,9),true,(49649/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmmmStage0
