module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((206651/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11329/50000),(7533/10000)), ((119863/1000000),(667273/1000000)), ((30113/125000),(907/1000)), ((35959/100000),(907/1000)), ((593371/1000000),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(824953497/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩, ⟨areaIndex (1,5,9),false,(97341622777/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(33140515317/40000000000)⟩,
   ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (824953497/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97341622777/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (33140515317/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (87759157513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 1 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 2 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 9 1 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,5,8) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 3 5 0 2 4 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 5 1 2 4 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 9 0 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,4,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation57 : Relation := .fan (0,1,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,2,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,5,9) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 5 0 3 7 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 7 2 3 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 4 0 3 5 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 4 1 3 5 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 7 0 1 3 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 4 8 0 2 3 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 8 9 2 3 4 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,2,4,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,3,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,2,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,7,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 2 7 0 1 3 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,2,7,9)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (2,3,5,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 4 8 0 3 5 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (1,3,5) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 5 7 2 3 4 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 5 9 1 3 7 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (1,3,7,8)

def clause92 : Clause := [(relation92.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 33, 19],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[8, 37, 20],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 38, 19],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 27, 20],⟨areaIndex (2,3,8),false,(589563/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 39, 44, 43, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 4,[44, 37, 42, 38, 4],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 24, 45, 34, 9],⟨areaIndex (1,3,9),true,(26791/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 24, 43, 36, 13],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 25, 46, 32, 10],⟨areaIndex (1,5,8),true,(5259/25000)⟩⟩, .regular ⟨.polynomial 8,[36, 25, 32, 29, 11],⟨areaIndex (4,5,9),true,(3373/31250)⟩⟩,
   .regular ⟨.polynomial 9,[46, 23, 40, 29, 8],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 10,[50, 55, 29, 64, 4, 57, 16],⟨areaIndex (0,3,7),true,(112327/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(112327/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(3373/31250)⟩,
   ⟨areaIndex (1,5,8),true,(5259/25000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,3,9),true,(26791/250000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,3,8),false,(589563/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[28, 55, 35, 51, 40, 46, 14],⟨areaIndex (1,4,9),true,(292541/1000000)⟩⟩, .regular ⟨.polynomial 12,[42, 45, 30, 54, 37, 50, 9],⟨areaIndex (1,5,7),true,(33631/200000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 36, 31, 55, 50, 39, 11],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 14,[32, 55, 6, 43, 51, 38, 21],⟨areaIndex (2,8,9),true,(53553/500000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 54, 46, 36, 3, 33, 16],⟨areaIndex (1,4,8),true,(142669/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 30, 40, 36, 45, 31, 17],⟨areaIndex (2,4,8),true,(60087/500000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 62, 67, 49, 72, 33, 30],⟨areaIndex (5,7,9),true,(22593/200000)⟩⟩, .regular ⟨.polynomial 18,[39, 3, 46, 8, 48, 32, 22],⟨areaIndex (5,8,9),true,(118081/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 8, 57],⟨areaIndex (0,1,3),true,(298327/1000000)⟩⟩, .regular ⟨.polynomial 20,[62, 15, 47],⟨areaIndex (1,2,4),true,(72333/250000)⟩⟩,
   .regular ⟨.polynomial 21,[29, 5, 41],⟨areaIndex (1,3,8),false,(164659/250000)⟩⟩, .regular ⟨.polynomial 22,[15, 5, 42],⟨areaIndex (2,3,4),true,(16729/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(16729/40000)⟩, ⟨areaIndex (1,3,8),false,(164659/250000)⟩, ⟨areaIndex (1,2,4),true,(72333/250000)⟩,
   ⟨areaIndex (0,1,3),true,(298327/1000000)⟩, ⟨areaIndex (5,8,9),true,(118081/1000000)⟩, ⟨areaIndex (5,7,9),true,(22593/200000)⟩,
   ⟨areaIndex (2,4,8),true,(60087/500000)⟩, ⟨areaIndex (1,4,8),true,(142669/1000000)⟩, ⟨areaIndex (2,8,9),true,(53553/500000)⟩,
   ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (1,5,7),true,(33631/200000)⟩, ⟨areaIndex (1,4,9),true,(292541/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[49, 45, 5],⟨areaIndex (2,5,9),true,(59793/200000)⟩⟩, .regular ⟨.polynomial 24,[44, 14, 38],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 25,[43, 15, 6],⟨areaIndex (3,5,9),true,(77609/250000)⟩⟩, .regular ⟨.polynomial 26,[22],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[58],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(23271/40000)⟩⟩, .regular ⟨.polynomial 28,[58],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[44, 69, 20, 85, 83, 72, 60],⟨areaIndex (2,7,9),true,(11271/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[44, 64, 77, 86, 83, 72, 7],⟨areaIndex (3,4,7),true,(40787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[45, 65, 78, 87, 82, 70, 23],⟨areaIndex (3,7,8),true,(114591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[44, 2, 79, 87, 84, 64, 8],⟨areaIndex (3,5,7),true,(42353/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(42353/125000)⟩, ⟨areaIndex (3,7,8),true,(114591/1000000)⟩, ⟨areaIndex (3,4,7),true,(40787/125000)⟩,
   ⟨areaIndex (2,7,9),true,(11271/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(23271/40000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(77609/250000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,5,9),true,(59793/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[45, 3, 80, 88, 83, 63, 26],⟨areaIndex (4,5,7),true,(59963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[44, 56, 20, 73, 91, 86, 84],⟨areaIndex (0,5,8),true,(7667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[45, 57, 21, 74, 31, 12],⟨areaIndex (3,8,9),true,(100167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[45, 56, 30, 75, 79, 67, 14],⟨areaIndex (2,8,9),true,(75517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[17, 5, 72, 77, 95, 90, 85],⟨areaIndex (0,4,7),true,(1898/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[18, 6, 73, 78, 95, 90, 3],⟨areaIndex (0,5,7),true,(123453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[19, 7, 74, 79, 81, 25],⟨areaIndex (1,4,7),true,(59069/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[47, 24, 74, 29, 26, 57, 56],⟨areaIndex (4,7,8),true,(24691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 63, 26, 36, 22, 83],⟨areaIndex (1,4,8),true,(152993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 9, 70, 30, 101, 24, 99],⟨areaIndex (0,1,7),true,(114053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[17, 10, 71, 31, 17],⟨areaIndex (2,3,7),false,(59397/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[18, 64, 71, 39, 42, 53],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (2,3,7),false,(59397/125000)⟩, ⟨areaIndex (0,1,7),true,(114053/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(152993/1000000)⟩, ⟨areaIndex (4,7,8),true,(24691/250000)⟩, ⟨areaIndex (1,4,7),true,(59069/500000)⟩,
   ⟨areaIndex (0,5,7),true,(123453/1000000)⟩, ⟨areaIndex (0,4,7),true,(1898/15625)⟩, ⟨areaIndex (2,8,9),true,(75517/500000)⟩,
   ⟨areaIndex (3,8,9),true,(100167/1000000)⟩, ⟨areaIndex (0,5,8),true,(7667/62500)⟩, ⟨areaIndex (4,5,7),true,(59963/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 11, 73, 74, 24, 77],⟨areaIndex (2,3,7),true,(35559/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 74, 75, 17, 19],⟨areaIndex (3,4,7),false,(107881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 13, 75, 76, 78, 24, 23],⟨areaIndex (3,7,9),true,(158507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 7, 16, 70, 100, 98, 9],⟨areaIndex (0,5,8),true,(66153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[53, 65, 13, 71, 40, 11, 96],⟨areaIndex (0,7,8),true,(99699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[54, 66, 14, 72, 82, 80, 28],⟨areaIndex (2,5,8),true,(337287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[55, 67, 15, 73, 5, 80, 21],⟨areaIndex (2,7,8),true,(26751/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[56, 68, 16, 74, 19, 18, 36],⟨areaIndex (5,7,8),true,(36059/250000)⟩⟩,
   .regular ⟨.polynomial 29,[88, 12],⟨areaIndex (1,3,4),true,(349307/500000)⟩⟩, .regular ⟨.polynomial 30,[89, 1],⟨areaIndex (1,3,5),true,(372043/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 23],⟨areaIndex (2,3,5),true,(145689/200000)⟩⟩, .regular ⟨.polynomial 32,[111, 18, 85],⟨areaIndex (0,2,4),true,(19217/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(19217/62500)⟩, ⟨areaIndex (2,3,5),true,(145689/200000)⟩, ⟨areaIndex (1,3,5),true,(372043/500000)⟩,
   ⟨areaIndex (1,3,4),true,(349307/500000)⟩, ⟨areaIndex (5,7,8),true,(36059/250000)⟩, ⟨areaIndex (2,7,8),true,(26751/250000)⟩,
   ⟨areaIndex (2,5,8),true,(337287/1000000)⟩, ⟨areaIndex (0,7,8),true,(99699/1000000)⟩, ⟨areaIndex (0,5,8),true,(66153/500000)⟩,
   ⟨areaIndex (3,7,9),true,(158507/1000000)⟩, ⟨areaIndex (3,4,7),false,(107881/200000)⟩, ⟨areaIndex (2,3,7),true,(35559/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[112, 7, 5],⟨areaIndex (0,2,8),true,(299703/1000000)⟩⟩, .regular ⟨.polynomial 34,[113, 105, 28],⟨areaIndex (0,2,9),true,(29871/100000)⟩⟩,
   .regular ⟨.polynomial 35,[110, 10, 79],⟨areaIndex (0,3,5),true,(159153/500000)⟩⟩, .regular ⟨.polynomial 36,[104, 20, 89],⟨areaIndex (1,2,4),true,(152069/500000)⟩⟩,
   .regular ⟨.polynomial 37,[105, 96, 9],⟨areaIndex (1,2,8),true,(73251/250000)⟩⟩, .regular ⟨.polynomial 38,[102, 97, 30],⟨areaIndex (1,3,8),true,(300591/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 12, 83],⟨areaIndex (2,3,8),false,(476713/1000000)⟩⟩, .regular ⟨.polynomial 39,[93, 92, 30],⟨areaIndex (2,4,5),true,(152963/500000)⟩⟩,
   .regular ⟨.polynomial 40,[93, 13, 12],⟨areaIndex (2,5,8),true,(4303/12500)⟩⟩, .regular ⟨.polynomial 41,[94, 36, 50],⟨areaIndex (2,5,9),true,(12747/40000)⟩⟩,
   .regular ⟨.polynomial 42,[89, 31, 83],⟨areaIndex (3,4,9),true,(286167/1000000)⟩⟩, .regular ⟨.polynomial 43,[88, 36, 15],⟨areaIndex (3,5,7),true,(351827/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(351827/1000000)⟩, ⟨areaIndex (3,4,9),true,(286167/1000000)⟩, ⟨areaIndex (2,5,9),true,(12747/40000)⟩,
   ⟨areaIndex (2,5,8),true,(4303/12500)⟩, ⟨areaIndex (2,4,5),true,(152963/500000)⟩, ⟨areaIndex (2,3,8),false,(476713/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(300591/1000000)⟩, ⟨areaIndex (1,2,8),true,(73251/250000)⟩, ⟨areaIndex (1,2,4),true,(152069/500000)⟩,
   ⟨areaIndex (0,3,5),true,(159153/500000)⟩, ⟨areaIndex (0,2,9),true,(29871/100000)⟩, ⟨areaIndex (0,2,8),true,(299703/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[8, 65, 112, 15, 77],⟨areaIndex (1,2,3),true,(54547/500000)⟩⟩, .regular ⟨.polynomial 4,[16, 105, 110, 28, 25],⟨areaIndex (1,4,7),true,(69027/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 3, 17, 102, 42],⟨areaIndex (1,3,9),true,(33353/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 92, 9, 16, 81],⟨areaIndex (2,3,8),true,(28923/125000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 93, 10, 96, 82],⟨areaIndex (3,4,8),true,(11731/125000)⟩⟩, .regular ⟨.polynomial 45,[11, 6, 2, 0, 84],⟨areaIndex (3,8,9),true,(22037/200000)⟩⟩,
   .regular ⟨.polynomial 46,[132, 19, 15, 50, 84],⟨areaIndex (0,2,5),true,(6309/62500)⟩⟩, .regular ⟨.polynomial 7,[51, 96, 21, 10, 50],⟨areaIndex (1,5,8),true,(292783/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[106, 8, 105, 46, 33],⟨areaIndex (4,5,7),true,(1659/12500)⟩⟩, .regular ⟨.polynomial 10,[24, 125, 10, 35, 6, 40, 86],⟨areaIndex (0,3,7),true,(63633/500000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 114, 99, 123, 13, 119, 15],⟨areaIndex (1,5,7),true,(14213/62500)⟩⟩, .regular ⟨.polynomial 13,[25, 28, 100, 124, 17, 108, 80],⟨areaIndex (2,3,7),true,(47003/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(47003/250000)⟩, ⟨areaIndex (1,5,7),true,(14213/62500)⟩, ⟨areaIndex (0,3,7),true,(63633/500000)⟩,
   ⟨areaIndex (4,5,7),true,(1659/12500)⟩, ⟨areaIndex (1,5,8),true,(292783/1000000)⟩, ⟨areaIndex (0,2,5),true,(6309/62500)⟩,
   ⟨areaIndex (3,8,9),true,(22037/200000)⟩, ⟨areaIndex (3,4,8),true,(11731/125000)⟩, ⟨areaIndex (2,3,8),true,(28923/125000)⟩,
   ⟨areaIndex (1,3,9),true,(33353/250000)⟩, ⟨areaIndex (1,4,7),true,(69027/500000)⟩, ⟨areaIndex (1,2,3),true,(54547/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[24, 101, 66, 21, 23, 104, 55],⟨areaIndex (0,4,8),true,(104431/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 102, 67, 27, 20, 105, 56],⟨areaIndex (1,4,8),true,(19977/125000)⟩⟩,
   .regular ⟨.polynomial 16,[27, 99, 16, 9, 114, 100, 86],⟨areaIndex (2,4,8),true,(128857/1000000)⟩⟩, .regular ⟨.polynomial 50,[28, 131, 24, 54, 8, 36, 97],⟨areaIndex (5,7,9),true,(133087/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[108, 48, 20, 10, 29, 101, 56],⟨areaIndex (5,8,9),true,(80097/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 7, 126],⟨areaIndex (0,1,3),true,(334319/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[142, 8, 6],⟨areaIndex (0,2,3),true,(204139/500000)⟩⟩, .regular ⟨.polynomial 52,[139, 6, 14],⟨areaIndex (0,3,4),true,(291279/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[133, 18, 118],⟨areaIndex (1,2,4),true,(162027/500000)⟩⟩, .regular ⟨.polynomial 53,[99, 27, 110],⟨areaIndex (1,5,8),false,(29829/50000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 7, 17],⟨areaIndex (2,3,4),true,(454089/1000000)⟩⟩, .regular ⟨.polynomial 54,[121, 120, 14],⟨areaIndex (2,4,5),true,(996/3125)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(996/3125)⟩, ⟨areaIndex (2,3,4),true,(454089/1000000)⟩, ⟨areaIndex (1,5,8),false,(29829/50000)⟩,
   ⟨areaIndex (1,2,4),true,(162027/500000)⟩, ⟨areaIndex (0,3,4),true,(291279/1000000)⟩, ⟨areaIndex (0,2,3),true,(204139/500000)⟩,
   ⟨areaIndex (0,1,3),true,(334319/1000000)⟩, ⟨areaIndex (5,8,9),true,(80097/500000)⟩, ⟨areaIndex (5,7,9),true,(133087/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(128857/1000000)⟩, ⟨areaIndex (1,4,8),true,(19977/125000)⟩, ⟨areaIndex (0,4,8),true,(104431/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[121, 63, 8],⟨areaIndex (2,5,9),true,(338797/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 19, 110],⟨areaIndex (3,4,9),true,(297033/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[115, 20, 9],⟨areaIndex (3,5,9),true,(363379/1000000)⟩⟩, .support 55 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 68] ⟨areaIndex (1,2,5),true,(69883/500000)⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [35, 52] ⟨areaIndex (1,2,3),true,(128691/1000000)⟩, .regular ⟨.polynomial 27,[42],⟨areaIndex (3,4,5),false,(54311/200000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(545911/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(2129/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[116, 141, 22, 58, 42, 144, 132],⟨areaIndex (2,7,9),true,(114799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[116, 136, 149, 59, 13, 48, 7],⟨areaIndex (3,4,7),true,(168897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[117, 137, 150, 60, 154, 40, 28],⟨areaIndex (3,7,8),true,(118667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[116, 2, 151, 159, 44, 48, 8],⟨areaIndex (3,5,7),true,(379307/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(379307/1000000)⟩, ⟨areaIndex (3,7,8),true,(118667/1000000)⟩, ⟨areaIndex (3,4,7),true,(168897/500000)⟩,
   ⟨areaIndex (2,7,9),true,(114799/1000000)⟩, ⟨areaIndex (2,3,4),false,(2129/3125)⟩, ⟨areaIndex (2,4,5),false,(545911/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(54311/200000)⟩, ⟨areaIndex (1,2,3),true,(128691/1000000)⟩, ⟨areaIndex (1,2,5),true,(69883/500000)⟩,
   ⟨areaIndex (3,5,9),true,(363379/1000000)⟩, ⟨areaIndex (3,4,9),true,(297033/1000000)⟩, ⟨areaIndex (2,5,9),true,(338797/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[117, 3, 152, 160, 56, 39, 19],⟨areaIndex (5,7,8),true,(164443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[116, 32, 23, 43, 163, 46, 156],⟨areaIndex (0,5,8),true,(133263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[116, 2, 27, 147, 150, 138, 13],⟨areaIndex (2,7,9),true,(58043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[117, 128, 31, 45, 10, 52],⟨areaIndex (2,3,8),true,(29153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[118, 129, 32, 46, 19, 8, 16],⟨areaIndex (2,4,8),false,(283281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[119, 130, 33, 47, 13, 84],⟨areaIndex (2,5,8),false,(266671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[120, 131, 34, 48, 154, 142, 17],⟨areaIndex (2,8,9),true,(167617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[121, 132, 35, 49, 40, 16],⟨areaIndex (3,8,9),true,(122843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[68, 9, 148, 153, 171, 24, 31],⟨areaIndex (0,4,7),true,(67491/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[69, 10, 149, 154, 171, 54, 7],⟨areaIndex (0,5,7),true,(136051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[70, 11, 150, 155, 61, 32],⟨areaIndex (1,4,7),true,(3479/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[123, 31, 150, 36, 33, 133, 132],⟨areaIndex (4,7,8),true,(20427/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20427/200000)⟩, ⟨areaIndex (1,4,7),true,(3479/25000)⟩, ⟨areaIndex (0,5,7),true,(136051/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(67491/500000)⟩, ⟨areaIndex (3,8,9),true,(122843/1000000)⟩, ⟨areaIndex (2,8,9),true,(167617/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(266671/500000)⟩, ⟨areaIndex (2,4,8),false,(283281/1000000)⟩, ⟨areaIndex (2,3,8),true,(29153/125000)⟩,
   ⟨areaIndex (2,7,9),true,(58043/500000)⟩, ⟨areaIndex (0,5,8),true,(133263/1000000)⟩, ⟨areaIndex (5,7,8),true,(164443/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 43, 33, 8, 27, 63],⟨areaIndex (1,4,8),true,(88387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[17, 44, 34, 9, 17],⟨areaIndex (2,3,8),false,(18343/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 14, 147, 38, 178, 32, 176],⟨areaIndex (0,1,7),true,(117743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[94, 15, 148, 39, 94],⟨areaIndex (2,3,7),false,(434693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[95, 16, 149, 40, 28, 144],⟨areaIndex (4,5,7),true,(17853/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[96, 142, 56, 13, 24, 131],⟨areaIndex (1,3,8),false,(499641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[23, 1, 151, 152, 31, 67],⟨areaIndex (2,3,7),true,(201453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[24, 2, 152, 153, 23, 25],⟨areaIndex (3,4,7),false,(24771/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[25, 3, 153, 154, 156, 30, 29],⟨areaIndex (3,7,9),true,(173819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[15, 20, 74, 154, 7, 146],⟨areaIndex (3,7,8),false,(267951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 10, 23, 53, 67, 177, 12],⟨areaIndex (0,5,8),true,(147603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[132, 144, 15, 54, 40, 71, 69],⟨areaIndex (0,2,8),true,(314943/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(314943/1000000)⟩, ⟨areaIndex (0,5,8),true,(147603/1000000)⟩, ⟨areaIndex (3,7,8),false,(267951/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(173819/1000000)⟩, ⟨areaIndex (3,4,7),false,(24771/50000)⟩, ⟨areaIndex (2,3,7),true,(201453/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(499641/1000000)⟩, ⟨areaIndex (4,5,7),true,(17853/125000)⟩, ⟨areaIndex (2,3,7),false,(434693/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(117743/1000000)⟩, ⟨areaIndex (2,3,8),false,(18343/40000)⟩, ⟨areaIndex (1,4,8),true,(88387/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[133, 145, 16, 55, 73, 36, 35],⟨areaIndex (2,5,8),true,(18817/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[134, 146, 17, 56, 6, 159, 22],⟨areaIndex (2,7,8),true,(22131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[135, 147, 18, 57, 26, 9, 46],⟨areaIndex (5,7,8),true,(33561/200000)⟩⟩, .regular ⟨.polynomial 29,[167, 15],⟨areaIndex (1,3,4),true,(140397/200000)⟩⟩,
   .regular ⟨.polynomial 30,[168, 1],⟨areaIndex (1,3,5),true,(153531/200000)⟩⟩, .regular ⟨.polynomial 31,[3, 30],⟨areaIndex (2,3,5),true,(184043/250000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 56, 175],⟨areaIndex (0,1,3),true,(338009/1000000)⟩⟩, .regular ⟨.polynomial 58,[191, 57, 12],⟨areaIndex (0,2,3),true,(421719/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[192, 23, 166],⟨areaIndex (0,2,4),true,(160491/500000)⟩⟩, .regular ⟨.polynomial 34,[193, 185, 30],⟨areaIndex (0,2,9),true,(151043/500000)⟩⟩,
   .regular ⟨.polynomial 35,[190, 11, 159],⟨areaIndex (0,3,5),true,(333603/1000000)⟩⟩, .regular ⟨.polynomial 36,[184, 24, 169],⟨areaIndex (1,2,4),true,(8129/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(8129/25000)⟩, ⟨areaIndex (0,3,5),true,(333603/1000000)⟩, ⟨areaIndex (0,2,9),true,(151043/500000)⟩,
   ⟨areaIndex (0,2,4),true,(160491/500000)⟩, ⟨areaIndex (0,2,3),true,(421719/1000000)⟩, ⟨areaIndex (0,1,3),true,(338009/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(184043/250000)⟩, ⟨areaIndex (1,3,5),true,(153531/200000)⟩, ⟨areaIndex (1,3,4),true,(140397/200000)⟩,
   ⟨areaIndex (5,7,8),true,(33561/200000)⟩, ⟨areaIndex (2,7,8),true,(22131/200000)⟩, ⟨areaIndex (2,5,8),true,(18817/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[181, 176, 37],⟨areaIndex (1,3,8),true,(304667/1000000)⟩⟩, .regular ⟨.polynomial 59,[33, 58, 68],⟨areaIndex (2,3,4),true,(455929/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[117, 13, 163],⟨areaIndex (2,3,8),false,(21883/50000)⟩⟩, .regular ⟨.polynomial 39,[173, 172, 22],⟨areaIndex (2,4,5),true,(41103/125000)⟩⟩,
   .regular ⟨.polynomial 41,[173, 37, 60],⟨areaIndex (2,5,9),true,(342173/1000000)⟩⟩, .regular ⟨.polynomial 42,[72, 33, 162],⟨areaIndex (3,4,9),true,(309691/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[167, 43, 15],⟨areaIndex (3,5,7),true,(23717/62500)⟩⟩, .regular ⟨.polynomial 60,[168, 35, 62],⟨areaIndex (3,5,9),true,(376037/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 184, 189, 31, 26],⟨areaIndex (1,4,7),true,(81783/500000)⟩⟩, .regular ⟨.polynomial 61,[7, 178, 15, 179, 50],⟨areaIndex (2,3,7),true,(203083/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 4, 62, 182, 50],⟨areaIndex (0,3,9),true,(231463/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 5, 19, 183, 51],⟨areaIndex (1,3,9),true,(6173/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(6173/40000)⟩, ⟨areaIndex (0,3,9),true,(231463/1000000)⟩, ⟨areaIndex (2,3,7),true,(203083/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(81783/500000)⟩, ⟨areaIndex (3,5,9),true,(376037/1000000)⟩, ⟨areaIndex (3,5,7),true,(23717/62500)⟩,
   ⟨areaIndex (3,4,9),true,(309691/1000000)⟩, ⟨areaIndex (2,5,9),true,(342173/1000000)⟩, ⟨areaIndex (2,4,5),true,(41103/125000)⟩,
   ⟨areaIndex (2,3,8),false,(21883/50000)⟩, ⟨areaIndex (2,3,4),true,(455929/1000000)⟩, ⟨areaIndex (1,3,8),true,(304667/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 6,[55, 173, 11, 18, 162],⟨areaIndex (2,3,8),true,(1193/5000)⟩⟩, .regular ⟨.polynomial 44,[21, 174, 12, 177, 163],⟨areaIndex (3,4,8),true,(23637/250000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 0, 22, 71, 54],⟨areaIndex (1,4,8),true,(88949/500000)⟩⟩, .regular ⟨.polynomial 46,[213, 21, 16, 59, 165],⟨areaIndex (0,2,5),true,(14529/125000)⟩⟩,
   .regular ⟨.polynomial 64,[197, 26, 192, 6, 30],⟨areaIndex (1,2,7),true,(108891/1000000)⟩⟩, .regular ⟨.polynomial 47,[187, 10, 186, 55, 37],⟨areaIndex (4,5,7),true,(76727/500000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 175, 47, 4, 49],⟨areaIndex (3,8,9),true,(5371/40000)⟩⟩, .regular ⟨.polynomial 66,[34, 217, 207, 26, 8, 80, 167],⟨areaIndex (0,3,7),true,(72011/500000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 196, 181, 3, 31, 201, 17],⟨areaIndex (1,5,7),true,(12977/50000)⟩⟩, .regular ⟨.polynomial 67,[13, 4, 16, 202, 193, 0, 136],⟨areaIndex (1,7,9),true,(53421/500000)⟩⟩,
   .regular ⟨.polynomial 68,[23, 79, 183, 25, 214, 18, 62],⟨areaIndex (0,5,8),true,(151801/1000000)⟩⟩, .regular ⟨.polynomial 69,[30, 80, 184, 23, 22, 19, 63],⟨areaIndex (1,5,8),true,(33663/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(33663/100000)⟩, ⟨areaIndex (0,5,8),true,(151801/1000000)⟩, ⟨areaIndex (1,7,9),true,(53421/500000)⟩,
   ⟨areaIndex (1,5,7),true,(12977/50000)⟩, ⟨areaIndex (0,3,7),true,(72011/500000)⟩, ⟨areaIndex (3,8,9),true,(5371/40000)⟩,
   ⟨areaIndex (4,5,7),true,(76727/500000)⟩, ⟨areaIndex (1,2,7),true,(108891/1000000)⟩, ⟨areaIndex (0,2,5),true,(14529/125000)⟩,
   ⟨areaIndex (1,4,8),true,(88949/500000)⟩, ⟨areaIndex (3,4,8),true,(23637/250000)⟩, ⟨areaIndex (2,3,8),true,(1193/5000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[31, 34, 185, 7, 23, 193, 74],⟨areaIndex (2,3,7),true,(41371/200000)⟩⟩, .regular ⟨.polynomial 48,[28, 186, 82, 26, 37, 189, 140],⟨areaIndex (0,4,8),true,(112599/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[31, 8, 27, 17, 224, 64, 176],⟨areaIndex (0,4,7),true,(69609/500000)⟩⟩, .regular ⟨.polynomial 71,[31, 184, 199, 1, 29, 13, 58],⟨areaIndex (0,3,9),true,(138119/500000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 185, 23, 14, 200, 186, 172],⟨areaIndex (2,4,8),true,(33173/250000)⟩⟩, .regular ⟨.polynomial 50,[35, 217, 30, 62, 13, 44, 183],⟨areaIndex (5,7,9),true,(141733/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[194, 59, 26, 11, 36, 187, 70],⟨areaIndex (5,8,9),true,(94091/500000)⟩⟩, .regular ⟨.polynomial 72,[69, 60, 201, 12, 6, 188, 71],⟨areaIndex (7,8,9),true,(5187/40000)⟩⟩,
   .regular ⟨.polynomial 19,[53, 12, 213],⟨areaIndex (0,1,3),true,(70953/200000)⟩⟩, .regular ⟨.polynomial 51,[229, 13, 8],⟨areaIndex (0,2,3),true,(443877/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[230, 7, 204],⟨areaIndex (0,2,4),true,(162609/500000)⟩⟩, .regular ⟨.polynomial 52,[227, 9, 21],⟨areaIndex (0,3,4),true,(300147/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(300147/1000000)⟩, ⟨areaIndex (0,2,4),true,(162609/500000)⟩, ⟨areaIndex (0,2,3),true,(443877/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(70953/200000)⟩, ⟨areaIndex (7,8,9),true,(5187/40000)⟩, ⟨areaIndex (5,8,9),true,(94091/500000)⟩,
   ⟨areaIndex (5,7,9),true,(141733/1000000)⟩, ⟨areaIndex (2,4,8),true,(33173/250000)⟩, ⟨areaIndex (0,3,9),true,(138119/500000)⟩,
   ⟨areaIndex (0,4,7),true,(69609/500000)⟩, ⟨areaIndex (0,4,8),true,(112599/1000000)⟩, ⟨areaIndex (2,3,7),true,(41371/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 74,[228, 13, 197],⟨areaIndex (0,3,5),true,(337801/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 28, 207],⟨areaIndex (1,2,4),true,(365457/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[21, 214, 48],⟨areaIndex (1,2,8),true,(156273/500000)⟩⟩, .regular ⟨.polynomial 53,[189, 38, 200],⟨areaIndex (1,5,8),false,(74063/125000)⟩⟩,
   .regular ⟨.polynomial 76,[216, 18, 8],⟨areaIndex (1,8,9),true,(329517/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 12, 27],⟨areaIndex (2,3,4),true,(5823/12500)⟩⟩,
   .regular ⟨.polynomial 54,[212, 211, 24],⟨areaIndex (2,4,5),true,(169727/500000)⟩⟩, .regular ⟨.polynomial 23,[212, 76, 13],⟨areaIndex (2,5,9),true,(350819/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[30, 25, 201],⟨areaIndex (3,4,9),true,(321823/1000000)⟩⟩, .regular ⟨.polynomial 25,[206, 26, 14],⟨areaIndex (3,5,9),true,(415457/1000000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 87] ⟨areaIndex (1,2,5),true,(34087/200000)⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 65] ⟨areaIndex (1,2,3),true,(19987/125000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(19987/125000)⟩, ⟨areaIndex (1,2,5),true,(34087/200000)⟩, ⟨areaIndex (3,5,9),true,(415457/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(321823/1000000)⟩, ⟨areaIndex (2,5,9),true,(350819/1000000)⟩, ⟨areaIndex (2,4,5),true,(169727/500000)⟩,
   ⟨areaIndex (2,3,4),true,(5823/12500)⟩, ⟨areaIndex (1,8,9),true,(329517/1000000)⟩, ⟨areaIndex (1,5,8),false,(74063/125000)⟩,
   ⟨areaIndex (1,2,8),true,(156273/500000)⟩, ⟨areaIndex (1,2,4),true,(365457/1000000)⟩, ⟨areaIndex (0,3,5),true,(337801/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[54],⟨areaIndex (3,4,5),false,(65957/250000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(6677/12500)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(330273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[206, 29, 239, 72, 15, 59, 6],⟨areaIndex (3,4,7),true,(348333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[207, 30, 240, 73, 244, 51, 33],⟨areaIndex (3,7,8),true,(981/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[206, 86, 241, 249, 16, 59, 7],⟨areaIndex (3,5,7),true,(401591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[207, 87, 242, 250, 31, 65, 23],⟨areaIndex (5,7,8),true,(37353/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[207, 225, 46, 38, 14, 84, 212],⟨areaIndex (7,8,9),true,(3427/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[206, 2, 35, 237, 240, 228, 12],⟨areaIndex (2,7,9),true,(23443/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[207, 218, 33, 56, 9, 63],⟨areaIndex (2,3,8),true,(241531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[208, 219, 34, 57, 20, 7, 15],⟨areaIndex (2,4,8),false,(256489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[209, 220, 35, 58, 12, 174],⟨areaIndex (2,5,8),false,(65841/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(65841/125000)⟩, ⟨areaIndex (2,4,8),false,(256489/1000000)⟩, ⟨areaIndex (2,3,8),true,(241531/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23443/200000)⟩, ⟨areaIndex (7,8,9),true,(3427/25000)⟩, ⟨areaIndex (5,7,8),true,(37353/200000)⟩,
   ⟨areaIndex (3,5,7),true,(401591/1000000)⟩, ⟨areaIndex (3,7,8),true,(981/8000)⟩, ⟨areaIndex (3,4,7),true,(348333/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(330273/500000)⟩, ⟨areaIndex (2,4,5),false,(6677/12500)⟩, ⟨areaIndex (3,4,5),false,(65957/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[210, 221, 36, 59, 244, 232, 16],⟨areaIndex (2,8,9),true,(21541/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[211, 222, 37, 60, 49, 15],⟨areaIndex (3,8,9),true,(142327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[80, 9, 238, 243, 261, 26, 36],⟨areaIndex (0,4,7),true,(71587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[81, 10, 239, 244, 261, 26, 40],⟨areaIndex (0,5,7),true,(14951/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[82, 11, 240, 245, 72, 49],⟨areaIndex (1,4,7),true,(6551/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[213, 35, 43, 44, 50, 223, 222],⟨areaIndex (4,7,8),true,(105361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 52, 37, 8, 28, 74],⟨areaIndex (1,4,8),true,(96663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 53, 38, 9, 16],⟨areaIndex (2,3,8),false,(216653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[183, 14, 237, 43, 268, 35, 266],⟨areaIndex (0,1,7),true,(749/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[184, 15, 238, 44, 184],⟨areaIndex (2,3,7),false,(412409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[185, 16, 239, 45, 27, 234],⟨areaIndex (4,5,7),true,(31967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[186, 232, 82, 13, 23, 221],⟨areaIndex (1,3,8),false,(230699/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(230699/500000)⟩, ⟨areaIndex (4,5,7),true,(31967/200000)⟩, ⟨areaIndex (2,3,7),false,(412409/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(749/6250)⟩, ⟨areaIndex (2,3,8),false,(216653/500000)⟩, ⟨areaIndex (1,4,8),true,(96663/500000)⟩,
   ⟨areaIndex (4,7,8),true,(105361/1000000)⟩, ⟨areaIndex (1,4,7),true,(6551/40000)⟩, ⟨areaIndex (0,5,7),true,(14951/100000)⟩,
   ⟨areaIndex (0,4,7),true,(71587/500000)⟩, ⟨areaIndex (3,8,9),true,(142327/1000000)⟩, ⟨areaIndex (2,8,9),true,(21541/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[22, 1, 241, 242, 30, 78],⟨areaIndex (2,3,7),true,(52319/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[23, 2, 242, 243, 22, 24],⟨areaIndex (3,4,7),false,(476471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[24, 3, 243, 244, 246, 29, 28],⟨areaIndex (3,7,9),true,(9449/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[15, 20, 85, 244, 7, 236],⟨areaIndex (3,7,8),false,(49247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 10, 23, 62, 39, 267, 12],⟨areaIndex (0,5,8),true,(31669/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[222, 234, 15, 63, 43, 42, 79],⟨areaIndex (0,2,8),true,(32583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[223, 235, 16, 64, 84, 35, 34],⟨areaIndex (2,5,8),true,(98541/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[224, 236, 17, 65, 6, 249, 22],⟨areaIndex (2,7,8),true,(2797/25000)⟩⟩,
   .regular ⟨.polynomial 29,[256, 14],⟨areaIndex (1,3,4),true,(705211/1000000)⟩⟩, .regular ⟨.polynomial 30,[257, 26],⟨areaIndex (1,3,5),true,(157323/200000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 29],⟨areaIndex (2,3,5),true,(148271/200000)⟩⟩, .regular ⟨.polynomial 57,[14, 63, 264],⟨areaIndex (0,1,3),true,(178431/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(178431/500000)⟩, ⟨areaIndex (2,3,5),true,(148271/200000)⟩, ⟨areaIndex (1,3,5),true,(157323/200000)⟩,
   ⟨areaIndex (1,3,4),true,(705211/1000000)⟩, ⟨areaIndex (2,7,8),true,(2797/25000)⟩, ⟨areaIndex (2,5,8),true,(98541/250000)⟩,
   ⟨areaIndex (0,2,8),true,(32583/100000)⟩, ⟨areaIndex (0,5,8),true,(31669/200000)⟩, ⟨areaIndex (3,7,8),false,(49247/200000)⟩,
   ⟨areaIndex (3,7,9),true,(9449/50000)⟩, ⟨areaIndex (3,4,7),false,(476471/1000000)⟩, ⟨areaIndex (2,3,7),true,(52319/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[280, 64, 11],⟨areaIndex (0,2,3),true,(223149/500000)⟩⟩, .regular ⟨.polynomial 32,[281, 22, 255],⟨areaIndex (0,2,4),true,(164587/500000)⟩⟩,
   .regular ⟨.polynomial 34,[282, 274, 29],⟨areaIndex (0,2,9),true,(60643/200000)⟩⟩, .regular ⟨.polynomial 35,[279, 10, 248],⟨areaIndex (0,3,5),true,(68869/200000)⟩⟩,
   .regular ⟨.polynomial 36,[71, 23, 258],⟨areaIndex (1,2,4),true,(182833/500000)⟩⟩, .regular ⟨.polynomial 37,[72, 265, 9],⟨areaIndex (1,2,8),true,(313771/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[271, 266, 37],⟨areaIndex (1,3,8),true,(2469/8000)⟩⟩, .regular ⟨.polynomial 59,[33, 62, 77],⟨areaIndex (2,3,4),true,(468771/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[207, 13, 253],⟨areaIndex (2,3,8),false,(104959/250000)⟩⟩, .regular ⟨.polynomial 39,[263, 262, 22],⟨areaIndex (2,4,5),true,(69167/200000)⟩⟩,
   .regular ⟨.polynomial 41,[263, 37, 64],⟨areaIndex (2,5,9),true,(87987/250000)⟩⟩, .regular ⟨.polynomial 42,[81, 33, 252],⟨areaIndex (3,4,9),true,(2639/8000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(2639/8000)⟩, ⟨areaIndex (2,5,9),true,(87987/250000)⟩, ⟨areaIndex (2,4,5),true,(69167/200000)⟩,
   ⟨areaIndex (2,3,8),false,(104959/250000)⟩, ⟨areaIndex (2,3,4),true,(468771/1000000)⟩, ⟨areaIndex (1,3,8),true,(2469/8000)⟩,
   ⟨areaIndex (1,2,8),true,(313771/1000000)⟩, ⟨areaIndex (1,2,4),true,(182833/500000)⟩, ⟨areaIndex (0,3,5),true,(68869/200000)⟩,
   ⟨areaIndex (0,2,9),true,(60643/200000)⟩, ⟨areaIndex (0,2,4),true,(164587/500000)⟩, ⟨areaIndex (0,2,3),true,(223149/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[257, 43, 41],⟨areaIndex (3,5,7),true,(40239/100000)⟩⟩, .regular ⟨.polynomial 4,[16, 273, 278, 30, 25],⟨areaIndex (1,4,7),true,(18111/100000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 267, 15, 268, 48],⟨areaIndex (2,3,7),true,(210689/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 3, 18, 271, 48],⟨areaIndex (1,3,9),true,(8957/50000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 261, 9, 264, 250],⟨areaIndex (3,4,8),true,(47611/500000)⟩⟩, .regular ⟨.polynomial 63,[12, 0, 20, 72, 50],⟨areaIndex (1,4,8),true,(194377/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[283, 22, 278, 3, 26],⟨areaIndex (1,2,7),true,(12183/100000)⟩⟩, .regular ⟨.polynomial 77,[284, 47, 279, 28, 27],⟨areaIndex (1,7,9),true,(30787/250000)⟩⟩,
   .regular ⟨.polynomial 47,[274, 7, 273, 52, 34],⟨areaIndex (4,5,7),true,(169291/1000000)⟩⟩, .regular ⟨.polynomial 78,[15, 266, 14, 26, 65],⟨areaIndex (2,3,8),true,(127281/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 263, 45, 5, 47],⟨areaIndex (3,8,9),true,(78139/500000)⟩⟩, .regular ⟨.polynomial 66,[32, 305, 295, 25, 79, 86, 255],⟨areaIndex (0,3,7),true,(8343/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(8343/50000)⟩, ⟨areaIndex (3,8,9),true,(78139/500000)⟩, ⟨areaIndex (2,3,8),true,(127281/500000)⟩,
   ⟨areaIndex (4,5,7),true,(169291/1000000)⟩, ⟨areaIndex (1,7,9),true,(30787/250000)⟩, ⟨areaIndex (1,2,7),true,(12183/100000)⟩,
   ⟨areaIndex (1,4,8),true,(194377/1000000)⟩, ⟨areaIndex (3,4,8),true,(47611/500000)⟩, ⟨areaIndex (1,3,9),true,(8957/50000)⟩,
   ⟨areaIndex (2,3,7),true,(210689/1000000)⟩, ⟨areaIndex (1,4,7),true,(18111/100000)⟩, ⟨areaIndex (3,5,7),true,(40239/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[25, 284, 269, 5, 29, 289, 15],⟨areaIndex (1,5,7),true,(278521/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 80, 270, 23, 301, 15, 58],⟨areaIndex (0,5,8),true,(164209/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 81, 271, 21, 19, 16, 59],⟨areaIndex (1,5,8),true,(371083/1000000)⟩⟩, .regular ⟨.polynomial 79,[27, 280, 23, 8, 309, 12, 261],⟨areaIndex (0,2,7),true,(47837/500000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 32, 273, 9, 21, 281, 72],⟨areaIndex (2,3,7),true,(216097/1000000)⟩⟩, .regular ⟨.polynomial 48,[27, 274, 84, 25, 35, 277, 228],⟨areaIndex (0,4,8),true,(58769/500000)⟩⟩,
   .regular ⟨.polynomial 70,[30, 9, 26, 16, 312, 62, 264],⟨areaIndex (0,4,7),true,(156713/1000000)⟩⟩, .regular ⟨.polynomial 71,[30, 272, 287, 1, 28, 14, 56],⟨areaIndex (0,3,9),true,(317009/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 273, 21, 15, 288, 274, 260],⟨areaIndex (2,4,8),true,(33671/250000)⟩⟩, .regular ⟨.polynomial 17,[35, 305, 29, 13, 315, 42, 273],⟨areaIndex (5,7,9),true,(30341/200000)⟩⟩,
   .regular ⟨.polynomial 18,[282, 57, 24, 11, 35, 275, 67],⟨areaIndex (5,8,9),true,(10523/50000)⟩⟩, .regular ⟨.polynomial 72,[67, 58, 289, 12, 6, 276, 68],⟨areaIndex (7,8,9),true,(143303/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(143303/1000000)⟩, ⟨areaIndex (5,8,9),true,(10523/50000)⟩, ⟨areaIndex (5,7,9),true,(30341/200000)⟩,
   ⟨areaIndex (2,4,8),true,(33671/250000)⟩, ⟨areaIndex (0,3,9),true,(317009/1000000)⟩, ⟨areaIndex (0,4,7),true,(156713/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(58769/500000)⟩, ⟨areaIndex (2,3,7),true,(216097/1000000)⟩, ⟨areaIndex (0,2,7),true,(47837/500000)⟩,
   ⟨areaIndex (1,5,8),true,(371083/1000000)⟩, ⟨areaIndex (0,5,8),true,(164209/1000000)⟩, ⟨areaIndex (1,5,7),true,(278521/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[51, 12, 301],⟨areaIndex (0,1,3),true,(3797/10000)⟩⟩, .regular ⟨.polynomial 51,[9, 13, 8],⟨areaIndex (0,2,3),true,(478631/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[10, 7, 292],⟨areaIndex (0,2,4),true,(345387/1000000)⟩⟩, .regular ⟨.polynomial 80,[11, 311, 66],⟨areaIndex (0,2,9),true,(305889/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[316, 10, 23],⟨areaIndex (0,3,4),true,(1911/6250)⟩⟩, .regular ⟨.polynomial 74,[317, 15, 286],⟨areaIndex (0,3,5),true,(350209/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 28, 296],⟨areaIndex (1,2,4),true,(19797/50000)⟩⟩, .regular ⟨.polynomial 75,[24, 303, 47],⟨areaIndex (1,2,8),true,(32671/100000)⟩⟩,
   .regular ⟨.polynomial 53,[278, 37, 289],⟨areaIndex (1,5,8),false,(294273/500000)⟩⟩, .regular ⟨.polynomial 76,[305, 25, 9],⟨areaIndex (1,8,9),true,(359451/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 13, 29],⟨areaIndex (2,3,4),true,(121117/250000)⟩⟩, .regular ⟨.polynomial 81,[25, 52, 292],⟨areaIndex (2,3,5),true,(370863/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(370863/500000)⟩, ⟨areaIndex (2,3,4),true,(121117/250000)⟩, ⟨areaIndex (1,8,9),true,(359451/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(294273/500000)⟩, ⟨areaIndex (1,2,8),true,(32671/100000)⟩, ⟨areaIndex (1,2,4),true,(19797/50000)⟩,
   ⟨areaIndex (0,3,5),true,(350209/1000000)⟩, ⟨areaIndex (0,3,4),true,(1911/6250)⟩, ⟨areaIndex (0,2,9),true,(305889/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(345387/1000000)⟩, ⟨areaIndex (0,2,3),true,(478631/1000000)⟩, ⟨areaIndex (0,1,3),true,(3797/10000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[302, 301, 27],⟨areaIndex (2,4,5),true,(355291/1000000)⟩⟩, .regular ⟨.polynomial 23,[302, 76, 15],⟨areaIndex (2,5,9),true,(1131/3125)⟩⟩,
   .regular ⟨.polynomial 24,[33, 27, 291],⟨areaIndex (3,4,9),true,(689/2000)⟩⟩, .regular ⟨.polynomial 25,[296, 28, 16],⟨areaIndex (3,5,9),true,(229869/500000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,3),true,(35871/200000)⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (3,4,5),false,(129137/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(128883/250000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(644709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[295, 36, 328, 71, 15, 59, 5],⟨areaIndex (3,4,7),true,(356201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[296, 37, 329, 72, 333, 50, 34],⟨areaIndex (3,7,8),true,(31589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[295, 85, 330, 30, 16, 10, 6],⟨areaIndex (3,5,7),true,(208887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[296, 86, 331, 31, 33, 64, 24],⟨areaIndex (5,7,8),true,(1007/5000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(1007/5000)⟩, ⟨areaIndex (3,5,7),true,(208887/500000)⟩, ⟨areaIndex (3,7,8),true,(31589/250000)⟩,
   ⟨areaIndex (3,4,7),true,(356201/1000000)⟩, ⟨areaIndex (2,3,4),false,(644709/1000000)⟩, ⟨areaIndex (2,4,5),false,(128883/250000)⟩,
   ⟨areaIndex (3,4,5),false,(129137/500000)⟩, ⟨areaIndex (1,2,3),true,(35871/200000)⟩, ⟨areaIndex (3,5,9),true,(229869/500000)⟩,
   ⟨areaIndex (3,4,9),true,(689/2000)⟩, ⟨areaIndex (2,5,9),true,(1131/3125)⟩, ⟨areaIndex (2,4,5),true,(355291/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[296, 314, 46, 41, 14, 83, 301],⟨areaIndex (7,8,9),true,(71727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[295, 2, 36, 326, 329, 317, 11],⟨areaIndex (2,7,9),true,(118257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[296, 307, 35, 55, 19, 6, 13],⟨areaIndex (2,4,8),false,(2941/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[297, 308, 36, 56, 331, 319, 13],⟨areaIndex (2,8,9),true,(176819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[298, 309, 37, 57, 48, 12],⟨areaIndex (3,8,9),true,(4003/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[77, 7, 325, 330, 347, 23, 39],⟨areaIndex (0,5,7),true,(39799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[78, 8, 326, 331, 69, 48],⟨areaIndex (1,4,7),true,(90661/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[299, 33, 47, 42, 49, 309, 308],⟨areaIndex (4,7,8),true,(108799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 51, 35, 46, 25, 71],⟨areaIndex (1,4,8),true,(102901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 52, 36, 47, 13],⟨areaIndex (2,3,8),false,(414803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[269, 11, 323, 41, 354, 33, 352],⟨areaIndex (0,1,7),true,(122397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[270, 12, 324, 42, 270],⟨areaIndex (2,3,7),false,(198113/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(198113/500000)⟩, ⟨areaIndex (0,1,7),true,(122397/1000000)⟩, ⟨areaIndex (2,3,8),false,(414803/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(102901/500000)⟩, ⟨areaIndex (4,7,8),true,(108799/1000000)⟩, ⟨areaIndex (1,4,7),true,(90661/500000)⟩,
   ⟨areaIndex (0,5,7),true,(39799/250000)⟩, ⟨areaIndex (3,8,9),true,(4003/25000)⟩, ⟨areaIndex (2,8,9),true,(176819/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(2941/12500)⟩, ⟨areaIndex (2,7,9),true,(118257/1000000)⟩, ⟨areaIndex (7,8,9),true,(71727/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[271, 13, 325, 43, 23, 320],⟨areaIndex (4,5,7),true,(86593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[272, 318, 78, 51, 357, 36, 355],⟨areaIndex (0,1,8),true,(108797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[273, 319, 79, 52, 21, 308],⟨areaIndex (1,3,8),false,(54993/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[20, 2, 328, 329, 28, 27],⟨areaIndex (2,3,7),true,(553/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[21, 3, 329, 330, 20, 22],⟨areaIndex (3,4,7),false,(91739/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[22, 4, 330, 331, 276, 325],⟨areaIndex (3,5,7),false,(112597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[23, 5, 331, 332, 8, 61, 323],⟨areaIndex (3,7,8),false,(231191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[24, 6, 332, 333, 335, 28, 27],⟨areaIndex (3,7,9),true,(204527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 12, 22, 63, 38, 355, 14],⟨areaIndex (0,5,8),true,(167749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[310, 322, 16, 64, 43, 42, 41],⟨areaIndex (0,2,8),true,(6763/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[311, 323, 17, 65, 34, 33, 32],⟨areaIndex (2,5,8),true,(81597/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[312, 324, 18, 66, 7, 337, 21],⟨areaIndex (2,7,8),true,(28411/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(28411/250000)⟩, ⟨areaIndex (2,5,8),true,(81597/200000)⟩, ⟨areaIndex (0,2,8),true,(6763/20000)⟩,
   ⟨areaIndex (0,5,8),true,(167749/1000000)⟩, ⟨areaIndex (3,7,9),true,(204527/1000000)⟩, ⟨areaIndex (3,7,8),false,(231191/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(112597/200000)⟩, ⟨areaIndex (3,4,7),false,(91739/200000)⟩, ⟨areaIndex (2,3,7),true,(553/2500)⟩,
   ⟨areaIndex (1,3,8),false,(54993/125000)⟩, ⟨areaIndex (0,1,8),true,(108797/500000)⟩, ⟨areaIndex (4,5,7),true,(86593/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[344, 16],⟨areaIndex (1,3,4),true,(708649/1000000)⟩⟩, .regular ⟨.polynomial 30,[345, 25],⟨areaIndex (1,3,5),true,(641/800)⟩⟩,
   .regular ⟨.polynomial 57,[15, 62, 351],⟨areaIndex (0,1,3),true,(382257/1000000)⟩⟩, .regular ⟨.polynomial 58,[59, 63, 11],⟨areaIndex (0,2,3),true,(241867/500000)⟩⟩,
   .regular ⟨.polynomial 34,[60, 360, 26],⟨areaIndex (0,2,9),true,(306931/1000000)⟩⟩, .regular ⟨.polynomial 35,[365, 8, 334],⟨areaIndex (0,3,5),true,(353749/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[71, 23, 344],⟨areaIndex (1,2,4),true,(49519/125000)⟩⟩, .regular ⟨.polynomial 37,[72, 351, 7],⟨areaIndex (1,2,8),true,(164237/500000)⟩⟩,
   .regular ⟨.polynomial 38,[357, 352, 34],⟨areaIndex (1,3,8),true,(78089/250000)⟩⟩, .regular ⟨.polynomial 2,[71, 10, 338],⟨areaIndex (2,3,5),true,(755547/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[293, 11, 339],⟨areaIndex (2,3,8),false,(81203/200000)⟩⟩, .regular ⟨.polynomial 39,[349, 348, 22],⟨areaIndex (2,4,5),true,(179593/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(179593/500000)⟩, ⟨areaIndex (2,3,8),false,(81203/200000)⟩, ⟨areaIndex (2,3,5),true,(755547/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(78089/250000)⟩, ⟨areaIndex (1,2,8),true,(164237/500000)⟩, ⟨areaIndex (1,2,4),true,(49519/125000)⟩,
   ⟨areaIndex (0,3,5),true,(353749/1000000)⟩, ⟨areaIndex (0,2,9),true,(306931/1000000)⟩, ⟨areaIndex (0,2,3),true,(241867/500000)⟩,
   ⟨areaIndex (0,1,3),true,(382257/1000000)⟩, ⟨areaIndex (1,3,5),true,(641/800)⟩, ⟨areaIndex (1,3,4),true,(708649/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[349, 12, 36],⟨areaIndex (2,5,8),true,(102011/250000)⟩⟩, .regular ⟨.polynomial 41,[350, 35, 63],⟨areaIndex (2,5,9),true,(181481/500000)⟩⟩,
   .regular ⟨.polynomial 43,[343, 40, 38],⟨areaIndex (3,5,7),true,(105189/250000)⟩⟩, .regular ⟨.polynomial 82,[12, 359, 25, 364, 24],⟨areaIndex (0,1,7),true,(63401/500000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 360, 365, 31, 25],⟨areaIndex (1,4,7),true,(96653/500000)⟩⟩, .regular ⟨.polynomial 61,[54, 354, 7, 355, 46],⟨areaIndex (2,3,7),true,(223693/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 347, 9, 350, 336],⟨areaIndex (3,4,8),true,(11987/125000)⟩⟩, .regular ⟨.polynomial 83,[47, 331, 359, 351, 9],⟨areaIndex (3,4,9),false,(692487/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[19, 36, 3, 1, 27],⟨areaIndex (1,4,8),true,(208499/1000000)⟩⟩, .regular ⟨.polynomial 64,[370, 21, 365, 3, 26],⟨areaIndex (1,2,7),true,(67849/500000)⟩⟩,
   .regular ⟨.polynomial 77,[371, 45, 366, 26, 27],⟨areaIndex (1,7,9),true,(6999/50000)⟩⟩, .regular ⟨.polynomial 47,[361, 8, 360, 50, 35],⟨areaIndex (4,5,7),true,(182363/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(182363/1000000)⟩, ⟨areaIndex (1,7,9),true,(6999/50000)⟩, ⟨areaIndex (1,2,7),true,(67849/500000)⟩,
   ⟨areaIndex (1,4,8),true,(208499/1000000)⟩, ⟨areaIndex (3,4,9),false,(692487/1000000)⟩, ⟨areaIndex (3,4,8),true,(11987/125000)⟩,
   ⟨areaIndex (2,3,7),true,(223693/1000000)⟩, ⟨areaIndex (1,4,7),true,(96653/500000)⟩, ⟨areaIndex (0,1,7),true,(63401/500000)⟩,
   ⟨areaIndex (3,5,7),true,(105189/250000)⟩, ⟨areaIndex (2,5,9),true,(181481/500000)⟩, ⟨areaIndex (2,5,8),true,(102011/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 78,[16, 353, 15, 11, 63],⟨areaIndex (2,3,8),true,(268463/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 350, 45, 6, 46],⟨areaIndex (3,8,9),true,(22273/125000)⟩⟩,
   .regular ⟨.polynomial 66,[30, 392, 382, 24, 78, 85, 342],⟨areaIndex (0,3,7),true,(46699/250000)⟩⟩, .regular ⟨.polynomial 12,[17, 371, 356, 5, 14, 376, 16],⟨areaIndex (1,5,7),true,(297609/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 79, 357, 73, 388, 16, 56],⟨areaIndex (0,5,8),true,(35107/200000)⟩⟩, .regular ⟨.polynomial 69,[27, 80, 358, 22, 20, 17, 57],⟨areaIndex (1,5,8),true,(199277/500000)⟩⟩,
   .regular ⟨.polynomial 79,[27, 367, 24, 8, 396, 12, 348],⟨areaIndex (0,2,7),true,(6587/62500)⟩⟩, .regular ⟨.polynomial 13,[29, 31, 360, 9, 22, 368, 70],⟨areaIndex (2,3,7),true,(45103/200000)⟩⟩,
   .regular ⟨.polynomial 48,[77, 361, 83, 26, 34, 364, 315],⟨areaIndex (0,4,8),true,(15327/125000)⟩⟩, .regular ⟨.polynomial 70,[30, 9, 27, 16, 399, 60, 351],⟨areaIndex (0,4,7),true,(172917/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[30, 359, 374, 1, 29, 15, 55],⟨areaIndex (0,3,9),true,(364773/1000000)⟩⟩, .regular ⟨.polynomial 85,[29, 51, 53, 16, 8, 361, 41],⟨areaIndex (0,4,8),true,(1974/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1974/15625)⟩, ⟨areaIndex (0,3,9),true,(364773/1000000)⟩, ⟨areaIndex (0,4,7),true,(172917/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(15327/125000)⟩, ⟨areaIndex (2,3,7),true,(45103/200000)⟩, ⟨areaIndex (0,2,7),true,(6587/62500)⟩,
   ⟨areaIndex (1,5,8),true,(199277/500000)⟩, ⟨areaIndex (0,5,8),true,(35107/200000)⟩, ⟨areaIndex (1,5,7),true,(297609/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(46699/250000)⟩, ⟨areaIndex (3,8,9),true,(22273/125000)⟩, ⟨areaIndex (2,3,8),true,(268463/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 16,[26, 361, 22, 17, 376, 362, 348],⟨areaIndex (2,4,8),true,(137851/1000000)⟩⟩, .regular ⟨.polynomial 17,[35, 393, 31, 14, 403, 41, 361],⟨areaIndex (5,7,9),true,(2547/15625)⟩⟩,
   .regular ⟨.polynomial 18,[370, 58, 26, 12, 28, 363, 66],⟨areaIndex (5,8,9),true,(116883/500000)⟩⟩, .regular ⟨.polynomial 72,[66, 59, 377, 13, 7, 364, 67],⟨areaIndex (7,8,9),true,(77963/500000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 13, 389],⟨areaIndex (0,1,3),true,(203299/500000)⟩⟩, .regular ⟨.polynomial 73,[10, 7, 379],⟨areaIndex (0,2,4),true,(371309/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[402, 6, 23],⟨areaIndex (0,3,4),true,(9851/31250)⟩⟩, .regular ⟨.polynomial 74,[403, 14, 372],⟨areaIndex (0,3,5),true,(72307/200000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 27, 382],⟨areaIndex (1,2,4),true,(105501/250000)⟩⟩, .regular ⟨.polynomial 75,[23, 389, 45],⟨areaIndex (1,2,8),true,(171171/500000)⟩⟩,
   .regular ⟨.polynomial 53,[364, 37, 375],⟨areaIndex (1,5,8),false,(116963/200000)⟩⟩, .regular ⟨.polynomial 22,[22, 10, 28],⟨areaIndex (2,3,4),true,(50221/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(50221/100000)⟩, ⟨areaIndex (1,5,8),false,(116963/200000)⟩, ⟨areaIndex (1,2,8),true,(171171/500000)⟩,
   ⟨areaIndex (1,2,4),true,(105501/250000)⟩, ⟨areaIndex (0,3,5),true,(72307/200000)⟩, ⟨areaIndex (0,3,4),true,(9851/31250)⟩,
   ⟨areaIndex (0,2,4),true,(371309/1000000)⟩, ⟨areaIndex (0,1,3),true,(203299/500000)⟩, ⟨areaIndex (7,8,9),true,(77963/500000)⟩,
   ⟨areaIndex (5,8,9),true,(116883/500000)⟩, ⟨areaIndex (5,7,9),true,(2547/15625)⟩, ⟨areaIndex (2,4,8),true,(137851/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 81,[23, 35, 377],⟨areaIndex (2,3,5),true,(769507/1000000)⟩⟩, .regular ⟨.polynomial 54,[387, 386, 25],⟨areaIndex (2,4,5),true,(368363/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[387, 72, 12],⟨areaIndex (2,5,9),true,(74853/200000)⟩⟩, .regular ⟨.polynomial 24,[32, 25, 376],⟨areaIndex (3,4,9),true,(9177/25000)⟩⟩,
   .regular ⟨.polynomial 25,[381, 26, 13],⟨areaIndex (3,5,9),true,(10099/20000)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 62] ⟨areaIndex (1,2,3),true,(48779/250000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (3,4,5),false,(230493/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(49779/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(631637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[380, 34, 413, 41, 14, 56, 5],⟨areaIndex (3,4,7),true,(11479/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[381, 35, 414, 42, 418, 49, 32],⟨areaIndex (3,7,8),true,(130659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[380, 81, 415, 28, 15, 10, 6],⟨areaIndex (3,5,7),true,(13687/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(13687/31250)⟩, ⟨areaIndex (3,7,8),true,(130659/1000000)⟩, ⟨areaIndex (3,4,7),true,(11479/31250)⟩,
   ⟨areaIndex (2,3,4),false,(631637/1000000)⟩, ⟨areaIndex (2,4,5),false,(49779/100000)⟩, ⟨areaIndex (3,4,5),false,(230493/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(48779/250000)⟩, ⟨areaIndex (3,5,9),true,(10099/20000)⟩, ⟨areaIndex (3,4,9),true,(9177/25000)⟩,
   ⟨areaIndex (2,5,9),true,(74853/200000)⟩, ⟨areaIndex (2,4,5),true,(368363/1000000)⟩, ⟨areaIndex (2,3,5),true,(769507/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[381, 82, 416, 29, 31, 47, 21],⟨areaIndex (5,7,8),true,(43107/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[379, 1, 33, 410, 413, 401, 10],⟨areaIndex (2,7,9),true,(119417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[380, 391, 32, 53, 17, 5, 12],⟨areaIndex (2,4,8),false,(217219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[381, 392, 33, 54, 415, 403, 12],⟨areaIndex (2,8,9),true,(90863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, false⟩,[73, 5, 408, 413, 23, 74],⟨areaIndex (0,1,7),true,(32987/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[74, 6, 409, 414, 431, 21, 36],⟨areaIndex (0,5,7),true,(41803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[75, 7, 410, 415, 65, 45],⟨areaIndex (1,4,7),true,(48469/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[383, 29, 44, 39, 46, 393, 392],⟨areaIndex (4,7,8),true,(112341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 49, 31, 43, 11],⟨areaIndex (2,3,8),false,(39789/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[352, 9, 406, 37, 352],⟨areaIndex (2,3,7),false,(23501/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[353, 10, 407, 38, 20, 402],⟨areaIndex (4,5,7),true,(37483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[354, 400, 58, 46, 439, 30, 437],⟨areaIndex (0,1,8),true,(117041/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(117041/500000)⟩, ⟨areaIndex (4,5,7),true,(37483/200000)⟩, ⟨areaIndex (2,3,7),false,(23501/62500)⟩,
   ⟨areaIndex (2,3,8),false,(39789/100000)⟩, ⟨areaIndex (4,7,8),true,(112341/1000000)⟩, ⟨areaIndex (1,4,7),true,(48469/250000)⟩,
   ⟨areaIndex (0,5,7),true,(41803/250000)⟩, ⟨areaIndex (0,1,7),true,(32987/250000)⟩, ⟨areaIndex (2,8,9),true,(90863/500000)⟩,
   ⟨areaIndex (2,4,8),false,(217219/1000000)⟩, ⟨areaIndex (2,7,9),true,(119417/1000000)⟩, ⟨areaIndex (5,7,8),true,(43107/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[355, 401, 59, 47, 18, 390],⟨areaIndex (1,3,8),false,(52897/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[17, 2, 410, 411, 395, 30, 29],⟨areaIndex (0,3,7),false,(436541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 3, 411, 412, 26, 25],⟨areaIndex (2,3,7),true,(237589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 4, 412, 413, 18, 20],⟨areaIndex (3,4,7),false,(438687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 5, 413, 414, 359, 408],⟨areaIndex (3,5,7),false,(137681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[21, 6, 414, 415, 8, 58, 406],⟨areaIndex (3,7,8),false,(26741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[22, 7, 415, 416, 418, 26, 25],⟨areaIndex (3,7,9),true,(13823/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[23, 8, 416, 417, 23],⟨areaIndex (4,5,7),false,(31179/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 12, 21, 61, 36, 439, 14],⟨areaIndex (0,5,8),true,(17799/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 13, 22, 62, 80, 14],⟨areaIndex (1,4,8),true,(111927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[62, 407, 56, 63, 33, 32, 31],⟨areaIndex (2,5,8),true,(423053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[63, 408, 57, 64, 8, 421, 21],⟨areaIndex (2,7,8),true,(29019/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(29019/250000)⟩, ⟨areaIndex (2,5,8),true,(423053/1000000)⟩, ⟨areaIndex (1,4,8),true,(111927/500000)⟩,
   ⟨areaIndex (0,5,8),true,(17799/100000)⟩, ⟨areaIndex (4,5,7),false,(31179/100000)⟩, ⟨areaIndex (3,7,9),true,(13823/62500)⟩,
   ⟨areaIndex (3,7,8),false,(26741/125000)⟩, ⟨areaIndex (3,5,7),false,(137681/250000)⟩, ⟨areaIndex (3,4,7),false,(438687/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(237589/1000000)⟩, ⟨areaIndex (0,3,7),false,(436541/1000000)⟩, ⟨areaIndex (1,3,8),false,(52897/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 29,[428, 16],⟨areaIndex (1,3,4),true,(712191/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 58, 434],⟨areaIndex (0,1,3),true,(12867/31250)⟩⟩,
   .regular ⟨.polynomial 35,[446, 5, 415],⟨areaIndex (0,3,5),true,(36399/100000)⟩⟩, .regular ⟨.polynomial 36,[65, 20, 425],⟨areaIndex (1,2,4),true,(211287/500000)⟩⟩,
   .regular ⟨.polynomial 37,[66, 432, 4],⟨areaIndex (1,2,8),true,(172387/500000)⟩⟩, .regular ⟨.polynomial 86,[438, 61, 29],⟨areaIndex (1,3,5),true,(828593/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[439, 434, 31],⟨areaIndex (1,3,8),true,(316659/1000000)⟩⟩, .regular ⟨.polynomial 2,[66, 8, 420],⟨areaIndex (2,3,5),true,(196129/250000)⟩⟩,
   .regular ⟨.polynomial 2,[375, 9, 421],⟨areaIndex (2,3,8),false,(390947/1000000)⟩⟩, .regular ⟨.polynomial 39,[431, 430, 22],⟨areaIndex (2,4,5),true,(74683/200000)⟩⟩,
   .regular ⟨.polynomial 40,[431, 10, 33],⟨areaIndex (2,5,8),true,(424611/1000000)⟩⟩, .regular ⟨.polynomial 41,[432, 33, 57],⟨areaIndex (2,5,9),true,(15017/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(15017/40000)⟩, ⟨areaIndex (2,5,8),true,(424611/1000000)⟩, ⟨areaIndex (2,4,5),true,(74683/200000)⟩,
   ⟨areaIndex (2,3,8),false,(390947/1000000)⟩, ⟨areaIndex (2,3,5),true,(196129/250000)⟩, ⟨areaIndex (1,3,8),true,(316659/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(828593/1000000)⟩, ⟨areaIndex (1,2,8),true,(172387/500000)⟩, ⟨areaIndex (1,2,4),true,(211287/500000)⟩,
   ⟨areaIndex (0,3,5),true,(36399/100000)⟩, ⟨areaIndex (0,1,3),true,(12867/31250)⟩, ⟨areaIndex (1,3,4),true,(712191/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[425, 37, 35],⟨areaIndex (3,5,7),true,(219597/500000)⟩⟩, .regular ⟨.polynomial 82,[11, 441, 25, 446, 24],⟨areaIndex (0,1,7),true,(141931/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 442, 447, 16, 25],⟨areaIndex (1,4,7),true,(205711/1000000)⟩⟩, .regular ⟨.polynomial 61,[51, 436, 7, 437, 43],⟨areaIndex (2,3,7),true,(240393/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 429, 9, 432, 418],⟨areaIndex (3,4,8),true,(12079/125000)⟩⟩, .regular ⟨.polynomial 83,[44, 413, 441, 433, 9],⟨areaIndex (3,4,9),false,(65317/100000)⟩⟩,
   .regular ⟨.polynomial 84,[17, 34, 3, 1, 26],⟨areaIndex (1,4,8),true,(113847/500000)⟩⟩, .regular ⟨.polynomial 87,[37, 24, 459, 6, 29],⟨areaIndex (5,7,9),true,(178281/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[453, 20, 448, 4, 26],⟨areaIndex (1,2,7),true,(77483/500000)⟩⟩, .regular ⟨.polynomial 88,[454, 37, 449, 47, 27],⟨areaIndex (1,4,7),true,(52131/250000)⟩⟩,
   .regular ⟨.polynomial 77,[455, 66, 450, 27, 28],⟨areaIndex (1,7,9),true,(40983/250000)⟩⟩, .regular ⟨.polynomial 47,[445, 10, 444, 49, 27],⟨areaIndex (2,3,7),true,(240567/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(240567/1000000)⟩, ⟨areaIndex (1,7,9),true,(40983/250000)⟩, ⟨areaIndex (1,4,7),true,(52131/250000)⟩,
   ⟨areaIndex (1,2,7),true,(77483/500000)⟩, ⟨areaIndex (5,7,9),true,(178281/1000000)⟩, ⟨areaIndex (1,4,8),true,(113847/500000)⟩,
   ⟨areaIndex (3,4,9),false,(65317/100000)⟩, ⟨areaIndex (3,4,8),true,(12079/125000)⟩, ⟨areaIndex (2,3,7),true,(240393/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(205711/1000000)⟩, ⟨areaIndex (0,1,7),true,(141931/1000000)⟩, ⟨areaIndex (3,5,7),true,(219597/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 47,[446, 11, 445, 50, 38],⟨areaIndex (4,5,7),true,(199477/1000000)⟩⟩, .regular ⟨.polynomial 78,[20, 438, 18, 14, 62],⟨areaIndex (2,3,8),true,(284741/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 435, 46, 9, 47],⟨areaIndex (3,8,9),true,(202751/1000000)⟩⟩, .regular ⟨.polynomial 89,[16, 436, 47, 437, 48],⟨areaIndex (5,8,9),true,(64899/250000)⟩⟩,
   .regular ⟨.polynomial 66,[33, 478, 468, 22, 77, 84, 428],⟨areaIndex (0,3,7),true,(105909/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 457, 442, 8, 18, 462, 20],⟨areaIndex (1,5,7),true,(64899/200000)⟩⟩,
   .regular ⟨.polynomial 68,[27, 77, 443, 72, 474, 20, 57],⟨areaIndex (0,5,8),true,(189089/1000000)⟩⟩, .regular ⟨.polynomial 69,[25, 78, 444, 27, 24, 21, 58],⟨areaIndex (1,5,8),true,(215129/500000)⟩⟩,
   .regular ⟨.polynomial 79,[30, 453, 29, 11, 482, 8, 434],⟨areaIndex (0,2,7),true,(118233/1000000)⟩⟩, .regular ⟨.polynomial 85,[30, 49, 51, 16, 4, 443, 40],⟨areaIndex (0,4,8),true,(69679/500000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 443, 22, 17, 458, 444, 55],⟨areaIndex (3,5,9),true,(54271/100000)⟩⟩, .regular ⟨.polynomial 16,[27, 444, 23, 18, 459, 445, 431],⟨areaIndex (2,4,8),true,(142901/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(142901/1000000)⟩, ⟨areaIndex (3,5,9),true,(54271/100000)⟩, ⟨areaIndex (0,4,8),true,(69679/500000)⟩,
   ⟨areaIndex (0,2,7),true,(118233/1000000)⟩, ⟨areaIndex (1,5,8),true,(215129/500000)⟩, ⟨areaIndex (0,5,8),true,(189089/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(64899/200000)⟩, ⟨areaIndex (0,3,7),true,(105909/500000)⟩, ⟨areaIndex (5,8,9),true,(64899/250000)⟩,
   ⟨areaIndex (3,8,9),true,(202751/1000000)⟩, ⟨areaIndex (2,3,8),true,(284741/1000000)⟩, ⟨areaIndex (4,5,7),true,(199477/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 90,[72, 16, 68, 457, 460, 11, 43],⟨areaIndex (2,4,9),true,(258249/1000000)⟩⟩, .regular ⟨.polynomial 91,[470, 9, 465, 2, 30, 17, 437],⟨areaIndex (3,7,8),true,(16831/125000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 478, 35, 15, 488, 43, 446],⟨areaIndex (5,7,9),true,(179237/1000000)⟩⟩, .regular ⟨.polynomial 18,[455, 59, 29, 12, 31, 448, 66],⟨areaIndex (5,8,9),true,(262129/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[484, 6, 23],⟨areaIndex (0,3,4),true,(32899/100000)⟩⟩, .regular ⟨.polynomial 74,[485, 10, 454],⟨areaIndex (0,3,5),true,(375089/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 20, 464],⟨areaIndex (1,2,4),true,(45649/100000)⟩⟩, .regular ⟨.polynomial 92,[476, 471, 5],⟨areaIndex (1,3,8),true,(40081/125000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 8, 27],⟨areaIndex (2,3,4),true,(262137/500000)⟩⟩, .regular ⟨.polynomial 81,[19, 34, 458],⟨areaIndex (2,3,5),true,(50147/62500)⟩⟩,
   .regular ⟨.polynomial 54,[468, 467, 21],⟨areaIndex (2,4,5),true,(385477/1000000)⟩⟩, .regular ⟨.polynomial 23,[468, 69, 8],⟨areaIndex (2,5,9),true,(195827/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(195827/500000)⟩, ⟨areaIndex (2,4,5),true,(385477/1000000)⟩, ⟨areaIndex (2,3,5),true,(50147/62500)⟩,
   ⟨areaIndex (2,3,4),true,(262137/500000)⟩, ⟨areaIndex (1,3,8),true,(40081/125000)⟩, ⟨areaIndex (1,2,4),true,(45649/100000)⟩,
   ⟨areaIndex (0,3,5),true,(375089/1000000)⟩, ⟨areaIndex (0,3,4),true,(32899/100000)⟩, ⟨areaIndex (5,8,9),true,(262129/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(179237/1000000)⟩, ⟨areaIndex (3,7,8),true,(16831/125000)⟩, ⟨areaIndex (2,4,9),true,(258249/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 24,[31, 21, 457],⟨areaIndex (3,4,9),true,(392383/1000000)⟩⟩, .regular ⟨.polynomial 25,[462, 22, 9],⟨areaIndex (3,5,9),true,(13947/25000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(237863/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(614523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[459, 29, 492, 38, 11, 51, 3],⟨areaIndex (3,4,7),true,(382863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[458, 75, 493, 20, 11, 7, 3],⟨areaIndex (3,5,7),true,(92697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[459, 76, 494, 21, 498, 28, 27],⟨areaIndex (3,7,8),true,(8587/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[460, 77, 495, 22, 24, 44, 15],⟨areaIndex (5,7,8),true,(233093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[458, 469, 24, 12, 13, 4, 9],⟨areaIndex (2,4,8),false,(190099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[459, 470, 25, 13, 493, 481, 9],⟨areaIndex (2,8,9),true,(189713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[460, 471, 26, 14, 57, 474],⟨areaIndex (3,4,8),true,(97007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[70, 4, 487, 492, 509, 17, 28],⟨areaIndex (0,5,7),true,(17611/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(17611/100000)⟩, ⟨areaIndex (3,4,8),true,(97007/1000000)⟩, ⟨areaIndex (2,8,9),true,(189713/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(190099/1000000)⟩, ⟨areaIndex (5,7,8),true,(233093/1000000)⟩, ⟨areaIndex (3,7,8),true,(8587/62500)⟩,
   ⟨areaIndex (3,5,7),true,(92697/200000)⟩, ⟨areaIndex (3,4,7),true,(382863/1000000)⟩, ⟨areaIndex (2,3,4),false,(614523/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(237863/500000)⟩, ⟨areaIndex (3,5,9),true,(13947/25000)⟩, ⟨areaIndex (3,4,9),true,(392383/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[460, 21, 37, 30, 41, 470, 469],⟨areaIndex (4,7,8),true,(117801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 2, 25, 35, 9],⟨areaIndex (2,3,8),false,(74923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[429, 8, 483, 38, 429],⟨areaIndex (2,3,7),false,(70103/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[430, 9, 484, 39, 16, 479],⟨areaIndex (4,5,7),true,(206517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[13, 0, 485, 486, 470, 23, 22],⟨areaIndex (0,3,7),false,(409761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 1, 486, 487, 20, 19],⟨areaIndex (2,3,7),true,(259343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[15, 2, 487, 488, 29, 18],⟨areaIndex (2,7,9),true,(127049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[16, 3, 488, 489, 5, 8, 480],⟨areaIndex (3,7,8),false,(191003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 4, 489, 490, 492, 19, 18],⟨areaIndex (3,7,9),true,(121203/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[51, 478, 42, 10, 23, 22, 21],⟨areaIndex (2,5,8),true,(1783/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[52, 479, 43, 11, 4, 492, 3],⟨areaIndex (2,7,8),true,(121741/1000000)⟩⟩, .regular ⟨.polynomial 29,[499, 10],⟨areaIndex (1,3,4),true,(717651/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(717651/1000000)⟩, ⟨areaIndex (2,7,8),true,(121741/1000000)⟩, ⟨areaIndex (2,5,8),true,(1783/4000)⟩,
   ⟨areaIndex (3,7,9),true,(121203/500000)⟩, ⟨areaIndex (3,7,8),false,(191003/1000000)⟩, ⟨areaIndex (2,7,9),true,(127049/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(259343/1000000)⟩, ⟨areaIndex (0,3,7),false,(409761/1000000)⟩, ⟨areaIndex (4,5,7),true,(206517/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(70103/200000)⟩, ⟨areaIndex (2,3,8),false,(74923/200000)⟩, ⟨areaIndex (4,7,8),true,(117801/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 37,[51, 500, 1],⟨areaIndex (1,2,8),true,(369707/1000000)⟩⟩, .regular ⟨.polynomial 38,[506, 501, 18],⟨areaIndex (1,3,8),true,(5053/15625)⟩⟩,
   .regular ⟨.polynomial 59,[48, 38, 15],⟨areaIndex (2,3,4),true,(524649/1000000)⟩⟩, .regular ⟨.polynomial 2,[49, 5, 488],⟨areaIndex (2,3,5),true,(823491/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[443, 6, 489],⟨areaIndex (2,3,8),false,(1473/4000)⟩⟩, .regular ⟨.polynomial 40,[498, 6, 21],⟨areaIndex (2,5,8),true,(223917/500000)⟩⟩,
   .regular ⟨.polynomial 41,[499, 11, 39],⟨areaIndex (2,5,9),true,(199643/500000)⟩⟩, .regular ⟨.polynomial 61,[4, 500, 3, 501, 28],⟨areaIndex (2,3,7),true,(65887/250000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 493, 6, 496, 482],⟨areaIndex (3,4,8),true,(48889/500000)⟩⟩, .regular ⟨.polynomial 87,[21, 12, 521, 27, 16],⟨areaIndex (5,7,9),true,(6543/31250)⟩⟩,
   .regular ⟨.polynomial 64,[515, 11, 510, 2, 14],⟨areaIndex (1,2,7),true,(93799/500000)⟩⟩, .regular ⟨.polynomial 88,[516, 22, 511, 30, 15],⟨areaIndex (1,4,7),true,(121887/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(121887/500000)⟩, ⟨areaIndex (1,2,7),true,(93799/500000)⟩, ⟨areaIndex (5,7,9),true,(6543/31250)⟩,
   ⟨areaIndex (3,4,8),true,(48889/500000)⟩, ⟨areaIndex (2,3,7),true,(65887/250000)⟩, ⟨areaIndex (2,5,9),true,(199643/500000)⟩,
   ⟨areaIndex (2,5,8),true,(223917/500000)⟩, ⟨areaIndex (2,3,8),false,(1473/4000)⟩, ⟨areaIndex (2,3,5),true,(823491/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(524649/1000000)⟩, ⟨areaIndex (1,3,8),true,(5053/15625)⟩, ⟨areaIndex (1,2,8),true,(369707/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 47,[506, 30, 505, 31, 21],⟨areaIndex (4,5,7),true,(56139/250000)⟩⟩, .regular ⟨.polynomial 78,[12, 498, 11, 7, 8],⟨areaIndex (1,5,8),true,(486649/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[8, 495, 28, 496, 29],⟨areaIndex (5,8,9),true,(311899/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 496, 8, 6, 511, 497, 30],⟨areaIndex (3,5,9),true,(326869/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 497, 9, 7, 512, 498, 484],⟨areaIndex (2,4,8),true,(37661/250000)⟩⟩, .regular ⟨.polynomial 91,[522, 2, 517, 1, 15, 7, 489],⟨areaIndex (3,7,8),true,(20227/125000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 6, 512],⟨areaIndex (1,2,4),true,(131093/250000)⟩⟩, .regular ⟨.polynomial 92,[524, 519, 1],⟨areaIndex (1,3,8),true,(43477/125000)⟩⟩,
   .regular ⟨.polynomial 54,[514, 513, 7],⟨areaIndex (2,4,5),true,(102639/250000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,3,4),false,(147361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[496, 507, 8, 2, 3, 0, 1],⟨areaIndex (2,4,8),false,(66781/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(66781/500000)⟩, ⟨areaIndex (2,3,4),false,(147361/250000)⟩, ⟨areaIndex (2,4,5),true,(102639/250000)⟩,
   ⟨areaIndex (1,3,8),true,(43477/125000)⟩, ⟨areaIndex (1,2,4),true,(131093/250000)⟩, ⟨areaIndex (3,7,8),true,(20227/125000)⟩,
   ⟨areaIndex (2,4,8),true,(37661/250000)⟩, ⟨areaIndex (3,5,9),true,(326869/500000)⟩, ⟨areaIndex (5,8,9),true,(311899/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(486649/1000000)⟩, ⟨areaIndex (4,5,7),true,(56139/250000)⟩] ++ state39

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
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (2,4,8)) (low := (37661/250000))
    (high := (66781/500000)) hb41
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmppmStage0
