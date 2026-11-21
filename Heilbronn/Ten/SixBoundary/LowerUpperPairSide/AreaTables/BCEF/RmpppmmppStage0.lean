module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmppStage0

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(408468766501/500000000000)⟩, ⟨areaIndex (1,5,9),false,(97341622777/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(33140515317/40000000000)⟩, ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (408468766501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 7 1 4 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 4 0 3 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 0 3 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 2 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 1 2 3 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,4,9) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,4,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 7 1 3 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 3 5 8 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 7 1 3 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 8 1 2 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 7 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 37, 22],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[47, 39, 44, 43, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 37, 42, 39, 1],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 3,[61, 27, 54, 45, 10],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 16, 40, 32, 5],⟨areaIndex (1,4,8),true,(55383/500000)⟩⟩, .regular ⟨.polynomial 5,[62, 29, 56, 46, 9],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 53, 21, 62, 42, 55, 8],⟨areaIndex (0,4,7),true,(103543/1000000)⟩⟩, .regular ⟨.polynomial 7,[25, 65, 54, 49, 59, 4, 10],⟨areaIndex (0,3,7),true,(93907/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 44, 25, 66, 60, 3, 13],⟨areaIndex (0,8,9),true,(2367/25000)⟩⟩, .regular ⟨.polynomial 9,[29, 45, 26, 5, 28, 4, 14],⟨areaIndex (5,8,9),true,(11901/125000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 29, 22, 43, 37, 30, 10],⟨areaIndex (2,8,9),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 23, 50, 38, 55, 32, 14],⟨areaIndex (2,3,8),true,(7911/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(7911/62500)⟩, ⟨areaIndex (2,8,9),true,(125473/1000000)⟩, ⟨areaIndex (5,8,9),true,(11901/125000)⟩,
   ⟨areaIndex (0,8,9),true,(2367/25000)⟩, ⟨areaIndex (0,3,7),true,(93907/1000000)⟩, ⟨areaIndex (0,4,7),true,(103543/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (1,4,8),true,(55383/500000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 4, 52],⟨areaIndex (0,1,3),true,(279907/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 6, 42],⟨areaIndex (0,2,4),true,(289543/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 5, 26],⟨areaIndex (0,4,9),true,(7017/25000)⟩⟩, .regular ⟨.polynomial 15,[60, 12, 44],⟨areaIndex (1,2,4),true,(72333/250000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 11, 38],⟨areaIndex (1,3,8),false,(690539/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 45, 39],⟨areaIndex (2,3,4),true,(4884/15625)⟩⟩,
   .regular ⟨.polynomial 18,[46, 7, 30],⟨areaIndex (2,4,9),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 31, 9],⟨areaIndex (4,5,9),true,(35151/125000)⟩⟩,
   .regular ⟨.polynomial 20,[44],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(10741/15625)⟩⟩,
   .regular ⟨.polynomial 21,[52],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[33, 63, 15, 79, 77, 66, 54],⟨areaIndex (2,7,9),true,(11271/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(11271/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(10741/15625)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(35151/125000)⟩, ⟨areaIndex (2,4,9),true,(311473/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4884/15625)⟩, ⟨areaIndex (1,3,8),false,(690539/1000000)⟩, ⟨areaIndex (1,2,4),true,(72333/250000)⟩,
   ⟨areaIndex (0,4,9),true,(7017/25000)⟩, ⟨areaIndex (0,2,4),true,(289543/1000000)⟩, ⟨areaIndex (0,1,3),true,(279907/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[33, 58, 71, 80, 77, 63, 41],⟨areaIndex (3,7,8),true,(56939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[33, 1, 72, 80, 19, 58, 44],⟨areaIndex (3,5,7),true,(139049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[34, 2, 73, 81, 77, 56, 6],⟨areaIndex (4,5,7),true,(71573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[33, 52, 62, 72, 85, 13, 77],⟨areaIndex (0,4,7),true,(120651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[33, 51, 25, 68, 71, 59, 9],⟨areaIndex (2,7,9),true,(115719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[34, 51, 24, 68, 86, 23, 80],⟨areaIndex (0,5,8),true,(95113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[35, 52, 25, 69, 73, 61, 11],⟨areaIndex (2,8,9),true,(161157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[14, 6, 66, 71, 88, 25, 1],⟨areaIndex (0,5,7),true,(47791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[15, 7, 67, 72, 74, 27],⟨areaIndex (1,4,7),true,(108383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 55, 61, 21, 31, 38],⟨areaIndex (1,3,8),false,(325273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 56, 62, 22, 18, 76],⟨areaIndex (1,4,8),true,(126837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 9, 61, 67, 94, 22, 92],⟨areaIndex (0,1,7),true,(29277/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(29277/250000)⟩, ⟨areaIndex (1,4,8),true,(126837/1000000)⟩, ⟨areaIndex (1,3,8),false,(325273/500000)⟩,
   ⟨areaIndex (1,4,7),true,(108383/1000000)⟩, ⟨areaIndex (0,5,7),true,(47791/500000)⟩, ⟨areaIndex (2,8,9),true,(161157/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(95113/1000000)⟩, ⟨areaIndex (2,7,9),true,(115719/1000000)⟩, ⟨areaIndex (0,4,7),true,(120651/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(71573/500000)⟩, ⟨areaIndex (3,5,7),true,(139049/1000000)⟩, ⟨areaIndex (3,7,8),true,(56939/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 9, 62, 65, 13, 36],⟨areaIndex (3,4,7),false,(9452/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[37, 53, 57, 59, 89, 22, 85],⟨areaIndex (0,8,9),true,(24577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[38, 54, 58, 60, 56, 51, 49],⟨areaIndex (7,8,9),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 53, 14, 61, 33, 90, 7],⟨areaIndex (0,5,8),true,(96019/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 2, 52],⟨areaIndex (0,4,9),true,(61777/200000)⟩⟩, .regular ⟨.polynomial 23,[86, 8, 70],⟨areaIndex (1,2,4),true,(294383/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[82, 77, 17],⟨areaIndex (1,3,8),true,(149939/500000)⟩⟩, .regular ⟨.polynomial 25,[72, 69, 16],⟨areaIndex (2,4,5),true,(164573/500000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 13, 56],⟨areaIndex (2,4,9),true,(347157/1000000)⟩⟩, .regular ⟨.polynomial 27,[67, 20, 59],⟨areaIndex (3,4,7),true,(149939/500000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 84, 89, 88, 49],⟨areaIndex (1,2,3),true,(102783/1000000)⟩⟩, .regular ⟨.polynomial 2,[89, 82, 87, 12, 13],⟨areaIndex (1,4,7),true,(3667/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(3667/31250)⟩, ⟨areaIndex (1,2,3),true,(102783/1000000)⟩, ⟨areaIndex (3,4,7),true,(149939/500000)⟩,
   ⟨areaIndex (2,4,9),true,(347157/1000000)⟩, ⟨areaIndex (2,4,5),true,(164573/500000)⟩, ⟨areaIndex (1,3,8),true,(149939/500000)⟩,
   ⟨areaIndex (1,2,4),true,(294383/1000000)⟩, ⟨areaIndex (0,4,9),true,(61777/200000)⟩, ⟨areaIndex (0,5,8),true,(96019/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(61309/500000)⟩, ⟨areaIndex (0,8,9),true,(24577/200000)⟩, ⟨areaIndex (3,4,7),false,(9452/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[1, 69, 90, 79, 25],⟨areaIndex (1,3,9),true,(4111/40000)⟩⟩, .regular ⟨.polynomial 29,[7, 71, 91, 77, 26],⟨areaIndex (1,4,8),true,(127489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 97, 71, 14, 1, 22, 53],⟨areaIndex (0,3,7),true,(98213/1000000)⟩⟩, .regular ⟨.polynomial 31,[71, 6, 68, 7, 70, 79, 28],⟨areaIndex (5,8,9),true,(9923/100000)⟩⟩,
   .regular ⟨.polynomial 32,[94, 23, 73, 97, 3, 81, 55],⟨areaIndex (2,3,7),true,(110159/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 70, 8, 10, 96, 75, 56],⟨areaIndex (2,3,8),true,(156693/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 3, 94],⟨areaIndex (0,1,3),true,(308321/1000000)⟩⟩, .regular ⟨.polynomial 15,[100, 7, 84],⟨areaIndex (1,2,4),true,(18959/62500)⟩⟩,
   .regular ⟨.polynomial 34,[6, 59, 68],⟨areaIndex (1,8,9),false,(84227/125000)⟩⟩, .regular ⟨.polynomial 17,[3, 85, 79],⟨areaIndex (2,3,4),true,(342693/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 70, 6],⟨areaIndex (4,5,9),true,(28523/100000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(657307/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(657307/1000000)⟩, ⟨areaIndex (4,5,9),true,(28523/100000)⟩, ⟨areaIndex (2,3,4),true,(342693/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(84227/125000)⟩, ⟨areaIndex (1,2,4),true,(18959/62500)⟩, ⟨areaIndex (0,1,3),true,(308321/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(156693/1000000)⟩, ⟨areaIndex (2,3,7),true,(110159/1000000)⟩, ⟨areaIndex (5,8,9),true,(9923/100000)⟩,
   ⟨areaIndex (0,3,7),true,(98213/1000000)⟩, ⟨areaIndex (1,4,8),true,(127489/1000000)⟩, ⟨areaIndex (1,3,9),true,(4111/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[16],⟨areaIndex (2,3,4),false,(335427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[70, 95, 108, 25, 114, 18, 78],⟨areaIndex (3,7,8),true,(116221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[70, 33, 109, 117, 56, 95, 81],⟨areaIndex (3,5,7),true,(139123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[71, 34, 110, 118, 114, 19, 4],⟨areaIndex (4,5,7),true,(37601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[69, 18, 16, 104, 107, 95, 19],⟨areaIndex (2,7,9),true,(11943/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[70, 87, 15, 22, 108, 96, 20],⟨areaIndex (2,8,9),true,(178223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[32, 4, 101, 106, 123, 60, 26],⟨areaIndex (0,5,7),true,(9587/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[33, 5, 102, 107, 109, 17],⟨areaIndex (1,4,7),true,(117437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[11, 29, 102, 103, 126, 118, 27],⟨areaIndex (0,4,7),true,(62553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 91, 97, 15, 22, 74],⟨areaIndex (1,3,8),false,(632103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[9, 92, 98, 16, 14, 112],⟨areaIndex (1,4,8),true,(138261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 93, 99, 17, 10],⟨areaIndex (2,3,8),false,(242427/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(242427/500000)⟩, ⟨areaIndex (1,4,8),true,(138261/1000000)⟩, ⟨areaIndex (1,3,8),false,(632103/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(62553/500000)⟩, ⟨areaIndex (1,4,7),true,(117437/1000000)⟩, ⟨areaIndex (0,5,7),true,(9587/100000)⟩,
   ⟨areaIndex (2,8,9),true,(178223/1000000)⟩, ⟨areaIndex (2,7,9),true,(11943/100000)⟩, ⟨areaIndex (4,5,7),true,(37601/250000)⟩,
   ⟨areaIndex (3,5,7),true,(139123/1000000)⟩, ⟨areaIndex (3,7,8),true,(116221/1000000)⟩, ⟨areaIndex (2,3,4),false,(335427/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[51, 9, 98, 19, 131, 17, 129],⟨areaIndex (0,1,7),true,(120773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 99, 102, 12, 73],⟨areaIndex (3,4,7),false,(281827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 88, 12, 96, 68, 125, 7],⟨areaIndex (0,5,8),true,(3009/31250)⟩⟩, .regular ⟨.polynomial 23,[120, 7, 104],⟨areaIndex (1,2,4),true,(303437/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[116, 111, 14],⟨areaIndex (1,3,8),true,(302221/1000000)⟩⟩, .regular ⟨.polynomial 25,[106, 103, 13],⟨areaIndex (2,4,5),true,(84101/250000)⟩⟩,
   .regular ⟨.polynomial 26,[106, 12, 90],⟨areaIndex (2,4,9),true,(364223/1000000)⟩⟩, .regular ⟨.polynomial 27,[101, 17, 93],⟨areaIndex (3,4,7),true,(302221/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 31, 123, 122, 83],⟨areaIndex (1,2,3),true,(107041/1000000)⟩⟩, .regular ⟨.polynomial 2,[123, 116, 121, 10, 11],⟨areaIndex (1,4,7),true,(7653/62500)⟩⟩,
   .regular ⟨.polynomial 28,[1, 103, 124, 113, 21],⟨areaIndex (1,3,9),true,(111047/1000000)⟩⟩, .regular ⟨.polynomial 35,[116, 100, 114, 103, 11],⟨areaIndex (3,5,9),true,(12203/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(12203/125000)⟩, ⟨areaIndex (1,3,9),true,(111047/1000000)⟩, ⟨areaIndex (1,4,7),true,(7653/62500)⟩,
   ⟨areaIndex (1,2,3),true,(107041/1000000)⟩, ⟨areaIndex (3,4,7),true,(302221/1000000)⟩, ⟨areaIndex (2,4,9),true,(364223/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(84101/250000)⟩, ⟨areaIndex (1,3,8),true,(302221/1000000)⟩, ⟨areaIndex (1,2,4),true,(303437/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3009/31250)⟩, ⟨areaIndex (3,4,7),false,(281827/500000)⟩, ⟨areaIndex (0,1,7),true,(120773/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[8, 106, 126, 112, 23],⟨areaIndex (1,4,8),true,(138273/1000000)⟩⟩, .regular ⟨.polynomial 30,[127, 132, 106, 12, 2, 16, 88],⟨areaIndex (0,3,7),true,(100263/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 19, 110, 141, 8, 0, 65],⟨areaIndex (0,4,7),true,(25667/200000)⟩⟩, .regular ⟨.polynomial 31,[107, 8, 104, 9, 3, 115, 26],⟨areaIndex (5,8,9),true,(5533/50000)⟩⟩,
   .regular ⟨.polynomial 32,[130, 23, 109, 133, 5, 117, 91],⟨areaIndex (2,3,7),true,(113899/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 106, 10, 12, 132, 111, 92],⟨areaIndex (2,3,8),true,(164311/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 4, 130],⟨areaIndex (0,1,3),true,(78509/250000)⟩⟩, .regular ⟨.polynomial 15,[136, 9, 120],⟨areaIndex (1,2,4),true,(9639/31250)⟩⟩,
   .regular ⟨.polynomial 17,[2, 120, 114],⟨areaIndex (2,3,4),true,(350311/1000000)⟩⟩, .regular ⟨.polynomial 19,[109, 105, 5],⟨areaIndex (4,5,9),true,(14833/50000)⟩⟩,
   .regular ⟨.polynomial 21,[16],⟨areaIndex (2,3,4),false,(165899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[104, 129, 142, 22, 148, 18, 112],⟨areaIndex (3,7,8),true,(29121/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(29121/250000)⟩, ⟨areaIndex (2,3,4),false,(165899/250000)⟩, ⟨areaIndex (4,5,9),true,(14833/50000)⟩,
   ⟨areaIndex (2,3,4),true,(350311/1000000)⟩, ⟨areaIndex (1,2,4),true,(9639/31250)⟩, ⟨areaIndex (0,1,3),true,(78509/250000)⟩,
   ⟨areaIndex (2,3,8),true,(164311/1000000)⟩, ⟨areaIndex (2,3,7),true,(113899/1000000)⟩, ⟨areaIndex (5,8,9),true,(5533/50000)⟩,
   ⟨areaIndex (0,4,7),true,(25667/200000)⟩, ⟨areaIndex (0,3,7),true,(100263/1000000)⟩, ⟨areaIndex (1,4,8),true,(138273/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[104, 31, 143, 151, 90, 129, 12],⟨areaIndex (3,5,7),true,(142423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[105, 32, 144, 152, 148, 19, 3],⟨areaIndex (4,5,7),true,(152909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[103, 18, 16, 138, 141, 129, 19],⟨areaIndex (2,7,9),true,(30301/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[104, 121, 14, 22, 142, 130, 20],⟨areaIndex (2,8,9),true,(11541/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[30, 4, 135, 140, 157, 94, 25],⟨areaIndex (0,5,7),true,(95993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[31, 5, 136, 141, 143, 16],⟨areaIndex (1,4,7),true,(2449/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 124, 130, 12, 21, 107],⟨areaIndex (1,3,8),false,(628639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[8, 125, 131, 13, 11, 145],⟨areaIndex (1,4,8),true,(17561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 126, 132, 14, 9],⟨areaIndex (2,3,8),false,(119399/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[84, 8, 131, 16, 164, 14, 162],⟨areaIndex (0,1,7),true,(12151/100000)⟩⟩,
   .regular ⟨.polynomial 23,[151, 4, 135],⟨areaIndex (1,2,4),true,(6169/20000)⟩⟩, .regular ⟨.polynomial 24,[147, 142, 11],⟨areaIndex (1,3,8),true,(75621/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(75621/250000)⟩, ⟨areaIndex (1,2,4),true,(6169/20000)⟩, ⟨areaIndex (0,1,7),true,(12151/100000)⟩,
   ⟨areaIndex (2,3,8),false,(119399/250000)⟩, ⟨areaIndex (1,4,8),true,(17561/125000)⟩, ⟨areaIndex (1,3,8),false,(628639/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(2449/20000)⟩, ⟨areaIndex (0,5,7),true,(95993/1000000)⟩, ⟨areaIndex (2,8,9),true,(11541/62500)⟩,
   ⟨areaIndex (2,7,9),true,(30301/250000)⟩, ⟨areaIndex (4,5,7),true,(152909/1000000)⟩, ⟨areaIndex (3,5,7),true,(142423/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[137, 134, 10],⟨areaIndex (2,4,5),true,(338909/1000000)⟩⟩, .regular ⟨.polynomial 26,[137, 9, 121],⟨areaIndex (2,4,9),true,(11583/31250)⟩⟩,
   .regular ⟨.polynomial 27,[132, 14, 124],⟨areaIndex (3,4,7),true,(75621/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 28, 154, 153, 114],⟨areaIndex (1,2,3),true,(11047/100000)⟩⟩,
   .regular ⟨.polynomial 2,[154, 147, 152, 8, 9],⟨areaIndex (1,4,7),true,(123453/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 134, 155, 144, 18],⟨areaIndex (1,3,9),true,(56371/500000)⟩⟩,
   .regular ⟨.polynomial 35,[147, 131, 145, 134, 9],⟨areaIndex (3,5,9),true,(24777/250000)⟩⟩, .regular ⟨.polynomial 30,[157, 162, 136, 9, 1, 28, 118],⟨areaIndex (0,3,7),true,(12623/125000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 15, 140, 171, 7, 0, 95],⟨areaIndex (0,4,7),true,(26019/200000)⟩⟩, .regular ⟨.polynomial 31,[137, 7, 134, 8, 2, 145, 22],⟨areaIndex (5,8,9),true,(113331/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[160, 19, 139, 163, 4, 147, 121],⟨areaIndex (2,3,7),true,(28863/250000)⟩⟩, .regular ⟨.polynomial 33,[12, 136, 9, 11, 162, 141, 122],⟨areaIndex (2,3,8),true,(33423/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(33423/200000)⟩, ⟨areaIndex (2,3,7),true,(28863/250000)⟩, ⟨areaIndex (5,8,9),true,(113331/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(26019/200000)⟩, ⟨areaIndex (0,3,7),true,(12623/125000)⟩, ⟨areaIndex (3,5,9),true,(24777/250000)⟩,
   ⟨areaIndex (1,3,9),true,(56371/500000)⟩, ⟨areaIndex (1,4,7),true,(123453/1000000)⟩, ⟨areaIndex (1,2,3),true,(11047/100000)⟩,
   ⟨areaIndex (3,4,7),true,(75621/250000)⟩, ⟨areaIndex (2,4,9),true,(11583/31250)⟩, ⟨areaIndex (2,4,5),true,(338909/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[14, 4, 160],⟨areaIndex (0,1,3),true,(157747/500000)⟩⟩, .regular ⟨.polynomial 15,[166, 8, 150],⟨areaIndex (1,2,4),true,(309453/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 134, 4],⟨areaIndex (4,5,9),true,(299331/1000000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,3,4),false,(661091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[133, 158, 171, 18, 177, 16, 141],⟨areaIndex (3,7,8),true,(58257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[133, 26, 172, 180, 119, 158, 10],⟨areaIndex (3,5,7),true,(143481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[134, 27, 173, 181, 177, 17, 3],⟨areaIndex (4,5,7),true,(76801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[132, 16, 14, 167, 170, 158, 17],⟨areaIndex (2,7,9),true,(121873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[133, 150, 24, 20, 171, 159, 18],⟨areaIndex (2,8,9),true,(5841/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[5, 151, 157, 9, 17, 134],⟨areaIndex (1,3,8),false,(627149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[6, 152, 158, 10, 8, 172],⟨areaIndex (1,4,8),true,(70581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 153, 159, 11, 7],⟨areaIndex (2,3,8),false,(475091/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(475091/1000000)⟩, ⟨areaIndex (1,4,8),true,(70581/500000)⟩, ⟨areaIndex (1,3,8),false,(627149/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(5841/31250)⟩, ⟨areaIndex (2,7,9),true,(121873/1000000)⟩, ⟨areaIndex (4,5,7),true,(76801/500000)⟩,
   ⟨areaIndex (3,5,7),true,(143481/1000000)⟩, ⟨areaIndex (3,7,8),true,(58257/500000)⟩, ⟨areaIndex (2,3,4),false,(661091/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(299331/1000000)⟩, ⟨areaIndex (1,2,4),true,(309453/1000000)⟩, ⟨areaIndex (0,1,3),true,(157747/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[111, 6, 158, 13, 191, 11, 189],⟨areaIndex (0,1,7),true,(60849/500000)⟩⟩, .regular ⟨.polynomial 24,[173, 168, 8],⟨areaIndex (1,3,8),true,(151257/500000)⟩⟩,
   .regular ⟨.polynomial 25,[163, 160, 7],⟨areaIndex (2,4,5),true,(169801/500000)⟩⟩, .regular ⟨.polynomial 26,[163, 6, 147],⟨areaIndex (2,4,9),true,(23307/62500)⟩⟩,
   .regular ⟨.polynomial 27,[158, 11, 150],⟨areaIndex (3,4,7),true,(151257/500000)⟩⟩, .regular ⟨.polynomial 1,[15, 23, 180, 179, 140],⟨areaIndex (1,2,3),true,(111181/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[180, 173, 178, 7, 8],⟨areaIndex (1,4,7),true,(61923/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 160, 181, 170, 15],⟨areaIndex (1,3,9),true,(11327/100000)⟩⟩,
   .regular ⟨.polynomial 35,[173, 157, 171, 160, 8],⟨areaIndex (3,5,9),true,(9963/100000)⟩⟩, .regular ⟨.polynomial 30,[183, 188, 162, 8, 1, 24, 144],⟨areaIndex (0,3,7),true,(50651/500000)⟩⟩,
   .regular ⟨.polynomial 31,[162, 6, 159, 7, 1, 170, 18],⟨areaIndex (5,8,9),true,(114249/1000000)⟩⟩, .regular ⟨.polynomial 32,[185, 15, 164, 188, 3, 172, 146],⟨areaIndex (2,3,7),true,(58013/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(58013/500000)⟩, ⟨areaIndex (5,8,9),true,(114249/1000000)⟩, ⟨areaIndex (0,3,7),true,(50651/500000)⟩,
   ⟨areaIndex (3,5,9),true,(9963/100000)⟩, ⟨areaIndex (1,3,9),true,(11327/100000)⟩, ⟨areaIndex (1,4,7),true,(61923/500000)⟩,
   ⟨areaIndex (1,2,3),true,(111181/1000000)⟩, ⟨areaIndex (3,4,7),true,(151257/500000)⟩, ⟨areaIndex (2,4,9),true,(23307/62500)⟩,
   ⟨areaIndex (2,4,5),true,(169801/500000)⟩, ⟨areaIndex (1,3,8),true,(151257/500000)⟩, ⟨areaIndex (0,1,7),true,(60849/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[22, 161, 8, 10, 187, 166, 147],⟨areaIndex (2,3,8),true,(33599/200000)⟩⟩, .regular ⟨.polynomial 12,[12, 3, 185],⟨areaIndex (0,1,3),true,(79/250)⟩⟩,
   .regular ⟨.polynomial 15,[191, 7, 175],⟨areaIndex (1,2,4),true,(154923/500000)⟩⟩, .regular ⟨.polynomial 19,[163, 159, 4],⟨areaIndex (4,5,9),true,(300249/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13],⟨areaIndex (2,3,4),false,(330199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[158, 183, 196, 16, 202, 15, 166],⟨areaIndex (3,7,8),true,(116517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[158, 22, 197, 205, 144, 183, 9],⟨areaIndex (3,5,7),true,(35963/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[159, 23, 198, 206, 202, 16, 3],⟨areaIndex (4,5,7),true,(76909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[157, 15, 13, 192, 195, 183, 16],⟨areaIndex (2,7,9),true,(30527/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[158, 175, 22, 19, 196, 184, 17],⟨areaIndex (2,8,9),true,(37537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[5, 176, 182, 9, 16, 159],⟨areaIndex (1,3,8),false,(626769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[6, 177, 183, 10, 8, 197],⟨areaIndex (1,4,8),true,(28273/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(28273/200000)⟩, ⟨areaIndex (1,3,8),false,(626769/1000000)⟩, ⟨areaIndex (2,8,9),true,(37537/200000)⟩,
   ⟨areaIndex (2,7,9),true,(30527/250000)⟩, ⟨areaIndex (4,5,7),true,(76909/500000)⟩, ⟨areaIndex (3,5,7),true,(35963/250000)⟩,
   ⟨areaIndex (3,7,8),true,(116517/1000000)⟩, ⟨areaIndex (2,3,4),false,(330199/500000)⟩, ⟨areaIndex (4,5,9),true,(300249/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(154923/500000)⟩, ⟨areaIndex (0,1,3),true,(79/250)⟩, ⟨areaIndex (2,3,8),true,(33599/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 178, 184, 11, 7],⟨areaIndex (2,3,8),false,(237199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[136, 6, 183, 13, 216, 11, 214],⟨areaIndex (0,1,7),true,(30441/250000)⟩⟩,
   .regular ⟨.polynomial 24,[198, 193, 8],⟨areaIndex (1,3,8),true,(302517/1000000)⟩⟩, .regular ⟨.polynomial 25,[188, 185, 7],⟨areaIndex (2,4,5),true,(169909/500000)⟩⟩,
   .regular ⟨.polynomial 26,[188, 6, 172],⟨areaIndex (2,4,9),true,(74737/200000)⟩⟩, .regular ⟨.polynomial 27,[183, 11, 175],⟨areaIndex (3,4,7),true,(302517/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 22, 205, 204, 165],⟨areaIndex (1,2,3),true,(55707/500000)⟩⟩, .regular ⟨.polynomial 2,[205, 198, 203, 7, 8],⟨areaIndex (1,4,7),true,(123951/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 185, 206, 195, 15],⟨areaIndex (1,3,9),true,(113421/1000000)⟩⟩, .regular ⟨.polynomial 35,[198, 182, 196, 185, 8],⟨areaIndex (3,5,9),true,(1559/15625)⟩⟩,
   .regular ⟨.polynomial 31,[186, 5, 183, 6, 0, 194, 17],⟨areaIndex (5,8,9),true,(114529/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 184, 6, 8, 210, 189, 170],⟨areaIndex (2,3,8),true,(168299/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(168299/1000000)⟩, ⟨areaIndex (5,8,9),true,(114529/1000000)⟩, ⟨areaIndex (3,5,9),true,(1559/15625)⟩,
   ⟨areaIndex (1,3,9),true,(113421/1000000)⟩, ⟨areaIndex (1,4,7),true,(123951/1000000)⟩, ⟨areaIndex (1,2,3),true,(55707/500000)⟩,
   ⟨areaIndex (3,4,7),true,(302517/1000000)⟩, ⟨areaIndex (2,4,9),true,(74737/200000)⟩, ⟨areaIndex (2,4,5),true,(169909/500000)⟩,
   ⟨areaIndex (1,3,8),true,(302517/1000000)⟩, ⟨areaIndex (0,1,7),true,(30441/250000)⟩, ⟨areaIndex (2,3,8),false,(237199/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[213, 4, 197],⟨areaIndex (1,2,4),true,(309951/1000000)⟩⟩, .regular ⟨.polynomial 19,[185, 181, 2],⟨areaIndex (4,5,9),true,(300529/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10],⟨areaIndex (2,3,4),false,(330091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[180, 205, 218, 13, 224, 12, 188],⟨areaIndex (3,7,8),true,(58259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[180, 19, 219, 227, 223, 12, 2],⟨areaIndex (4,5,7),true,(30777/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[178, 11, 9, 213, 216, 204, 12],⟨areaIndex (2,7,9),true,(30547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[179, 196, 18, 15, 217, 205, 13],⟨areaIndex (2,8,9),true,(187947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[4, 197, 203, 7, 12, 180],⟨areaIndex (1,3,8),false,(626649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 198, 204, 8, 7, 218],⟨areaIndex (1,4,8),true,(70713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 199, 205, 9, 6],⟨areaIndex (2,3,8),false,(237091/500000)⟩⟩,
   .regular ⟨.polynomial 24,[218, 213, 6],⟨areaIndex (1,3,8),true,(151259/500000)⟩⟩, .regular ⟨.polynomial 25,[208, 205, 6],⟨areaIndex (2,4,5),true,(67977/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(67977/200000)⟩, ⟨areaIndex (1,3,8),true,(151259/500000)⟩, ⟨areaIndex (2,3,8),false,(237091/500000)⟩,
   ⟨areaIndex (1,4,8),true,(70713/500000)⟩, ⟨areaIndex (1,3,8),false,(626649/1000000)⟩, ⟨areaIndex (2,8,9),true,(187947/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(30547/250000)⟩, ⟨areaIndex (4,5,7),true,(30777/200000)⟩, ⟨areaIndex (3,7,8),true,(58259/500000)⟩,
   ⟨areaIndex (2,3,4),false,(330091/500000)⟩, ⟨areaIndex (4,5,9),true,(300529/1000000)⟩, ⟨areaIndex (1,2,4),true,(309951/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[208, 5, 192],⟨areaIndex (2,4,9),true,(373947/1000000)⟩⟩, .regular ⟨.polynomial 27,[203, 9, 195],⟨areaIndex (3,4,7),true,(151259/500000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 17, 225, 224, 185],⟨areaIndex (1,2,3),true,(111479/1000000)⟩⟩, .regular ⟨.polynomial 2,[225, 218, 223, 6, 7],⟨areaIndex (1,4,7),true,(7749/62500)⟩⟩,
   .regular ⟨.polynomial 28,[1, 205, 226, 215, 13],⟨areaIndex (1,3,9),true,(28367/250000)⟩⟩, .regular ⟨.polynomial 35,[218, 202, 216, 205, 7],⟨areaIndex (3,5,9),true,(99821/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[206, 5, 203, 6, 0, 214, 15],⟨areaIndex (5,8,9),true,(114619/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 204, 6, 8, 230, 209, 190],⟨areaIndex (2,3,8),true,(168399/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[233, 4, 217],⟨areaIndex (1,2,4),true,(9687/31250)⟩⟩, .regular ⟨.polynomial 19,[205, 201, 2],⟨areaIndex (4,5,9),true,(300619/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10],⟨areaIndex (2,3,4),false,(132023/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[199, 17, 238, 246, 242, 11, 1],⟨areaIndex (4,5,7),true,(76953/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(76953/500000)⟩, ⟨areaIndex (2,3,4),false,(132023/200000)⟩, ⟨areaIndex (4,5,9),true,(300619/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(9687/31250)⟩, ⟨areaIndex (2,3,8),true,(168399/1000000)⟩, ⟨areaIndex (5,8,9),true,(114619/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(99821/1000000)⟩, ⟨areaIndex (1,3,9),true,(28367/250000)⟩, ⟨areaIndex (1,4,7),true,(7749/62500)⟩,
   ⟨areaIndex (1,2,3),true,(111479/1000000)⟩, ⟨areaIndex (3,4,7),true,(151259/500000)⟩, ⟨areaIndex (2,4,9),true,(373947/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[197, 10, 8, 232, 235, 223, 11],⟨areaIndex (2,7,9),true,(15277/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[198, 215, 16, 14, 236, 224, 12],⟨areaIndex (2,8,9),true,(47009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[3, 216, 222, 6, 11, 199],⟨areaIndex (1,3,8),false,(156653/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[4, 217, 223, 7, 6, 237],⟨areaIndex (1,4,8),true,(28289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[5, 218, 224, 8, 5],⟨areaIndex (2,3,8),false,(94823/200000)⟩⟩, .regular ⟨.polynomial 25,[226, 223, 5],⟨areaIndex (2,4,5),true,(169953/500000)⟩⟩,
   .regular ⟨.polynomial 26,[226, 4, 210],⟨areaIndex (2,4,9),true,(93509/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 14, 242, 241, 202],⟨areaIndex (1,2,3),true,(223/2000)⟩⟩,
   .regular ⟨.polynomial 2,[242, 235, 240, 4, 5],⟨areaIndex (1,4,7),true,(61997/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 222, 243, 232, 10],⟨areaIndex (1,3,9),true,(56741/500000)⟩⟩,
   .regular ⟨.polynomial 35,[235, 219, 233, 222, 5],⟨areaIndex (3,5,9),true,(19967/200000)⟩⟩, .regular ⟨.polynomial 31,[223, 4, 220, 5, 0, 231, 12],⟨areaIndex (5,8,9),true,(14331/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(14331/125000)⟩, ⟨areaIndex (3,5,9),true,(19967/200000)⟩, ⟨areaIndex (1,3,9),true,(56741/500000)⟩,
   ⟨areaIndex (1,4,7),true,(61997/500000)⟩, ⟨areaIndex (1,2,3),true,(223/2000)⟩, ⟨areaIndex (2,4,9),true,(93509/250000)⟩,
   ⟨areaIndex (2,4,5),true,(169953/500000)⟩, ⟨areaIndex (2,3,8),false,(94823/200000)⟩, ⟨areaIndex (1,4,8),true,(28289/200000)⟩,
   ⟨areaIndex (1,3,8),false,(156653/250000)⟩, ⟨areaIndex (2,8,9),true,(47009/250000)⟩, ⟨areaIndex (2,7,9),true,(15277/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[15, 221, 5, 25, 247, 226, 207],⟨areaIndex (2,3,8),true,(10527/62500)⟩⟩, .regular ⟨.polynomial 15,[250, 4, 234],⟨areaIndex (1,2,4),true,(154997/500000)⟩⟩,
   .regular ⟨.polynomial 19,[222, 218, 2],⟨areaIndex (4,5,9),true,(37581/125000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (2,3,4),false,(330047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[216, 15, 255, 263, 259, 10, 1],⟨areaIndex (4,5,7),true,(19239/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[214, 27, 8, 249, 252, 240, 10],⟨areaIndex (2,7,9),true,(4889/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[215, 232, 14, 31, 253, 241, 11],⟨areaIndex (2,8,9),true,(94033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[3, 233, 239, 6, 11, 216],⟨areaIndex (1,3,8),false,(626601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[4, 234, 240, 7, 6, 254],⟨areaIndex (1,4,8),true,(141451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[5, 235, 241, 8, 5],⟨areaIndex (2,3,8),false,(237047/500000)⟩⟩,
   .regular ⟨.polynomial 25,[243, 240, 5],⟨areaIndex (2,4,5),true,(42489/125000)⟩⟩, .regular ⟨.polynomial 26,[243, 4, 227],⟨areaIndex (2,4,9),true,(187033/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(187033/500000)⟩, ⟨areaIndex (2,4,5),true,(42489/125000)⟩, ⟨areaIndex (2,3,8),false,(237047/500000)⟩,
   ⟨areaIndex (1,4,8),true,(141451/1000000)⟩, ⟨areaIndex (1,3,8),false,(626601/1000000)⟩, ⟨areaIndex (2,8,9),true,(94033/500000)⟩,
   ⟨areaIndex (2,7,9),true,(4889/40000)⟩, ⟨areaIndex (4,5,7),true,(19239/125000)⟩, ⟨areaIndex (2,3,4),false,(330047/500000)⟩,
   ⟨areaIndex (4,5,9),true,(37581/125000)⟩, ⟨areaIndex (1,2,4),true,(154997/500000)⟩, ⟨areaIndex (2,3,8),true,(10527/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 1,[10, 14, 259, 258, 219],⟨areaIndex (1,2,3),true,(55753/500000)⟩⟩, .regular ⟨.polynomial 2,[259, 252, 257, 4, 5],⟨areaIndex (1,4,7),true,(123997/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[251, 235, 249, 238, 4],⟨areaIndex (3,5,9),true,(312/3125)⟩⟩, .regular ⟨.polynomial 31,[239, 3, 236, 4, 0, 247, 11],⟨areaIndex (5,8,9),true,(57329/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 237, 4, 41, 263, 242, 223],⟨areaIndex (2,3,8),true,(168443/1000000)⟩⟩, .regular ⟨.polynomial 15,[266, 3, 250],⟨areaIndex (1,2,4),true,(309997/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[238, 234, 2],⟨areaIndex (4,5,9),true,(150329/500000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (2,3,4),false,(82511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[232, 14, 271, 279, 275, 9, 1],⟨areaIndex (4,5,7),true,(30783/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[230, 247, 12, 46, 268, 256, 9],⟨areaIndex (2,8,9),true,(47019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[2, 248, 254, 5, 9, 231],⟨areaIndex (1,3,8),false,(313299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[3, 249, 255, 6, 5, 269],⟨areaIndex (1,4,8),true,(141453/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(141453/1000000)⟩, ⟨areaIndex (1,3,8),false,(313299/500000)⟩, ⟨areaIndex (2,8,9),true,(47019/250000)⟩,
   ⟨areaIndex (4,5,7),true,(30783/200000)⟩, ⟨areaIndex (2,3,4),false,(82511/125000)⟩, ⟨areaIndex (4,5,9),true,(150329/500000)⟩,
   ⟨areaIndex (1,2,4),true,(309997/1000000)⟩, ⟨areaIndex (2,3,8),true,(168443/1000000)⟩, ⟨areaIndex (5,8,9),true,(57329/500000)⟩,
   ⟨areaIndex (3,5,9),true,(312/3125)⟩, ⟨areaIndex (1,4,7),true,(123997/1000000)⟩, ⟨areaIndex (1,2,3),true,(55753/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[257, 254, 3],⟨areaIndex (2,4,5),true,(67983/200000)⟩⟩, .regular ⟨.polynomial 26,[257, 3, 241],⟨areaIndex (2,4,9),true,(93519/250000)⟩⟩,
   .regular ⟨.polynomial 2,[272, 265, 270, 2, 3],⟨areaIndex (1,4,7),true,(61999/500000)⟩⟩, .regular ⟨.polynomial 33,[9, 248, 1, 52, 274, 253, 234],⟨areaIndex (2,3,8),true,(168447/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[277, 1, 261],⟨areaIndex (1,2,4),true,(154999/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(132017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[0, 256, 262, 2, 1, 276],⟨areaIndex (1,4,8),true,(70727/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(70727/500000)⟩, ⟨areaIndex (2,3,4),false,(132017/200000)⟩, ⟨areaIndex (1,2,4),true,(154999/500000)⟩,
   ⟨areaIndex (2,3,8),true,(168447/1000000)⟩, ⟨areaIndex (1,4,7),true,(61999/500000)⟩, ⟨areaIndex (2,4,9),true,(93519/250000)⟩,
   ⟨areaIndex (2,4,5),true,(67983/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(154999/500000)⟩, ⟨areaIndex (1,4,7),true,(61999/500000)⟩,
   ⟨areaIndex (1,4,8),true,(70727/500000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmppStage0
