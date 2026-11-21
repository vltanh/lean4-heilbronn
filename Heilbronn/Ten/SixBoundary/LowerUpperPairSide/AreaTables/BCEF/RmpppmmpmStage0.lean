module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(33140515317/40000000000)⟩,
   ⟨areaIndex (0,1,3),false,(87759157513/100000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 1 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 1 3 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 0 1 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,2,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,4,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,4,9) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 5 0 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 1 3 4 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 2 3 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 34, 19],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[41, 34, 39, 38, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 20, 39, 28, 4],⟨areaIndex (1,3,9),true,(26791/250000)⟩⟩, .regular ⟨.polynomial 3,[31, 20, 30, 22, 4],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 22, 30, 24, 6],⟨areaIndex (3,5,9),true,(164031/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 25, 49, 42, 13],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 20, 38, 25, 6],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 27, 51, 43, 11],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 22, 37, 27, 7],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 9,[46, 51, 29, 60, 3, 55, 14],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 51, 28, 61, 7, 0, 13],⟨areaIndex (0,3,7),true,(113381/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 32, 29, 50, 8, 35, 14],⟨areaIndex (2,3,7),true,(112327/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112327/1000000)⟩, ⟨areaIndex (0,3,7),true,(113381/1000000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (1,4,8),true,(130387/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(164031/1000000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,9),true,(26791/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 53, 59, 42, 65, 28, 24],⟨areaIndex (4,7,9),true,(114311/1000000)⟩⟩, .regular ⟨.polynomial 13,[64, 2, 48],⟨areaIndex (0,1,3),true,(299381/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 7, 33],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 38, 34],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 7, 30],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 17,[37],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 18,[44],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[32, 55, 9, 71, 68, 58, 46],⟨areaIndex (2,7,9),true,(11271/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[32, 51, 62, 72, 68, 58, 4],⟨areaIndex (3,4,7),true,(40787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[33, 52, 63, 73, 67, 56, 13],⟨areaIndex (3,7,8),true,(114591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[34, 53, 64, 74, 66, 16, 37],⟨areaIndex (4,7,8),true,(24299/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24299/250000)⟩, ⟨areaIndex (3,7,8),true,(114591/1000000)⟩, ⟨areaIndex (3,4,7),true,(40787/125000)⟩,
   ⟨areaIndex (2,7,9),true,(11271/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,3,8),false,(335459/500000)⟩, ⟨areaIndex (0,1,3),true,(299381/1000000)⟩, ⟨areaIndex (4,7,9),true,(114311/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 12, 13, 73, 68, 49, 44],⟨areaIndex (4,5,7),true,(135707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[34, 4, 66, 74, 17, 52, 20],⟨areaIndex (3,5,7),true,(31657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[32, 45, 19, 60, 23, 9],⟨areaIndex (3,8,9),true,(100167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[12, 4, 58, 62, 80, 74, 70],⟨areaIndex (0,4,7),true,(2419/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[13, 5, 59, 63, 65, 21],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 3, 51, 17, 83, 15, 81],⟨areaIndex (0,1,7),true,(5981/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[31, 45, 47, 49, 14, 57],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[32, 46, 48, 50, 13, 12],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[32, 46, 5, 51, 38, 29],⟨areaIndex (1,3,8),false,(640261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 47, 6, 52, 21, 57, 12],⟨areaIndex (2,7,8),true,(98231/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 10],⟨areaIndex (1,3,4),true,(348523/500000)⟩⟩, .regular ⟨.polynomial 20,[84, 76, 14],⟨areaIndex (0,2,9),true,(29871/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(29871/100000)⟩, ⟨areaIndex (1,3,4),true,(348523/500000)⟩, ⟨areaIndex (2,7,8),true,(98231/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(640261/1000000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,1,7),true,(5981/50000)⟩, ⟨areaIndex (1,4,7),true,(114273/1000000)⟩, ⟨areaIndex (0,4,7),true,(2419/20000)⟩,
   ⟨areaIndex (3,8,9),true,(100167/1000000)⟩, ⟨areaIndex (3,5,7),true,(31657/200000)⟩, ⟨areaIndex (4,5,7),true,(135707/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[75, 7, 60],⟨areaIndex (1,2,4),true,(300273/1000000)⟩⟩, .regular ⟨.polynomial 22,[76, 68, 3],⟨areaIndex (1,2,8),true,(284231/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[73, 69, 15],⟨areaIndex (1,3,8),true,(300591/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 69, 26],⟨areaIndex (1,4,9),true,(20099/62500)⟩⟩,
   .regular ⟨.polynomial 25,[9, 63, 59],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 26,[65, 63, 16],⟨areaIndex (2,4,5),true,(321707/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 21, 55],⟨areaIndex (2,5,9),true,(29871/100000)⟩⟩, .regular ⟨.polynomial 28,[62, 16, 57],⟨areaIndex (3,4,9),true,(286167/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 41, 82, 9, 47],⟨areaIndex (1,2,3),true,(27117/250000)⟩⟩, .regular ⟨.polynomial 2,[0, 1, 10, 71, 25],⟨areaIndex (1,3,9),true,(132961/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 2, 0, 65, 52],⟨areaIndex (3,8,9),true,(27503/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 64, 74, 66, 48],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (3,8,9),true,(27503/250000)⟩, ⟨areaIndex (1,3,9),true,(132961/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(27117/250000)⟩, ⟨areaIndex (3,4,9),true,(286167/1000000)⟩, ⟨areaIndex (2,5,9),true,(29871/100000)⟩,
   ⟨areaIndex (2,4,5),true,(321707/1000000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,9),true,(20099/62500)⟩,
   ⟨areaIndex (1,3,8),true,(300591/1000000)⟩, ⟨areaIndex (1,2,8),true,(284231/1000000)⟩, ⟨areaIndex (1,2,4),true,(300273/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[75, 4, 74, 68, 28],⟨areaIndex (3,5,9),true,(40217/200000)⟩⟩, .regular ⟨.polynomial 6,[14, 63, 9, 68, 49],⟨areaIndex (1,4,8),true,(68251/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 91, 6, 20, 4, 22, 53],⟨areaIndex (0,3,7),true,(64373/500000)⟩⟩, .regular ⟨.polynomial 30,[98, 73, 29, 101, 0, 9, 33],⟨areaIndex (0,4,7),true,(135521/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 31, 8, 91, 6, 76, 55],⟨areaIndex (2,3,7),true,(65717/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 77, 10, 31, 79, 28, 35],⟨areaIndex (4,7,9),true,(89313/500000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 3, 89],⟨areaIndex (0,1,3),true,(170683/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 78, 74],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 9, 70],⟨areaIndex (3,4,9),true,(74003/250000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [19, 25] ⟨areaIndex (1,2,5),true,(29147/250000)⟩,
   .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(678293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[71, 94, 8, 29, 23, 97, 85],⟨areaIndex (2,7,9),true,(114799/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(114799/1000000)⟩, ⟨areaIndex (2,3,4),false,(678293/1000000)⟩, ⟨areaIndex (1,2,5),true,(29147/250000)⟩,
   ⟨areaIndex (3,4,9),true,(74003/250000)⟩, ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (0,1,3),true,(170683/500000)⟩,
   ⟨areaIndex (4,7,9),true,(89313/500000)⟩, ⟨areaIndex (2,3,7),true,(65717/500000)⟩, ⟨areaIndex (0,4,7),true,(135521/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(64373/500000)⟩, ⟨areaIndex (1,4,8),true,(68251/500000)⟩, ⟨areaIndex (3,5,9),true,(40217/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[71, 90, 101, 30, 107, 25, 3],⟨areaIndex (3,4,7),true,(328381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[72, 91, 102, 31, 106, 22, 14],⟨areaIndex (3,7,8),true,(59379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[73, 92, 103, 32, 105, 12, 76],⟨areaIndex (4,7,8),true,(97883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[73, 10, 12, 112, 107, 21, 83],⟨areaIndex (4,5,7),true,(36251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[73, 4, 105, 113, 56, 91, 15],⟨areaIndex (3,5,7),true,(653/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[71, 84, 15, 26, 19, 8],⟨areaIndex (3,8,9),true,(113321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[33, 4, 97, 101, 31, 16],⟨areaIndex (1,4,7),true,(4843/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 86, 90, 19, 22, 73],⟨areaIndex (1,3,8),false,(634199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 3, 90, 15, 122, 13, 120],⟨areaIndex (0,1,7),true,(31259/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[70, 84, 86, 88, 13, 96],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩,
   .regular ⟨.polynomial 19,[101, 7],⟨areaIndex (1,3,4),true,(697733/1000000)⟩⟩, .regular ⟨.polynomial 20,[120, 112, 11],⟨areaIndex (0,2,9),true,(300799/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(300799/1000000)⟩, ⟨areaIndex (1,3,4),true,(697733/1000000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩,
   ⟨areaIndex (0,1,7),true,(31259/250000)⟩, ⟨areaIndex (1,3,8),false,(634199/1000000)⟩, ⟨areaIndex (1,4,7),true,(4843/40000)⟩,
   ⟨areaIndex (3,8,9),true,(113321/1000000)⟩, ⟨areaIndex (3,5,7),true,(653/4000)⟩, ⟨areaIndex (4,5,7),true,(36251/250000)⟩,
   ⟨areaIndex (4,7,8),true,(97883/1000000)⟩, ⟨areaIndex (3,7,8),true,(59379/500000)⟩, ⟨areaIndex (3,4,7),true,(328381/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[111, 5, 96],⟨areaIndex (1,2,4),true,(12283/40000)⟩⟩, .regular ⟨.polynomial 23,[108, 104, 11],⟨areaIndex (1,3,8),true,(152379/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 104, 20],⟨areaIndex (1,4,9),true,(392701/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 98, 94],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩,
   .regular ⟨.polynomial 26,[100, 98, 12],⟨areaIndex (2,4,5),true,(82751/250000)⟩⟩, .regular ⟨.polynomial 27,[99, 17, 90],⟨areaIndex (2,5,9),true,(300799/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[97, 12, 92],⟨areaIndex (3,4,9),true,(299321/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 33, 117, 8, 82],⟨areaIndex (1,2,3),true,(29553/250000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 99, 6, 4, 86],⟨areaIndex (2,3,8),true,(28631/250000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 10, 107, 22],⟨areaIndex (1,3,9),true,(14783/100000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 3, 0, 101, 88],⟨areaIndex (3,8,9),true,(58687/500000)⟩⟩, .regular ⟨.polynomial 4,[110, 4, 109, 103, 24],⟨areaIndex (3,5,9),true,(55453/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(55453/250000)⟩, ⟨areaIndex (3,8,9),true,(58687/500000)⟩, ⟨areaIndex (1,3,9),true,(14783/100000)⟩,
   ⟨areaIndex (2,3,8),true,(28631/250000)⟩, ⟨areaIndex (1,2,3),true,(29553/250000)⟩, ⟨areaIndex (3,4,9),true,(299321/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(300799/1000000)⟩, ⟨areaIndex (2,4,5),true,(82751/250000)⟩, ⟨areaIndex (2,3,4),true,(74999/250000)⟩,
   ⟨areaIndex (1,4,9),true,(392701/1000000)⟩, ⟨areaIndex (1,3,8),true,(152379/500000)⟩, ⟨areaIndex (1,2,4),true,(12283/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[13, 98, 9, 103, 84],⟨areaIndex (1,4,8),true,(36531/250000)⟩⟩, .regular ⟨.polynomial 10,[14, 126, 6, 16, 3, 33, 88],⟨areaIndex (0,3,7),true,(136809/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[133, 108, 25, 136, 0, 9, 68],⟨areaIndex (0,4,7),true,(4411/31250)⟩⟩, .regular ⟨.polynomial 34,[16, 9, 8, 29, 5, 10, 69],⟨areaIndex (1,4,9),true,(1273/3125)⟩⟩,
   .regular ⟨.polynomial 11,[17, 28, 9, 127, 6, 112, 91],⟨areaIndex (2,3,7),true,(27213/200000)⟩⟩, .regular ⟨.polynomial 13,[20, 3, 124],⟨areaIndex (0,1,3),true,(70969/200000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 113, 109],⟨areaIndex (2,3,4),true,(75131/250000)⟩⟩, .regular ⟨.polynomial 16,[110, 8, 105],⟨areaIndex (3,4,9),true,(151687/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(29553/250000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(167249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[106, 129, 8, 25, 22, 132, 120],⟨areaIndex (2,7,9),true,(5751/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[106, 125, 136, 26, 142, 24, 3],⟨areaIndex (3,4,7),true,(4121/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4121/12500)⟩, ⟨areaIndex (2,7,9),true,(5751/50000)⟩, ⟨areaIndex (2,3,4),false,(167249/250000)⟩,
   ⟨areaIndex (1,2,5),true,(29553/250000)⟩, ⟨areaIndex (3,4,9),true,(151687/500000)⟩, ⟨areaIndex (2,3,4),true,(75131/250000)⟩,
   ⟨areaIndex (0,1,3),true,(70969/200000)⟩, ⟨areaIndex (2,3,7),true,(27213/200000)⟩, ⟨areaIndex (1,4,9),true,(1273/3125)⟩,
   ⟨areaIndex (0,4,7),true,(4411/31250)⟩, ⟨areaIndex (0,3,7),true,(136809/1000000)⟩, ⟨areaIndex (1,4,8),true,(36531/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[107, 126, 137, 27, 141, 22, 13],⟨areaIndex (3,7,8),true,(1882/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[108, 127, 138, 28, 140, 12, 111],⟨areaIndex (4,7,8),true,(98963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[108, 9, 12, 147, 142, 21, 118],⟨areaIndex (4,5,7),true,(148471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[108, 4, 140, 148, 91, 126, 15],⟨areaIndex (3,5,7),true,(41507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[106, 119, 15, 26, 20, 9],⟨areaIndex (2,3,8),true,(7169/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[107, 120, 16, 27, 19, 9],⟨areaIndex (3,8,9),true,(23751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[34, 5, 133, 137, 31, 17],⟨areaIndex (1,4,7),true,(3867/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 122, 126, 2, 23, 109],⟨areaIndex (1,3,8),false,(62923/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 4, 126, 15, 158, 14, 156],⟨areaIndex (0,1,7),true,(63387/500000)⟩⟩, .regular ⟨.polynomial 19,[136, 7],⟨areaIndex (1,3,4),true,(698813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[155, 147, 11],⟨areaIndex (0,2,9),true,(15051/50000)⟩⟩, .regular ⟨.polynomial 21,[146, 4, 131],⟨areaIndex (1,2,4),true,(19359/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(19359/62500)⟩, ⟨areaIndex (0,2,9),true,(15051/50000)⟩, ⟨areaIndex (1,3,4),true,(698813/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(63387/500000)⟩, ⟨areaIndex (1,3,8),false,(62923/100000)⟩, ⟨areaIndex (1,4,7),true,(3867/31250)⟩,
   ⟨areaIndex (3,8,9),true,(23751/200000)⟩, ⟨areaIndex (2,3,8),true,(7169/62500)⟩, ⟨areaIndex (3,5,7),true,(41507/250000)⟩,
   ⟨areaIndex (4,5,7),true,(148471/1000000)⟩, ⟨areaIndex (4,7,8),true,(98963/1000000)⟩, ⟨areaIndex (3,7,8),true,(1882/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[143, 139, 11],⟨areaIndex (1,3,8),true,(19153/62500)⟩⟩, .regular ⟨.polynomial 25,[8, 132, 128],⟨areaIndex (2,3,4),true,(9397/31250)⟩⟩,
   .regular ⟨.polynomial 26,[134, 132, 11],⟨areaIndex (2,4,5),true,(334471/1000000)⟩⟩, .regular ⟨.polynomial 27,[133, 16, 124],⟨areaIndex (2,5,9),true,(15051/50000)⟩⟩,
   .regular ⟨.polynomial 28,[131, 10, 126],⟨areaIndex (3,4,9),true,(60951/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 151, 7, 116],⟨areaIndex (1,2,3),true,(123871/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 133, 5, 4, 120],⟨areaIndex (2,3,8),true,(57961/500000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 9, 141, 21],⟨areaIndex (1,3,9),true,(153573/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 3, 0, 135, 122],⟨areaIndex (3,8,9),true,(120399/1000000)⟩⟩, .regular ⟨.polynomial 4,[144, 4, 143, 137, 23],⟨areaIndex (3,5,9),true,(114137/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 132, 30, 137, 118],⟨areaIndex (1,4,8),true,(148233/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 160, 6, 14, 3, 32, 122],⟨areaIndex (0,3,7),true,(14011/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(14011/100000)⟩, ⟨areaIndex (1,4,8),true,(148233/1000000)⟩, ⟨areaIndex (3,5,9),true,(114137/500000)⟩,
   ⟨areaIndex (3,8,9),true,(120399/1000000)⟩, ⟨areaIndex (1,3,9),true,(153573/1000000)⟩, ⟨areaIndex (2,3,8),true,(57961/500000)⟩,
   ⟨areaIndex (1,2,3),true,(123871/1000000)⟩, ⟨areaIndex (3,4,9),true,(60951/200000)⟩, ⟨areaIndex (2,5,9),true,(15051/50000)⟩,
   ⟨areaIndex (2,4,5),true,(334471/1000000)⟩, ⟨areaIndex (2,3,4),true,(9397/31250)⟩, ⟨areaIndex (1,3,8),true,(19153/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[167, 142, 24, 170, 0, 9, 102],⟨areaIndex (0,4,7),true,(35877/250000)⟩⟩, .regular ⟨.polynomial 34,[15, 9, 8, 28, 5, 10, 103],⟨areaIndex (1,4,9),true,(82593/200000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 27, 9, 161, 6, 146, 125],⟨areaIndex (2,3,7),true,(137539/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 3, 158],⟨areaIndex (0,1,3),true,(89971/250000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 147, 143],⟨areaIndex (2,3,4),true,(150961/500000)⟩⟩, .regular ⟨.polynomial 16,[144, 8, 139],⟨areaIndex (3,4,9),true,(306399/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(123871/1000000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(665529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[140, 163, 8, 23, 21, 166, 154],⟨areaIndex (2,7,9),true,(28761/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[140, 159, 170, 24, 176, 23, 3],⟨areaIndex (3,4,7),true,(82579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[141, 160, 171, 25, 175, 21, 13],⟨areaIndex (3,7,8),true,(121151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[142, 161, 172, 26, 174, 12, 145],⟨areaIndex (4,7,8),true,(99199/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99199/1000000)⟩, ⟨areaIndex (3,7,8),true,(121151/1000000)⟩, ⟨areaIndex (3,4,7),true,(82579/250000)⟩,
   ⟨areaIndex (2,7,9),true,(28761/250000)⟩, ⟨areaIndex (2,3,4),false,(665529/1000000)⟩, ⟨areaIndex (1,2,5),true,(123871/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(306399/1000000)⟩, ⟨areaIndex (2,3,4),true,(150961/500000)⟩, ⟨areaIndex (0,1,3),true,(89971/250000)⟩,
   ⟨areaIndex (2,3,7),true,(137539/1000000)⟩, ⟨areaIndex (1,4,9),true,(82593/200000)⟩, ⟨areaIndex (0,4,7),true,(35877/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[142, 9, 12, 181, 176, 21, 152],⟨areaIndex (4,5,7),true,(29977/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[142, 4, 174, 182, 125, 160, 15],⟨areaIndex (3,5,7),true,(83447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[140, 153, 15, 25, 20, 9],⟨areaIndex (2,3,8),true,(116339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[141, 154, 16, 26, 19, 9],⟨areaIndex (3,8,9),true,(60481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 5, 167, 171, 30, 17],⟨areaIndex (1,4,7),true,(125193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 156, 160, 2, 23, 143],⟨areaIndex (1,3,8),false,(313529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 4, 160, 15, 192, 14, 190],⟨areaIndex (0,1,7),true,(1991/15625)⟩⟩, .regular ⟨.polynomial 19,[170, 7],⟨areaIndex (1,3,4),true,(699049/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[189, 181, 11],⟨areaIndex (0,2,9),true,(75261/250000)⟩⟩, .regular ⟨.polynomial 21,[180, 4, 165],⟨areaIndex (1,2,4),true,(311193/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[177, 173, 11],⟨areaIndex (1,3,8),true,(307151/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 166, 162],⟨areaIndex (2,3,4),true,(302339/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(302339/1000000)⟩, ⟨areaIndex (1,3,8),true,(307151/1000000)⟩, ⟨areaIndex (1,2,4),true,(311193/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(75261/250000)⟩, ⟨areaIndex (1,3,4),true,(699049/1000000)⟩, ⟨areaIndex (0,1,7),true,(1991/15625)⟩,
   ⟨areaIndex (1,3,8),false,(313529/500000)⟩, ⟨areaIndex (1,4,7),true,(125193/1000000)⟩, ⟨areaIndex (3,8,9),true,(60481/500000)⟩,
   ⟨areaIndex (2,3,8),true,(116339/1000000)⟩, ⟨areaIndex (3,5,7),true,(83447/500000)⟩, ⟨areaIndex (4,5,7),true,(29977/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[168, 166, 11],⟨areaIndex (2,4,5),true,(67177/200000)⟩⟩, .regular ⟨.polynomial 27,[167, 16, 158],⟨areaIndex (2,5,9),true,(75261/250000)⟩⟩,
   .regular ⟨.polynomial 28,[165, 10, 160],⟨areaIndex (3,4,9),true,(153481/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 185, 7, 150],⟨areaIndex (1,2,3),true,(63067/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 167, 5, 4, 154],⟨areaIndex (2,3,8),true,(23391/200000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 9, 175, 21],⟨areaIndex (1,3,9),true,(7793/50000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 3, 0, 169, 156],⟨areaIndex (3,8,9),true,(60817/500000)⟩⟩, .regular ⟨.polynomial 4,[178, 4, 177, 171, 23],⟨areaIndex (3,5,9),true,(115421/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 166, 30, 171, 152],⟨areaIndex (1,4,8),true,(18627/125000)⟩⟩, .regular ⟨.polynomial 10,[13, 194, 6, 14, 3, 32, 156],⟨areaIndex (0,3,7),true,(70721/500000)⟩⟩,
   .regular ⟨.polynomial 30,[201, 176, 24, 204, 0, 9, 136],⟨areaIndex (0,4,7),true,(72243/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 9, 8, 28, 5, 10, 137],⟨areaIndex (1,4,9),true,(16689/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(16689/40000)⟩, ⟨areaIndex (0,4,7),true,(72243/500000)⟩, ⟨areaIndex (0,3,7),true,(70721/500000)⟩,
   ⟨areaIndex (1,4,8),true,(18627/125000)⟩, ⟨areaIndex (3,5,9),true,(115421/500000)⟩, ⟨areaIndex (3,8,9),true,(60817/500000)⟩,
   ⟨areaIndex (1,3,9),true,(7793/50000)⟩, ⟨areaIndex (2,3,8),true,(23391/200000)⟩, ⟨areaIndex (1,2,3),true,(63067/500000)⟩,
   ⟨areaIndex (3,4,9),true,(153481/500000)⟩, ⟨areaIndex (2,5,9),true,(75261/250000)⟩, ⟨areaIndex (2,4,5),true,(67177/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[16, 27, 9, 195, 6, 180, 159],⟨areaIndex (2,3,7),true,(27611/200000)⟩⟩, .regular ⟨.polynomial 13,[18, 3, 192],⟨areaIndex (0,1,3),true,(180933/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 181, 177],⟨areaIndex (2,3,4),true,(60591/200000)⟩⟩, .regular ⟨.polynomial 16,[178, 8, 173],⟨areaIndex (3,4,9),true,(153817/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(63067/500000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(132823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[174, 197, 8, 23, 21, 200, 188],⟨areaIndex (2,7,9),true,(57523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[174, 193, 204, 24, 210, 23, 3],⟨areaIndex (3,4,7),true,(165277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[175, 194, 205, 25, 209, 21, 13],⟨areaIndex (3,7,8),true,(60721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[176, 195, 206, 26, 208, 12, 179],⟨areaIndex (4,7,8),true,(99287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[176, 9, 12, 215, 210, 21, 186],⟨areaIndex (4,5,7),true,(75233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[176, 4, 208, 216, 159, 194, 15],⟨areaIndex (3,5,7),true,(83619/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(83619/500000)⟩, ⟨areaIndex (4,5,7),true,(75233/500000)⟩, ⟨areaIndex (4,7,8),true,(99287/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(60721/500000)⟩, ⟨areaIndex (3,4,7),true,(165277/500000)⟩, ⟨areaIndex (2,7,9),true,(57523/500000)⟩,
   ⟨areaIndex (2,3,4),false,(132823/200000)⟩, ⟨areaIndex (1,2,5),true,(63067/500000)⟩, ⟨areaIndex (3,4,9),true,(153817/500000)⟩,
   ⟨areaIndex (2,3,4),true,(60591/200000)⟩, ⟨areaIndex (0,1,3),true,(180933/500000)⟩, ⟨areaIndex (2,3,7),true,(27611/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[174, 187, 15, 25, 20, 9],⟨areaIndex (2,3,8),true,(117167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[175, 188, 16, 26, 19, 9],⟨areaIndex (3,8,9),true,(24373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 5, 201, 205, 30, 17],⟨areaIndex (1,4,7),true,(125777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 190, 194, 2, 23, 177],⟨areaIndex (1,3,8),false,(156543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[154, 4, 194, 15, 226, 14, 224],⟨areaIndex (0,1,7),true,(399/3125)⟩⟩, .regular ⟨.polynomial 19,[204, 7],⟨areaIndex (1,3,4),true,(699137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[223, 215, 11],⟨areaIndex (0,2,9),true,(150523/500000)⟩⟩, .regular ⟨.polynomial 21,[214, 4, 199],⟨areaIndex (1,2,4),true,(311777/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[211, 207, 11],⟨areaIndex (1,3,8),true,(153721/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 200, 196],⟨areaIndex (2,3,4),true,(303167/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[202, 200, 11],⟨areaIndex (2,4,5),true,(168233/500000)⟩⟩, .regular ⟨.polynomial 27,[201, 16, 192],⟨areaIndex (2,5,9),true,(150523/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(150523/500000)⟩, ⟨areaIndex (2,4,5),true,(168233/500000)⟩, ⟨areaIndex (2,3,4),true,(303167/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(153721/500000)⟩, ⟨areaIndex (1,2,4),true,(311777/1000000)⟩, ⟨areaIndex (0,2,9),true,(150523/500000)⟩,
   ⟨areaIndex (1,3,4),true,(699137/1000000)⟩, ⟨areaIndex (0,1,7),true,(399/3125)⟩, ⟨areaIndex (1,3,8),false,(156543/250000)⟩,
   ⟨areaIndex (1,4,7),true,(125777/1000000)⟩, ⟨areaIndex (3,8,9),true,(24373/200000)⟩, ⟨areaIndex (2,3,8),true,(117167/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[199, 10, 194],⟨areaIndex (3,4,9),true,(61573/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 219, 7, 184],⟨areaIndex (1,2,3),true,(397/3125)⟩⟩,
   .regular ⟨.polynomial 33,[0, 201, 5, 4, 188],⟨areaIndex (2,3,8),true,(117433/1000000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 9, 209, 21],⟨areaIndex (1,3,9),true,(39199/250000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 3, 0, 203, 190],⟨areaIndex (3,8,9),true,(61071/500000)⟩⟩, .regular ⟨.polynomial 4,[212, 4, 211, 205, 23],⟨areaIndex (3,5,9),true,(231899/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 200, 30, 205, 186],⟨areaIndex (1,4,8),true,(74799/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 228, 6, 14, 3, 32, 190],⟨areaIndex (0,3,7),true,(14199/100000)⟩⟩,
   .regular ⟨.polynomial 30,[235, 210, 24, 238, 0, 9, 170],⟨areaIndex (0,4,7),true,(72443/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 9, 8, 28, 5, 10, 171],⟨areaIndex (1,4,9),true,(418947/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 27, 9, 229, 6, 214, 193],⟨areaIndex (2,3,7),true,(138259/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 3, 226],⟨areaIndex (0,1,3),true,(36267/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(36267/100000)⟩, ⟨areaIndex (2,3,7),true,(138259/1000000)⟩, ⟨areaIndex (1,4,9),true,(418947/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(72443/500000)⟩, ⟨areaIndex (0,3,7),true,(14199/100000)⟩, ⟨areaIndex (1,4,8),true,(74799/500000)⟩,
   ⟨areaIndex (3,5,9),true,(231899/1000000)⟩, ⟨areaIndex (3,8,9),true,(61071/500000)⟩, ⟨areaIndex (1,3,9),true,(39199/250000)⟩,
   ⟨areaIndex (2,3,8),true,(117433/1000000)⟩, ⟨areaIndex (1,2,3),true,(397/3125)⟩, ⟨areaIndex (3,4,9),true,(61573/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[9, 215, 211],⟨areaIndex (2,3,4),true,(303433/1000000)⟩⟩, .regular ⟨.polynomial 16,[212, 8, 207],⟨areaIndex (3,4,9),true,(154071/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(397/3125)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(331767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[208, 231, 8, 23, 21, 234, 222],⟨areaIndex (2,7,9),true,(115047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[208, 227, 238, 24, 244, 23, 3],⟨areaIndex (3,4,7),true,(330651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[209, 228, 239, 25, 243, 21, 13],⟨areaIndex (3,7,8),true,(121561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[210, 229, 240, 26, 242, 12, 213],⟨areaIndex (4,7,8),true,(99353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[210, 9, 12, 249, 244, 21, 220],⟨areaIndex (4,5,7),true,(75353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[210, 4, 242, 250, 193, 228, 15],⟨areaIndex (3,5,7),true,(8369/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[208, 221, 15, 25, 20, 9],⟨areaIndex (2,3,8),true,(29381/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[209, 222, 16, 26, 19, 9],⟨areaIndex (3,8,9),true,(122237/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(122237/1000000)⟩, ⟨areaIndex (2,3,8),true,(29381/250000)⟩, ⟨areaIndex (3,5,7),true,(8369/50000)⟩,
   ⟨areaIndex (4,5,7),true,(75353/500000)⟩, ⟨areaIndex (4,7,8),true,(99353/1000000)⟩, ⟨areaIndex (3,7,8),true,(121561/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(330651/1000000)⟩, ⟨areaIndex (2,7,9),true,(115047/1000000)⟩, ⟨areaIndex (2,3,4),false,(331767/500000)⟩,
   ⟨areaIndex (1,2,5),true,(397/3125)⟩, ⟨areaIndex (3,4,9),true,(154071/500000)⟩, ⟨areaIndex (2,3,4),true,(303433/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 5, 235, 239, 30, 17],⟨areaIndex (1,4,7),true,(25211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 224, 228, 2, 23, 211],⟨areaIndex (1,3,8),false,(625811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[188, 4, 228, 15, 260, 14, 258],⟨areaIndex (0,1,7),true,(15973/125000)⟩⟩, .regular ⟨.polynomial 19,[238, 7],⟨areaIndex (1,3,4),true,(699203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[257, 249, 11],⟨areaIndex (0,2,9),true,(301047/1000000)⟩⟩, .regular ⟨.polynomial 21,[248, 4, 233],⟨areaIndex (1,2,4),true,(62411/200000)⟩⟩,
   .regular ⟨.polynomial 23,[245, 241, 11],⟨areaIndex (1,3,8),true,(307561/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 234, 230],⟨areaIndex (2,3,4),true,(75881/250000)⟩⟩,
   .regular ⟨.polynomial 26,[236, 234, 11],⟨areaIndex (2,4,5),true,(168353/500000)⟩⟩, .regular ⟨.polynomial 27,[235, 16, 226],⟨areaIndex (2,5,9),true,(301047/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[233, 10, 228],⟨areaIndex (3,4,9),true,(308237/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 253, 7, 218],⟨areaIndex (1,2,3),true,(63711/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(63711/500000)⟩, ⟨areaIndex (3,4,9),true,(308237/1000000)⟩, ⟨areaIndex (2,5,9),true,(301047/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(168353/500000)⟩, ⟨areaIndex (2,3,4),true,(75881/250000)⟩, ⟨areaIndex (1,3,8),true,(307561/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(62411/200000)⟩, ⟨areaIndex (0,2,9),true,(301047/1000000)⟩, ⟨areaIndex (1,3,4),true,(699203/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15973/125000)⟩, ⟨areaIndex (1,3,8),false,(625811/1000000)⟩, ⟨areaIndex (1,4,7),true,(25211/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[0, 235, 5, 4, 222],⟨areaIndex (2,3,8),true,(23527/200000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 9, 243, 21],⟨areaIndex (1,3,9),true,(157191/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 3, 0, 237, 224],⟨areaIndex (3,8,9),true,(7647/62500)⟩⟩, .regular ⟨.polynomial 4,[246, 4, 245, 239, 23],⟨areaIndex (3,5,9),true,(46467/200000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 234, 30, 239, 220],⟨areaIndex (1,4,8),true,(74919/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 262, 6, 14, 3, 32, 224],⟨areaIndex (0,3,7),true,(7111/50000)⟩⟩,
   .regular ⟨.polynomial 30,[269, 244, 24, 272, 0, 9, 204],⟨areaIndex (0,4,7),true,(145053/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 9, 8, 28, 5, 10, 205],⟨areaIndex (1,4,9),true,(83933/200000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 27, 9, 263, 6, 248, 227],⟨areaIndex (2,3,7),true,(34587/250000)⟩⟩, .regular ⟨.polynomial 13,[18, 3, 260],⟨areaIndex (0,1,3),true,(90751/250000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 249, 245],⟨areaIndex (2,3,4),true,(60727/200000)⟩⟩, .regular ⟨.polynomial 16,[246, 8, 241],⟨areaIndex (3,4,9),true,(4818/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(4818/15625)⟩, ⟨areaIndex (2,3,4),true,(60727/200000)⟩, ⟨areaIndex (0,1,3),true,(90751/250000)⟩,
   ⟨areaIndex (2,3,7),true,(34587/250000)⟩, ⟨areaIndex (1,4,9),true,(83933/200000)⟩, ⟨areaIndex (0,4,7),true,(145053/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7111/50000)⟩, ⟨areaIndex (1,4,8),true,(74919/500000)⟩, ⟨areaIndex (3,5,9),true,(46467/200000)⟩,
   ⟨areaIndex (3,8,9),true,(7647/62500)⟩, ⟨areaIndex (1,3,9),true,(157191/1000000)⟩, ⟨areaIndex (2,3,8),true,(23527/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(63711/500000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(331647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[241, 260, 271, 23, 277, 22, 2],⟨areaIndex (3,4,7),true,(165347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[242, 261, 272, 24, 276, 20, 12],⟨areaIndex (3,7,8),true,(121611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[243, 262, 273, 25, 275, 11, 246],⟨areaIndex (4,7,8),true,(4969/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[243, 8, 11, 282, 277, 20, 253],⟨areaIndex (4,5,7),true,(75403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[243, 37, 275, 283, 226, 261, 14],⟨areaIndex (3,5,7),true,(83719/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[241, 254, 14, 24, 19, 8],⟨areaIndex (2,3,8),true,(58837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[242, 255, 15, 25, 18, 8],⟨areaIndex (3,8,9),true,(15299/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[31, 5, 268, 272, 29, 16],⟨areaIndex (1,4,7),true,(126173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 257, 261, 2, 22, 244],⟨areaIndex (1,3,8),false,(31283/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[221, 4, 261, 14, 293, 13, 291],⟨areaIndex (0,1,7),true,(127827/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127827/1000000)⟩, ⟨areaIndex (1,3,8),false,(31283/50000)⟩, ⟨areaIndex (1,4,7),true,(126173/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15299/125000)⟩, ⟨areaIndex (2,3,8),true,(58837/500000)⟩, ⟨areaIndex (3,5,7),true,(83719/500000)⟩,
   ⟨areaIndex (4,5,7),true,(75403/500000)⟩, ⟨areaIndex (4,7,8),true,(4969/50000)⟩, ⟨areaIndex (3,7,8),true,(121611/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(165347/500000)⟩, ⟨areaIndex (2,3,4),false,(331647/500000)⟩, ⟨areaIndex (1,2,5),true,(63711/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[240, 254, 3, 259, 32, 16],⟨areaIndex (1,4,8),true,(74967/500000)⟩⟩, .regular ⟨.polynomial 19,[272, 8],⟨areaIndex (1,3,4),true,(69923/100000)⟩⟩,
   .regular ⟨.polynomial 21,[281, 4, 266],⟨areaIndex (1,2,4),true,(312173/1000000)⟩⟩, .regular ⟨.polynomial 23,[278, 274, 11],⟨areaIndex (1,3,8),true,(307611/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 267, 263],⟨areaIndex (2,3,4),true,(151837/500000)⟩⟩, .regular ⟨.polynomial 26,[269, 267, 11],⟨areaIndex (2,4,5),true,(168403/500000)⟩⟩,
   .regular ⟨.polynomial 28,[265, 9, 260],⟨areaIndex (3,4,9),true,(38549/125000)⟩⟩, .regular ⟨.polynomial 1,[4, 29, 285, 5, 250],⟨areaIndex (1,2,3),true,(3987/31250)⟩⟩,
   .regular ⟨.polynomial 36,[6, 279, 283, 7, 9],⟨areaIndex (1,4,7),true,(63111/500000)⟩⟩, .regular ⟨.polynomial 33,[1, 268, 5, 4, 255],⟨areaIndex (2,3,8),true,(117721/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 3, 8, 276, 20],⟨areaIndex (1,3,9),true,(157357/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 4, 0, 270, 257],⟨areaIndex (3,8,9),true,(3061/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(3061/25000)⟩, ⟨areaIndex (1,3,9),true,(157357/1000000)⟩, ⟨areaIndex (2,3,8),true,(117721/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(63111/500000)⟩, ⟨areaIndex (1,2,3),true,(3987/31250)⟩, ⟨areaIndex (3,4,9),true,(38549/125000)⟩,
   ⟨areaIndex (2,4,5),true,(168403/500000)⟩, ⟨areaIndex (2,3,4),true,(151837/500000)⟩, ⟨areaIndex (1,3,8),true,(307611/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(312173/1000000)⟩, ⟨areaIndex (1,3,4),true,(69923/100000)⟩, ⟨areaIndex (1,4,8),true,(74967/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 4,[279, 5, 278, 272, 22],⟨areaIndex (3,5,9),true,(232517/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 267, 29, 272, 253],⟨areaIndex (1,4,8),true,(74969/500000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 295, 7, 14, 3, 31, 257],⟨areaIndex (0,3,7),true,(35579/250000)⟩⟩, .regular ⟨.polynomial 30,[302, 277, 24, 305, 0, 9, 237],⟨areaIndex (0,4,7),true,(36281/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 42, 9, 27, 5, 10, 238],⟨areaIndex (1,4,9),true,(209983/500000)⟩⟩, .regular ⟨.polynomial 11,[15, 60, 10, 296, 6, 281, 260],⟨areaIndex (2,3,7),true,(27677/200000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 3, 293],⟨areaIndex (0,1,3),true,(363143/1000000)⟩⟩, .regular ⟨.polynomial 37,[298, 10, 283],⟨areaIndex (1,2,4),true,(156111/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 283, 279],⟨areaIndex (2,3,4),true,(303721/1000000)⟩⟩, .regular ⟨.polynomial 16,[280, 9, 275],⟨areaIndex (3,4,9),true,(7711/25000)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (1,2,5),true,(3987/31250)⟩⟩, .regular ⟨.polynomial 18,[17],⟨areaIndex (2,3,4),false,(331597/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(331597/500000)⟩, ⟨areaIndex (1,2,5),true,(3987/31250)⟩, ⟨areaIndex (3,4,9),true,(7711/25000)⟩,
   ⟨areaIndex (2,3,4),true,(303721/1000000)⟩, ⟨areaIndex (1,2,4),true,(156111/500000)⟩, ⟨areaIndex (0,1,3),true,(363143/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(27677/200000)⟩, ⟨areaIndex (1,4,9),true,(209983/500000)⟩, ⟨areaIndex (0,4,7),true,(36281/250000)⟩,
   ⟨areaIndex (0,3,7),true,(35579/250000)⟩, ⟨areaIndex (1,4,8),true,(74969/500000)⟩, ⟨areaIndex (3,5,9),true,(232517/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[275, 294, 305, 24, 309, 20, 12],⟨areaIndex (3,7,8),true,(3801/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[276, 295, 306, 25, 308, 11, 279],⟨areaIndex (4,7,8),true,(99391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[276, 8, 11, 315, 310, 20, 286],⟨areaIndex (4,5,7),true,(2357/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[276, 70, 308, 316, 259, 294, 14],⟨areaIndex (3,5,7),true,(83731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[274, 287, 14, 24, 20, 7],⟨areaIndex (2,3,8),true,(117737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[275, 288, 15, 25, 18, 7],⟨areaIndex (3,8,9),true,(15307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[6, 289, 293, 1, 22, 276],⟨areaIndex (1,3,8),false,(625597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[253, 3, 293, 13, 325, 12, 323],⟨areaIndex (0,1,7),true,(25569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[272, 286, 2, 291, 30, 15],⟨areaIndex (1,4,8),true,(74989/500000)⟩⟩, .regular ⟨.polynomial 19,[304, 7],⟨areaIndex (1,3,4),true,(699241/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[309, 305, 9],⟨areaIndex (1,3,8),true,(19227/62500)⟩⟩, .regular ⟨.polynomial 25,[6, 298, 294],⟨areaIndex (2,3,4),true,(303737/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(303737/1000000)⟩, ⟨areaIndex (1,3,8),true,(19227/62500)⟩, ⟨areaIndex (1,3,4),true,(699241/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(74989/500000)⟩, ⟨areaIndex (0,1,7),true,(25569/200000)⟩, ⟨areaIndex (1,3,8),false,(625597/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15307/125000)⟩, ⟨areaIndex (2,3,8),true,(117737/1000000)⟩, ⟨areaIndex (3,5,7),true,(83731/500000)⟩,
   ⟨areaIndex (4,5,7),true,(2357/15625)⟩, ⟨areaIndex (4,7,8),true,(99391/1000000)⟩, ⟨areaIndex (3,7,8),true,(3801/31250)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 26,[300, 298, 9],⟨areaIndex (2,4,5),true,(21053/62500)⟩⟩, .regular ⟨.polynomial 28,[296, 7, 291],⟨areaIndex (3,4,9),true,(38557/125000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 27, 316, 4, 281],⟨areaIndex (1,2,3),true,(127651/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 310, 314, 6, 8],⟨areaIndex (1,4,7),true,(126243/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 299, 5, 4, 286],⟨areaIndex (2,3,8),true,(117757/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 3, 7, 307, 17],⟨areaIndex (1,3,9),true,(78713/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 4, 0, 301, 288],⟨areaIndex (3,8,9),true,(30619/250000)⟩⟩, .regular ⟨.polynomial 6,[9, 297, 26, 302, 283],⟨areaIndex (1,4,8),true,(7499/50000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 325, 6, 12, 2, 28, 287],⟨areaIndex (0,3,7),true,(35589/250000)⟩⟩, .regular ⟨.polynomial 34,[11, 71, 7, 22, 3, 8, 267],⟨areaIndex (1,4,9),true,(420093/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 89, 8, 325, 4, 310, 289],⟨areaIndex (2,3,7),true,(173/1250)⟩⟩, .regular ⟨.polynomial 38,[336, 2, 0],⟨areaIndex (0,2,3),true,(93439/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(93439/250000)⟩, ⟨areaIndex (2,3,7),true,(173/1250)⟩, ⟨areaIndex (1,4,9),true,(420093/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(35589/250000)⟩, ⟨areaIndex (1,4,8),true,(7499/50000)⟩, ⟨areaIndex (3,8,9),true,(30619/250000)⟩,
   ⟨areaIndex (1,3,9),true,(78713/500000)⟩, ⟨areaIndex (2,3,8),true,(117757/1000000)⟩, ⟨areaIndex (1,4,7),true,(126243/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(127651/1000000)⟩, ⟨areaIndex (3,4,9),true,(38557/125000)⟩, ⟨areaIndex (2,4,5),true,(21053/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[327, 8, 312],⟨areaIndex (1,2,4),true,(312243/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 312, 308],⟨areaIndex (2,3,4),true,(303757/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[309, 7, 304],⟨areaIndex (3,4,9),true,(77119/250000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(127651/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (2,3,4),false,(41447/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[304, 323, 334, 21, 338, 18, 10],⟨areaIndex (3,7,8),true,(3041/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[305, 324, 335, 22, 337, 10, 308],⟨areaIndex (4,7,8),true,(19879/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[305, 8, 10, 344, 339, 18, 315],⟨areaIndex (4,5,7),true,(30173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[302, 315, 12, 21, 17, 6],⟨areaIndex (2,3,8),true,(117763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[303, 316, 13, 22, 8, 4],⟨areaIndex (2,4,8),false,(166801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[304, 317, 14, 23, 16, 7],⟨areaIndex (3,8,9),true,(122483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[6, 318, 322, 2, 20, 305],⟨areaIndex (1,3,8),false,(62557/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(62557/100000)⟩, ⟨areaIndex (3,8,9),true,(122483/1000000)⟩, ⟨areaIndex (2,4,8),false,(166801/500000)⟩,
   ⟨areaIndex (2,3,8),true,(117763/1000000)⟩, ⟨areaIndex (4,5,7),true,(30173/200000)⟩, ⟨areaIndex (4,7,8),true,(19879/200000)⟩,
   ⟨areaIndex (3,7,8),true,(3041/25000)⟩, ⟨areaIndex (2,3,4),false,(41447/62500)⟩, ⟨areaIndex (1,2,5),true,(127651/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(77119/250000)⟩, ⟨areaIndex (2,3,4),true,(303757/1000000)⟩, ⟨areaIndex (1,2,4),true,(312243/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[300, 314, 1, 319, 26, 14],⟨areaIndex (1,4,8),true,(149997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[301, 315, 2, 320, 14, 325, 104],⟨areaIndex (2,7,8),true,(51019/500000)⟩⟩,
   .regular ⟨.polynomial 19,[333, 7],⟨areaIndex (1,3,4),true,(139849/200000)⟩⟩, .regular ⟨.polynomial 22,[342, 334, 1],⟨areaIndex (1,2,8),true,(144019/500000)⟩⟩,
   .regular ⟨.polynomial 23,[339, 335, 10],⟨areaIndex (1,3,8),true,(7691/25000)⟩⟩, .regular ⟨.polynomial 26,[329, 327, 9],⟨areaIndex (2,4,5),true,(67373/200000)⟩⟩,
   .regular ⟨.polynomial 28,[325, 7, 320],⟨areaIndex (3,4,9),true,(308483/1000000)⟩⟩, .regular ⟨.polynomial 1,[18, 25, 345, 4, 310],⟨areaIndex (1,2,3),true,(399/3125)⟩⟩,
   .regular ⟨.polynomial 36,[5, 339, 343, 7, 8],⟨areaIndex (1,4,7),true,(31563/250000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 6, 335, 16],⟨areaIndex (1,3,9),true,(31491/200000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 3, 0, 329, 316],⟨areaIndex (3,8,9),true,(122491/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 97, 4, 19, 1, 5, 293],⟨areaIndex (1,4,9),true,(84029/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(84029/200000)⟩, ⟨areaIndex (3,8,9),true,(122491/1000000)⟩, ⟨areaIndex (1,3,9),true,(31491/200000)⟩,
   ⟨areaIndex (1,4,7),true,(31563/250000)⟩, ⟨areaIndex (1,2,3),true,(399/3125)⟩, ⟨areaIndex (3,4,9),true,(308483/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(67373/200000)⟩, ⟨areaIndex (1,3,8),true,(7691/25000)⟩, ⟨areaIndex (1,2,8),true,(144019/500000)⟩,
   ⟨areaIndex (1,3,4),true,(139849/200000)⟩, ⟨areaIndex (2,7,8),true,(51019/500000)⟩, ⟨areaIndex (1,4,8),true,(149997/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 11,[9, 115, 5, 351, 2, 336, 315],⟨areaIndex (2,3,7),true,(138407/1000000)⟩⟩, .regular ⟨.polynomial 39,[25, 327, 339, 356, 104, 332, 15],⟨areaIndex (0,3,9),true,(53511/250000)⟩⟩,
   .regular ⟨.polynomial 37,[353, 5, 338],⟨areaIndex (1,2,4),true,(78063/250000)⟩⟩, .regular ⟨.polynomial 16,[334, 4, 329],⟨areaIndex (3,4,9),true,(308491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[322, 335, 15, 11, 6, 0],⟨areaIndex (3,8,9),true,(61247/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[317, 331, 0, 336, 14, 5],⟨areaIndex (1,4,8),true,(37501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[318, 332, 1, 337, 5, 342, 121],⟨areaIndex (2,7,8),true,(102039/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102039/1000000)⟩, ⟨areaIndex (1,4,8),true,(37501/250000)⟩, ⟨areaIndex (3,8,9),true,(61247/500000)⟩,
   ⟨areaIndex (3,4,9),true,(308491/1000000)⟩, ⟨areaIndex (1,2,4),true,(78063/250000)⟩, ⟨areaIndex (0,3,9),true,(53511/250000)⟩,
   ⟨areaIndex (2,3,7),true,(138407/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(53511/250000)⟩, ⟨areaIndex (1,2,4),true,(78063/250000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(144019/500000)⟩, ⟨areaIndex (1,3,4),true,(139849/200000)⟩,
   ⟨areaIndex (1,4,7),true,(31563/250000)⟩, ⟨areaIndex (1,4,8),true,(37501/250000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(102039/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(308491/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage0
